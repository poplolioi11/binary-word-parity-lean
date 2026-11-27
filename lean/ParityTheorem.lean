import PeriodWords
import WordRecurrence

namespace ParityWord

open BinaryAvoidance ParityFormula

/-- Count the occurrences of the bit 1. -/
def ones : Word → Nat
  | [] => 0
  | false :: xs => ones xs
  | true :: xs => ones xs + 1

theorem signWord_eq_sign_ones (xs : Word) :
    signWord xs = if ones xs % 2 = 0 then 1 else -1 := by
  induction xs with
  | nil => rfl
  | cons bit xs ih =>
    cases bit with
    | false => exact ih
    | true =>
      change -signWord xs = if (ones xs + 1) % 2 = 0 then 1 else -1
      by_cases h : ones xs % 2 = 0
      · have hn : (ones xs + 1) % 2 ≠ 0 := by omega
        rw [ih, if_pos h, if_neg hn]
      · have hn : (ones xs + 1) % 2 = 0 := by omega
        rw [ih, if_neg h, if_pos hn]
        decide

noncomputable local instance decideProp (p : Prop) : Decidable p := Classical.propDecidable p

/-- The signed count equals the actual difference of the two cardinalities. -/
theorem intSum_signWord_eq_difference (xs : List Word) :
    intSum signWord xs =
      (Int.ofNat (keep (fun w => ones w % 2 = 0) xs).length) -
      (Int.ofNat (keep (fun w => ones w % 2 ≠ 0) xs).length) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [intSum]
    rw [ih, signWord_eq_sign_ones]
    by_cases h : ones x % 2 = 0
    · simp [keep, h] <;> omega
    · simp [keep, h] <;> omega

theorem avoidanceIndex_eq_difference (f : Word) (n : Nat) :
    avoidanceIndex f n =
      (Int.ofNat (keep (fun w => ones w % 2 = 0) (avoidingWords f n)).length) -
      (Int.ofNat (keep (fun w => ones w % 2 ≠ 0) (avoidingWords f n)).length) :=
  intSum_signWord_eq_difference (avoidingWords f n)

/-- A positive shift allowing a self-overlap. The full word length is
included as the shift that makes two adjacent, disjoint copies. -/
def WordPeriod (f : Word) (q : Nat) : Prop :=
  0 < q ∧ q ≤ f.length ∧ Period (letter f) f.length q

def LeastPeriod (f : Word) (p : Nat) : Prop :=
  WordPeriod f p ∧ ∀ q, WordPeriod f q → p ≤ q

def FirstNonmultiplePeriod (f : Word) (p r : Nat) : Prop :=
  WordPeriod f r ∧ r % p ≠ 0 ∧
    ∀ q, WordPeriod f q → q % p ≠ 0 → r ≤ q

def AllPeriodsMultiple (f : Word) (p : Nat) : Prop :=
  ∀ q, WordPeriod f q → q % p = 0

def Balances (f : Word) (n : Nat) : Prop :=
  -1 ≤ avoidanceIndex f n ∧ avoidanceIndex f n ≤ 1

theorem exists_least_period (f : Word) (nonempty : 0 < f.length) :
    ∃ p, LeastPeriod f p := by
  obtain ⟨p, hp, hpm, perP, least⟩ := existsLeastWordPeriod f nonempty
  refine ⟨p, ⟨hp, hpm, perP⟩, ?_⟩
  rintro q ⟨hq, _, perQ⟩
  by_cases h : q < p
  · exact (least q hq h perQ).elim
  · omega

theorem nonmultiple_period_cases (f : Word) (p : Nat) :
    (∃ r, FirstNonmultiplePeriod f p r) ∨ AllPeriodsMultiple f p := by
  rcases leastNonmultipleWordPeriod_or_all f p with h | h
  · obtain ⟨r, hr, hrm, perR, nd, least⟩ := h
    refine Or.inl ⟨r, ⟨hr, hrm, perR⟩, nd, ?_⟩
    rintro q ⟨hq, _, perQ⟩ ndQ
    by_cases h : q < r
    · exact (ndQ (least q hq h perQ)).elim
    · omega
  · exact Or.inr (fun q hq => h q hq.1 hq.2.1 hq.2.2)

theorem wordDenominator_inverse (f : Word) (nonempty : 0 < f.length) (n : Nat) :
    convolution (wordDenominator f) (inverseCoefficients f) n = monomial 0 1 n := by
  rw [show wordDenominator f = signedDenominator f from funext
    (fun k => by simpa only [signedDenominator, overlapCoeff] using
      wordDenominator_eq_overlap_monomial f k)]
  exact signedDenominator_inverse f nonempty n

/-- If a nonmultiple period exists, the first absolute parity difference above
one occurs at exactly length `f.length + p + r`, with difference exactly two. -/
theorem first_imbalance_formula {f : Word} {p r : Nat}
    (leastP : LeastPeriod f p) (leastR : FirstNonmultiplePeriod f p r) :
    (∀ n, n < f.length + p + r → Balances f n) ∧
    (avoidanceIndex f (f.length + p + r) = 2 ∨
      avoidanceIndex f (f.length + p + r) = -2) := by
  obtain ⟨⟨hp, hpm, perP⟩, lp⟩ := leastP
  obtain ⟨⟨hr, hrm, perR⟩, nd, lr⟩ := leastR
  have hf : 0 < f.length := by omega
  have lp' : ∀ q, 0 < q → q < p → ¬ Period (letter f) f.length q := by
    intro q hq below hper
    have := lp q ⟨hq, by omega, hper⟩
    omega
  have lr' : ∀ q, 0 < q → q < r → Period (letter f) f.length q → q % p = 0 := by
    intro q hq below hper
    by_cases hn : q % p = 0
    · exact hn
    · have := lr q ⟨hq, by omega, hper⟩ hn
      omega
  let s := signWord (f.drop (f.length - p))
  let h := nextMultiple f.length p
  obtain ⟨hmh, hmul, _⟩ := nextMultiple_spec (m := f.length) hp
  have hNotPeak : h ≠ p+r := by
    intro e
    have pDiv : p ∣ p+r := e ▸ hmul
    have z := Nat.mod_eq_zero_of_dvd pDiv
    rw [Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod] at z
    exact nd z
  have hsplit : ∀ n, wordDenominator f n = geometric p h s n + wordRemainder f p n := by
    intro n
    have e := wordDenominator_eq_geometric_add_remainder f hp hpm perP n
    change wordDenominator f n = geometric p (nextMultiple f.length p) s n + _
    rw [geometric_eq_below hp]
    exact e
  obtain ⟨before, _, atPeak⟩ := first_overflow_of_geometric_split
    hp (baseLtNonmultiple perR lp' nd) hrm (firstNonmultiplePastLength hp perP perR lp' nd)
    hmh hmul hNotPeak (signWord_unit _) (fun _ hn => wordRemainder_before f lr' hn)
    (fun _ hn => wordRemainder_after f p hn) (wordRemainder_bound f p)
    (wordRemainder_firstSign f hrm perR nd) hsplit (wordDenominator_inverse f hf)
  obtain ⟨hbefore, hpeak⟩ := first_overflow_after_delay hf (signWord_unit f) before atPeak
  constructor
  · intro n hlt
    unfold Balances
    rw [avoidance_eq_parityCoefficients f hf n]
    exact hbefore n (by omega)
  · have same : f.length + p + r = f.length + (p+r) := by omega
    rw [same, avoidance_eq_parityCoefficients f hf]
    exact hpeak

/-- With no nonmultiple period, the parity difference stays in the permitted
range at every length. -/
theorem no_imbalance_of_all_periods_multiple {f : Word} {p : Nat}
    (leastP : LeastPeriod f p) (allMultiple : AllPeriodsMultiple f p) :
    ∀ n, Balances f n := by
  obtain ⟨⟨hp, hpm, perP⟩, _⟩ := leastP
  have hf : 0 < f.length := by omega
  let s := signWord (f.drop (f.length - p))
  obtain ⟨hmh, hmul, _⟩ := nextMultiple_spec (m := f.length) hp
  have hgeom : wordDenominator f = geometric p (nextMultiple f.length p) s := by
    rw [geometric_eq_below hp]
    funext n
    have e := wordDenominator_eq_geometric_add_remainder f hp hpm perP n
    rw [wordRemainder_vanishes _ _ (fun q hq hqm hqP => allMultiple q ⟨hq, hqm, hqP⟩),
      Int.add_zero] at e
    exact e
  have hInverse : ∀ n,
      convolution (geometric p (nextMultiple f.length p) s) (inverseCoefficients f) n =
        monomial 0 1 n := by
    rw [← hgeom]
    exact wordDenominator_inverse f hf
  have hBound := geometric_inverse_bounded hp (by omega) hmul (signWord_unit _) hInverse
  intro n
  unfold Balances
  rw [avoidance_eq_parityCoefficients f hf n]
  exact parity_coefficients_bounded hf (signWord_unit f) hBound n

/-- Complete formula for any nonempty binary forbidden word, including the
case where there is no first imbalance. -/
theorem parity_imbalance_dichotomy (f : Word) (nonempty : 0 < f.length) :
    ∃ p, LeastPeriod f p ∧
      ((∃ r, FirstNonmultiplePeriod f p r ∧
        (∀ n, n < f.length + p + r → Balances f n) ∧
        (avoidanceIndex f (f.length + p + r) = 2 ∨
          avoidanceIndex f (f.length + p + r) = -2)) ∨
       (AllPeriodsMultiple f p ∧ ∀ n, Balances f n)) := by
  obtain ⟨p, hp⟩ := exists_least_period f nonempty
  refine ⟨p, hp, ?_⟩
  rcases nonmultiple_period_cases f p with ⟨r, hr⟩ | hAll
  · exact Or.inl ⟨r, hr, first_imbalance_formula hp hr⟩
  · exact Or.inr ⟨hAll, no_imbalance_of_all_periods_multiple hp hAll⟩

/-- The conclusion of Ilić–Klavžar–Rho's Conjecture 5, with an unbordered
root expressed using proper self-overlaps. -/
theorem unbordered_power_of_balanced (f : Word) (nonempty : 0 < f.length)
    (balanced : ∀ n, Balances f n) :
    ∃ (root : Word) (k : Nat),
      0 < root.length ∧ 0 < k ∧ f = repeatBlock root k ∧
        ∀ s, 0 < s → ¬ Overlap root s := by
  obtain ⟨p, hp, cases⟩ := parity_imbalance_dichotomy f nonempty
  rcases cases with ⟨r, _, _, atPeak⟩ | ⟨all, _⟩
  · have h := balanced (f.length+p+r)
    unfold Balances at h
    rcases atPeak with e | e <;> omega
  · obtain ⟨⟨hp, hpm, perP⟩, _⟩ := hp
    obtain ⟨repeatEq, noOverlap⟩ := wordPowerOfUnborderedRoot hp hpm perP
      (fun q hq hqm hPer => all q ⟨hq, hqm, hPer⟩)
    refine ⟨f.take p, f.length/p, ?_, ?_, repeatEq, noOverlap⟩
    · rwa [length_take_of_le _ _ hpm]
    · exact (Nat.le_div_iff_mul_le hp).mpr (by simpa using hpm)

end ParityWord
