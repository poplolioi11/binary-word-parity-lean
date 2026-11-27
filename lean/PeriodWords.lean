import FirstOccurrence
import FirstImbalance
import Periods
import WeightedWords

namespace ParityWord

open BinaryAvoidance

/-- The letter at a position. Only indices inside the word are used by `Period`. -/
def letter : Word → Nat → Bool
  | [], _ => false
  | x :: _, 0 => x
  | _ :: xs, n + 1 => letter xs n

theorem equal_of_letters {xs ys : Word} (lengths : xs.length = ys.length)
    (same : ∀ i, i < xs.length → letter xs i = letter ys i) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp_all
  | cons x xs ih =>
    cases ys with
    | nil => simp at lengths
    | cons y ys =>
      have heads : x = y := same 0 (by simp)
      have tails := ih (by simpa using lengths) (fun i hi =>
        same (i + 1) (by simpa using Nat.succ_lt_succ hi))
      rw [heads, tails]

theorem letter_drop (f : Word) (n i : Nat) :
    letter (f.drop n) i = letter f (n + i) := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    cases f <;> simp [List.drop, letter, ih, Nat.succ_add]

theorem letter_take (f : Word) (n i : Nat) (hi : i < n) :
    letter (f.take n) i = letter f i := by
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    cases f with
    | nil => simp
    | cons b bs =>
      cases i with
      | zero => rfl
      | succ i => exact ih bs i (by omega)

theorem length_take_of_le (f : Word) (n : Nat) (bound : n ≤ f.length) :
    (f.take n).length = n := by
  induction n generalizing f with
  | zero => simp
  | succ n ih =>
    cases f with
    | nil => simp at bound
    | cons b bs =>
      have h : n ≤ bs.length := by simpa using bound
      simp [List.take, ih bs h]

theorem overlap_iff_period {f : Word} {s : Nat} :
    Overlap f s ↔ s < f.length ∧ Period (letter f) f.length s := by
  constructor
  · rintro ⟨hs, overlap⟩
    refine ⟨hs, ?_⟩
    intro i hi
    have hsmall : i < f.length - s := by omega
    have he := congrArg (fun xs => letter xs i) overlap
    change letter (f.drop s) i = letter (f.take (f.length - s)) i at he
    rw [letter_drop, letter_take _ _ _ hsmall, Nat.add_comm s i] at he
    exact he.symm
  · rintro ⟨hs, period⟩
    refine ⟨hs, ?_⟩
    apply equal_of_letters
    · rw [List.length_drop, length_take_of_le _ _ (by omega)]
    · intro i hi
      rw [List.length_drop] at hi
      rw [letter_drop, letter_take _ _ _ hi, Nat.add_comm s i]
      exact (period i (by omega)).symm

private theorem letter_append_left (xs ys : Word) (i : Nat) (hi : i < xs.length) :
    letter (xs ++ ys) i = letter xs i := by
  induction xs generalizing i with
  | nil =>
    simp at hi
    omega
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      have h : i < xs.length := by
        simp only [List.length_cons] at hi
        omega
      exact ih i h

private theorem letter_append_right (xs ys : Word) (i : Nat) :
    letter (xs ++ ys) (xs.length + i) = letter ys i := by
  induction xs with
  | nil => simp
  | cons x xs ih => simpa [letter, Nat.succ_add] using ih

/-- Concatenate a fixed block the given number of times. -/
def repeatBlock (block : Word) : Nat → Word
  | 0 => []
  | k + 1 => block ++ repeatBlock block k

theorem repeatBlock_length (block : Word) (k : Nat) :
    (repeatBlock block k).length = block.length * k := by
  induction k with
  | zero => simp [repeatBlock]
  | succ k ih => simp [repeatBlock, ih, Nat.mul_succ, Nat.add_comm]

private theorem repeatBlock_letter (block : Word) (k i : Nat) (hi : i < (repeatBlock block k).length) :
    letter (repeatBlock block k) i = letter block (i % block.length) := by
  induction k generalizing i with
  | zero =>
    simp [repeatBlock] at hi
    omega
  | succ k ih =>
    by_cases h : i < block.length
    · rw [repeatBlock, letter_append_left _ _ _ h, Nat.mod_eq_of_lt h]
    · have hle : block.length ≤ i := by omega
      have hstep : block.length + (i - block.length) = i := by
        rw [Nat.add_comm, Nat.sub_add_cancel hle]
      have hr : i - block.length < (repeatBlock block k).length := by
        simp only [repeatBlock, List.length_append] at hi
        omega
      calc
        letter (repeatBlock block (k + 1)) i = letter (repeatBlock block k) (i - block.length) := by
          simpa only [hstep, repeatBlock] using
            (letter_append_right block (repeatBlock block k) (i - block.length))
        _ = letter block ((i - block.length) % block.length) := ih _ hr
        _ = letter block (i % block.length) := congrArg _ (Nat.mod_eq_sub_mod hle).symm

/-- In the no-imbalance branch the word really is a concatenation of
copies of its initial unbordered block. -/
theorem wordPowerOfUnborderedRoot {f : Word} {p : Nat}
    (hp : 0 < p) (hpm : p ≤ f.length) (period : Period (letter f) f.length p)
    (allMultiple : ∀ i, 0 < i → i ≤ f.length → Period (letter f) f.length i → i % p = 0) :
    f = repeatBlock (f.take p) (f.length / p) ∧
      ∀ s, 0 < s → ¬ Overlap (f.take p) s := by
  obtain ⟨hm, hNoShorter⟩ := repeatedUnborderedRoot hp hpm period allMultiple
  have d : p * (f.length / p) = f.length := by
    simpa only [hm, Nat.zero_add] using Nat.mod_add_div f.length p
  have hlen : (repeatBlock (f.take p) (f.length / p)).length = f.length := by
    rw [repeatBlock_length, length_take_of_le _ _ hpm, d]
  refine ⟨equal_of_letters hlen.symm ?_, ?_⟩
  · intro i hi
    have hr : i < (repeatBlock (f.take p) (f.length / p)).length := by rwa [hlen]
    calc
      letter f i = letter f (i % p) := valueAtMod period hp i hi
      _ = letter (f.take p) (i % p) := (letter_take _ _ _ (Nat.mod_lt i hp)).symm
      _ = letter (repeatBlock (f.take p) (f.length / p)) i := by
        simpa only [length_take_of_le _ _ hpm] using (repeatBlock_letter _ _ _ hr).symm
  · intro s hs overlap
    obtain ⟨hsLen, hPeriod⟩ := overlap_iff_period.mp overlap
    have hsSmall : s < p := by simpa only [length_take_of_le _ _ hpm] using hsLen
    refine hNoShorter s hs hsSmall ?_
    intro i hi
    have hInside : i + s < (f.take p).length := by
      rwa [length_take_of_le _ _ hpm]
    simpa only [letter_take _ _ _ (by omega : i < p), letter_take _ _ _ hi] using
      hPeriod i hInside

def letterWeight (f : Word) (i : Nat) : Int :=
  if letter f i then -1 else 1

theorem period_letterWeight {f : Word} {p : Nat}
    (h : Period (letter f) f.length p) : Period (letterWeight f) f.length p := by
  intro i hi
  simp only [letterWeight, h i hi]

private theorem rangeProduct_congr {f g : Nat → Int} {fromF fromG count : Nat}
    (same : ∀ i, i < count → f (fromF + i) = g (fromG + i)) :
    rangeProduct f fromF count = rangeProduct g fromG count := by
  induction count with
  | zero => rfl
  | succ count ih =>
    rw [rangeProduct, rangeProduct, ih (fun i hi => same i (by omega)),
      same count (by omega)]

theorem signWord_take_eq_product (f : Word) (n : Nat) (bound : n ≤ f.length) :
    signWord (f.take n) = rangeProduct (letterWeight f) 0 n := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    cases f with
    | nil => simp at bound
    | cons b bs =>
      have hb : n ≤ bs.length := by simpa using bound
      have hcons : rangeProduct (letterWeight (b :: bs)) 1 n =
          rangeProduct (letterWeight bs) 0 n := by
        apply rangeProduct_congr
        intro i _
        simp [letterWeight, letter, Nat.one_add]
      have hsplit : rangeProduct (letterWeight (b :: bs)) 0 (n + 1) =
          letterWeight (b :: bs) 0 * rangeProduct (letterWeight (b :: bs)) 1 n := by
        rw [Nat.add_comm n 1, rangeProductAdd]
        simp [rangeProduct]
      rw [hsplit, hcons, ← ih bs hb]
      cases b <;> simp [List.take, signWord, letterWeight, letter, Int.neg_mul]

theorem signWord_eq_product (f : Word) :
    signWord f = rangeProduct (letterWeight f) 0 f.length := by
  simpa using signWord_take_eq_product f f.length (Nat.le_refl _)

theorem suffixSign_eq_product (f : Word) {n : Nat} (hn : n ≤ f.length) :
    signWord (f.drop (f.length - n)) =
      rangeProduct (letterWeight f) (f.length - n) n := by
  rw [signWord_eq_product, List.length_drop, show f.length - (f.length - n) = n by omega]
  apply rangeProduct_congr
  intro i _
  simp [letterWeight, letter_drop]

noncomputable local instance allPropDecidable (p : Prop) : Decidable p :=
  Classical.propDecidable p

/-- The signed period polynomial, including its final coefficient at the full length. -/
noncomputable def wordDenominator (f : Word) (n : Nat) : Int :=
  if n ≤ f.length ∧ Period (letter f) f.length n then
    signWord (f.drop (f.length - n))
  else 0

theorem wordDenominator_eq_overlap_monomial (f : Word) (n : Nat) :
    wordDenominator f n =
      (if Overlap f n then signWord (f.drop (f.length - n)) else 0) +
        ParityFormula.monomial f.length (signWord f) n := by
  by_cases atLength : n = f.length
  · subst n
    have hn : ¬ Overlap f f.length := fun h => (Nat.lt_irrefl _) h.1
    simp [wordDenominator, hn, periodAtLength, ParityFormula.monomial]
  · have same : (n ≤ f.length ∧ Period (letter f) f.length n) ↔ Overlap f n := by
      rw [overlap_iff_period]
      constructor <;> intro h <;> exact ⟨by omega, h.2⟩
    simp [wordDenominator, same, ParityFormula.monomial, atLength, Ne.symm atLength]

theorem wordDenominator_multiple {f : Word} {p : Nat} (hpm : p ≤ f.length)
    (period : Period (letter f) f.length p) (k : Nat) (bound : p * k ≤ f.length) :
    wordDenominator f (p * k) = (signWord (f.drop (f.length - p))) ^ k := by
  rw [wordDenominator, if_pos ⟨bound, periodOfMultiple period k⟩,
    suffixSign_eq_product f bound, suffixSign_eq_product f hpm]
  exact suffixProductOfMultiple (period_letterWeight period) k bound

theorem wordDenominator_beyond (f : Word) {n : Nat} (hn : f.length < n) :
    wordDenominator f n = 0 := by
  have h : ¬ (n ≤ f.length ∧ Period (letter f) f.length n) := fun hp => by
    exact (Nat.not_le_of_gt hn) hp.1
  simp [wordDenominator, h]

noncomputable def wordRemainder (f : Word) (p n : Nat) : Int :=
  if n % p = 0 then 0 else wordDenominator f n

theorem wordRemainder_before (f : Word) {p r n : Nat}
    (least : ∀ i, 0 < i → i < r → Period (letter f) f.length i → i % p = 0)
    (hn : n < r) : wordRemainder f p n = 0 := by
  by_cases hd : n % p = 0
  · simp [wordRemainder, hd]
  · have h : ¬ (n ≤ f.length ∧ Period (letter f) f.length n) := fun hp => by
      have hnpos : 0 < n := by
        by_cases hz : n = 0
        · exact False.elim (hd (by simp [hz]))
        · omega
      exact hd (least n hnpos hn hp.2)
    simp [wordRemainder, hd, wordDenominator, h]

theorem wordRemainder_after (f : Word) (p : Nat) {n : Nat} (hn : f.length < n) :
    wordRemainder f p n = 0 := by
  simp [wordRemainder, wordDenominator_beyond f hn]

theorem wordRemainder_bound (f : Word) (p n : Nat) :
    -1 ≤ wordRemainder f p n ∧ wordRemainder f p n ≤ 1 := by
  by_cases hd : n % p = 0
  · simp [wordRemainder, hd]
  · by_cases hn : n ≤ f.length ∧ Period (letter f) f.length n
    · rcases signWord_unit (f.drop (f.length - n)) with hs | hs <;>
        simp [wordRemainder, hd, wordDenominator, hn, hs]
    · simp [wordRemainder, hd, wordDenominator, hn]

theorem wordRemainder_firstSign (f : Word) {p r : Nat} (bound : r ≤ f.length)
    (period : Period (letter f) f.length r) (nonmultiple : r % p ≠ 0) :
    wordRemainder f p r = 1 ∨ wordRemainder f p r = -1 := by
  simpa [wordRemainder, wordDenominator, nonmultiple, bound, period] using
    signWord_unit (f.drop (f.length - r))

theorem wordDenominator_eq_geometric_add_remainder (f : Word) {p : Nat}
    (hp : 0 < p) (hpm : p ≤ f.length) (period : Period (letter f) f.length p)
    (n : Nat) :
    wordDenominator f n =
      (if n ≤ f.length ∧ p ∣ n then (signWord (f.drop (f.length - p))) ^ (n / p) else 0) +
        wordRemainder f p n := by
  by_cases hn : n ≤ f.length
  · by_cases hd : p ∣ n
    · obtain ⟨k, rfl⟩ := hd
      have hdiv : (p * k) / p = k := Nat.div_eq_of_eq_mul_right hp rfl
      simp [wordRemainder, Nat.mul_mod_right, hdiv, hn, Nat.dvd_mul_right,
        wordDenominator_multiple hpm period k hn]
    · have hm : n % p ≠ 0 := fun h => hd (Nat.dvd_of_mod_eq_zero h)
      simp [hn, hd, wordRemainder, hm]
  · have beyond := wordDenominator_beyond f (Nat.lt_of_not_ge hn)
    by_cases hm : n % p = 0 <;> simp [wordRemainder, hn, beyond, hm]

theorem wordRemainder_vanishes (f : Word) (p : Nat)
    (allMultiple : ∀ i, 0 < i → i ≤ f.length → Period (letter f) f.length i →
      i % p = 0) (n : Nat) : wordRemainder f p n = 0 := by
  by_cases hm : n % p = 0
  · simp [wordRemainder, hm]
  · have h : ¬ (n ≤ f.length ∧ Period (letter f) f.length n) := fun h => by
      have hpos : 0 < n := by
        by_cases hz : n = 0
        · exact False.elim (hm (by simp [hz]))
        · omega
      exact hm (allMultiple n hpos h.1 h.2)
    simp [wordRemainder, hm, wordDenominator, h]

private theorem existsLeast (P : Nat → Prop) (existence : ∃ i, P i) :
    ∃ i, P i ∧ ∀ j, j < i → ¬ P j := by
  obtain ⟨n, hn⟩ := existence
  refine Nat.strongInductionOn (motive := fun n =>
    P n → ∃ i, P i ∧ ∀ j, j < i → ¬ P j) n ?_ hn
  intro n ih hn
  by_cases earlier : ∃ i, i < n ∧ P i
  · obtain ⟨i, hi, hp⟩ := earlier
    exact ih i hi hp
  · exact ⟨n, hn, fun j hj hp => earlier ⟨j, hj, hp⟩⟩

theorem existsLeastWordPeriod (f : Word) (hf : 0 < f.length) :
    ∃ p, 0 < p ∧ p ≤ f.length ∧ Period (letter f) f.length p ∧
      (∀ q, 0 < q → q < p → ¬ Period (letter f) f.length q) := by
  obtain ⟨p, hp, least⟩ := existsLeast (fun q =>
    0 < q ∧ q ≤ f.length ∧ Period (letter f) f.length q)
    ⟨f.length, hf, Nat.le_refl _, periodAtLength _ _⟩
  exact ⟨p, hp.1, hp.2.1, hp.2.2,
    fun q hq hqp hper => least q hqp ⟨hq, by omega, hper⟩⟩

theorem leastNonmultipleWordPeriod_or_all (f : Word) (p : Nat) :
    (∃ r, 0 < r ∧ r ≤ f.length ∧ Period (letter f) f.length r ∧ r % p ≠ 0 ∧
      (∀ i, 0 < i → i < r → Period (letter f) f.length i → i % p = 0)) ∨
    (∀ i, 0 < i → i ≤ f.length → Period (letter f) f.length i → i % p = 0) := by
  let P := fun i => 0 < i ∧ i ≤ f.length ∧ Period (letter f) f.length i ∧ i % p ≠ 0
  by_cases h : ∃ i, P i
  · obtain ⟨r, ⟨hr, hrm, hPer, hNon⟩, least⟩ := existsLeast P h
    refine Or.inl ⟨r, hr, hrm, hPer, hNon, ?_⟩
    intro i hi hir hPeriod
    by_cases hm : i % p = 0
    · exact hm
    · exact False.elim (least i hir ⟨hi, by omega, hPeriod, hm⟩)
  · refine Or.inr ?_
    intro i hi him hPeriod
    by_cases hm : i % p = 0
    · exact hm
    · exact False.elim (h ⟨i, hi, him, hPeriod, hm⟩)

end ParityWord
