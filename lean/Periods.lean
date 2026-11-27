import Lean

namespace BinaryAvoidance

/-- Shifting by `p` preserves every pair of positions inside the length-`m` word. -/
def Period (f : Nat → α) (m p : Nat) : Prop :=
  ∀ i, i + p < m → f i = f (i + p)

theorem periodAtLength (f : Nat → α) (m : Nat) : Period f m m := by
  intro i h
  omega

theorem periodOfMultiple {f : Nat → α} {m p : Nat}
    (period : Period f m p) (k : Nat) : Period f m (p * k) := by
  induction k with
  | zero =>
    intro i _
    simp
  | succ k ih =>
    intro i hi
    have hbound : (i + p * k) + p < m := by
      simpa only [Nat.mul_succ, Nat.add_assoc] using hi
    have hshort : i + p * k < m := by omega
    simpa only [Nat.mul_succ, Nat.add_assoc] using
      (ih i hshort).trans (period (i + p * k) hbound)

/-- A word with period `p` is determined by its first `p` letters. -/
theorem valueAtMod {f : Nat → α} {m p : Nat}
    (period : Period f m p) (hp : 0 < p) (i : Nat) (hi : i < m) :
    f i = f (i % p) := by
  refine Nat.strongInductionOn (motive := fun i => i < m → f i = f (i % p))
    i ?_ hi
  intro j ih hj
  by_cases hjp : j < p
  · rw [Nat.mod_eq_of_lt hjp]
  · have hle : p ≤ j := by omega
    have hlt : j - p < j := by omega
    have hsub : j - p + p = j := Nat.sub_add_cancel hle
    have hbound : j - p + p < m := by rwa [hsub]
    calc
      f j = f (j - p) := by simpa only [hsub] using (period (j - p) hbound).symm
      _ = f ((j - p) % p) := ih (j - p) hlt (by omega)
      _ = f (j % p) := congrArg f (Nat.mod_eq_sub_mod hle).symm

/-- If the word is long enough to compare one full period block under the
second shift, the remainder of that shift is also a period. -/
theorem periodOfRemainder {f : Nat → α} {m p r : Nat}
    (hp : 0 < p) (periodP : Period f m p) (periodR : Period f m r)
    (hlength : p + r ≤ m) : Period f m (r % p) := by
  have rotate : ∀ j, j < p → f j = f ((j + r % p) % p) := by
    intro j hj
    have hshift : j + r < m := by omega
    calc
      f j = f (j + r) := periodR j hshift
      _ = f ((j + r) % p) := valueAtMod periodP hp (j + r) hshift
      _ = f ((j + r % p) % p) := congrArg f (Nat.add_mod_mod j r p).symm
  intro i hi
  have hstart : i < m := by omega
  calc
    f i = f (i % p) := valueAtMod periodP hp i hstart
    _ = f ((i % p + r % p) % p) := rotate (i % p) (Nat.mod_lt i hp)
    _ = f ((i + r % p) % p) := congrArg f (Nat.mod_add_mod i p (r % p))
    _ = f (i + r % p) := (valueAtMod periodP hp (i + r % p) hi).symm

theorem firstNonmultiplePastLength {f : Nat → α} {m p r : Nat}
    (hp : 0 < p) (periodP : Period f m p) (periodR : Period f m r)
    (least : ∀ q, 0 < q → q < p → ¬ Period f m q)
    (nonmultiple : r % p ≠ 0) : m < p + r := by
  by_cases hlength : p + r ≤ m
  · have hpos : 0 < r % p := by omega
    exact False.elim
      (least (r % p) hpos (Nat.mod_lt r hp) (periodOfRemainder hp periodP periodR hlength))
  · omega

theorem baseLtNonmultiple {f : Nat → α} {m p r : Nat}
    (periodR : Period f m r)
    (least : ∀ q, 0 < q → q < p → ¬ Period f m q)
    (nonmultiple : r % p ≠ 0) : p < r := by
  have hne : r ≠ p := by
    intro h
    exact nonmultiple (h ▸ Nat.mod_self r)
  have hpos : 0 < r := by
    by_cases hz : r = 0
    · exact False.elim (nonmultiple (by simp [hz]))
    · omega
  by_cases hsmall : r < p
  · exact False.elim (least r hpos hsmall periodR)
  · omega

/-- If every positive period is a multiple of `p`, `p` divides the word
length and the initial block of length `p` has no shorter positive period. -/
theorem repeatedUnborderedRoot {f : Nat → α} {m p : Nat}
    (hp : 0 < p) (hpm : p ≤ m) (periodP : Period f m p)
    (noOther : ∀ q, 0 < q → q ≤ m → Period f m q → q % p = 0) :
    m % p = 0 ∧ ∀ q, 0 < q → q < p → ¬ Period f p q := by
  have hmod : m % p = 0 := noOther m (by omega) (Nat.le_refl m) (periodAtLength f m)
  have hbase : (m - p) % p = 0 := by
    have h := congrArg (fun n => n % p) (Nat.sub_add_cancel hpm)
    simpa only [Nat.add_mod_right, hmod] using h
  refine ⟨hmod, ?_⟩
  intro q hqpos hqlt periodQ
  have shiftMod : ∀ j, j < p → (m - p + j) % p = j := by
    intro j hj
    simp only [Nat.add_mod, hbase, Nat.zero_add, Nat.mod_eq_of_lt hj]
  have periodLong : Period f m (m - p + q) := by
    intro i hi
    have hroot : i + q < p := by omega
    have hshift : i + (m - p + q) = m - p + (i + q) := by omega
    calc
      f i = f (i + q) := periodQ i hroot
      _ = f ((i + (m - p + q)) % p) := by rw [hshift, shiftMod _ hroot]
      _ = f (i + (m - p + q)) := (valueAtMod periodP hp _ hi).symm
  have hzero := noOther (m - p + q) (by omega) (by omega) periodLong
  have hqzero : q = 0 := (shiftMod q hqlt).symm.trans hzero
  omega

theorem periods_multiple_of_unbordered_root {f : Nat → α} {m p : Nat}
    (hp : 0 < p) (hpm : p ≤ m) (periodP : Period f m p)
    (hdiv : m % p = 0) (unbordered : ∀ q, 0 < q → q < p → ¬ Period f p q)
    (r : Nat) (hr : r ≤ m) (periodR : Period f m r) : r % p = 0 := by
  by_cases hmod : r % p = 0
  · exact hmod
  · have least : ∀ q, 0 < q → q < p → ¬ Period f m q := by
      intro q hq hqp periodQ
      refine unbordered q hq hqp ?_
      intro i hi
      exact periodQ i (by omega)
    have past := firstNonmultiplePastLength hp periodP periodR least hmod
    have rlt : r < m := by
      by_cases h : r = m
      · exact False.elim (hmod (h ▸ hdiv))
      · omega
    let q := r - (m - p)
    have qpos : 0 < q := by dsimp [q]; omega
    have qlt : q < p := by dsimp [q]; omega
    have hbase : (m - p) % p = 0 := by
      have h := congrArg (fun n => n % p) (Nat.sub_add_cancel hpm)
      simpa only [Nat.add_mod_right, hdiv] using h
    refine False.elim (unbordered q qpos qlt ?_)
    intro i hi
    have inside : i + r < m := by dsimp [q] at hi; omega
    have hshift : i + r = m - p + (i + q) := by dsimp [q]; omega
    calc
      f i = f (i + r) := periodR i inside
      _ = f ((i + r) % p) := valueAtMod periodP hp (i + r) inside
      _ = f (i + q) := by simp only [hshift, Nat.add_mod, hbase, Nat.zero_add, Nat.mod_eq_of_lt hi]

/-- Multiply the weights of the letters at `start, …, start+count-1`. -/
def rangeProduct (weight : Nat → Int) (start : Nat) : Nat → Int
  | 0 => 1
  | k + 1 => rangeProduct weight start k * weight (start + k)

theorem rangeProductAdd (weight : Nat → Int) (start a b : Nat) :
    rangeProduct weight start (a + b) =
      rangeProduct weight start a * rangeProduct weight (start + a) b := by
  induction b with
  | zero => simp [rangeProduct]
  | succ b ih =>
    change rangeProduct weight start (a + b) * weight (start + (a + b)) =
      rangeProduct weight start a * (rangeProduct weight (start + a) b * weight (start + a + b))
    rw [ih, Int.mul_assoc, Nat.add_assoc]

theorem rangeProductShift {weight : Nat → Int} {m p : Nat}
    (period : Period weight m p) (start count : Nat) (bound : start + count + p ≤ m) :
    rangeProduct weight start count = rangeProduct weight (start + p) count := by
  induction count with
  | zero => rfl
  | succ count ih =>
    have hshort : start + count + p ≤ m := by omega
    have hindex : start + count + p < m := by omega
    have hletter : weight (start + count) = weight (start + p + count) := by
      calc
        weight (start + count) = weight (start + count + p) := period _ hindex
        _ = weight (start + p + count) := congrArg weight (by omega)
    simp only [rangeProduct, ih hshort, hletter]

theorem suffixProductOfMultiple {weight : Nat → Int} {m p : Nat}
    (period : Period weight m p) (k : Nat) (bound : p * k ≤ m) :
    rangeProduct weight (m - p * k) (p * k) =
      (rangeProduct weight (m - p) p) ^ k := by
  induction k with
  | zero => simp [rangeProduct, Int.pow_zero]
  | succ k ih =>
    have hbound : p * k + p ≤ m := by simpa only [Nat.mul_succ] using bound
    have hkp : p * k ≤ m := Nat.le_trans (Nat.le_add_right _ _) hbound
    have hpm : p ≤ m := Nat.le_trans (Nat.le_add_left _ _) hbound
    have splitIdx : m - (p * k + p) + p * k = m - p := by
      have both : (m - (p * k + p) + p * k) + p = (m - p) + p := by
        rw [Nat.add_assoc, Nat.sub_add_cancel hbound, Nat.sub_add_cancel hpm]
      exact Nat.add_right_cancel both
    have shiftIdx : m - (p * k + p) + p = m - p * k := by
      have both : (m - (p * k + p) + p) + p * k = (m - p * k) + p * k := by
        rw [Nat.add_assoc, Nat.add_comm p (p * k), Nat.sub_add_cancel hbound, Nat.sub_add_cancel hkp]
      exact Nat.add_right_cancel both
    have hlen : m - (p * k + p) + p * k + p ≤ m := by
      rw [splitIdx, Nat.sub_add_cancel hpm]
      exact Nat.le_refl m
    have hshift :
        rangeProduct weight (m - (p * k + p)) (p * k) =
          rangeProduct weight (m - p * k) (p * k) := by
      simpa only [shiftIdx] using
        (rangeProductShift period (m - (p * k + p)) (p * k) hlen)
    rw [Nat.mul_succ, rangeProductAdd, splitIdx, hshift, ih hkp, Int.pow_succ]

end BinaryAvoidance
