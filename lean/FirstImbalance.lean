import Lean

namespace ParityFormula

/-- Sum the first `n` values, with indices zero through `n - 1`. -/
def prefixSum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n + 1 => prefixSum f n + f n

theorem prefixSum_congr {f g : Nat → Int} {n : Nat}
    (agree : ∀ j, j < n → f j = g j) :
    prefixSum f n = prefixSum g n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have earlier : ∀ j, j < n → f j = g j :=
      fun j hj => agree j (by omega)
    have last : f n = g n := agree n (by omega)
    simp only [prefixSum, ih earlier, last]

theorem prefixSum_zero (n : Nat) :
    prefixSum (fun _ => (0 : Int)) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [prefixSum, ih]

theorem prefixSum_sub (f g : Nat → Int) (n : Nat) :
    prefixSum (fun j => f j - g j) n =
      prefixSum f n - prefixSum g n := by
  induction n with
  | zero => simp [prefixSum]
  | succ n ih =>
    simp only [prefixSum, ih]
    omega

/-- Coefficients of a single monomial. -/
def monomial (degree : Nat) (coefficient : Int) (n : Nat) : Int :=
  if n = degree then coefficient else 0

theorem prefixSum_monomial (f : Nat → Int) (degree : Nat)
    (coefficient : Int) (n : Nat) :
    prefixSum (fun j => f j * monomial degree coefficient j) n =
      if degree < n then f degree * coefficient else 0 := by
  induction n with
  | zero => simp [prefixSum, Nat.not_lt_zero]
  | succ n ih =>
    simp only [prefixSum, ih]
    by_cases before : degree < n
    · have beforeSucc : degree < n + 1 := by omega
      have distinct : n ≠ degree := by omega
      simp [monomial, distinct, before, beforeSucc]
    · by_cases same : n = degree
      · subst degree
        simp [monomial]
      · have after : ¬ degree < n + 1 := by omega
        simp [monomial, same, before, after]

/-- Coefficients after multiplication by `z ^ offset`. -/
def delay (offset : Nat) (f : Nat → Int) (n : Nat) : Int :=
  if offset ≤ n then f (n - offset) else 0

/-- The nonconstant part of the denominator after removing the geometric sum. -/
def normalized (p h : Nat) (s t : Int) (remainder : Nat → Int) (n : Nat) : Int :=
  -monomial h t n + remainder n - s * delay p remainder n

/-- Coefficients of the numerator `1 - s z^p` after normalization. -/
def numerator (p : Nat) (s : Int) (n : Nat) : Int :=
  monomial 0 1 n - monomial p s n

/-- Multiplication by a series whose constant coefficient has already been removed. -/
def convolutionTail (e u : Nat → Int) (n : Nat) : Int :=
  prefixSum (fun j => e (n - j) * u j) n

theorem convolutionTail_numerator (e : Nat → Int) (p n : Nat) (s : Int) :
    convolutionTail e (numerator p s) n =
      (if 0 < n then e n else 0) -
      (if p < n then e (n - p) * s else 0) := by
  unfold convolutionTail numerator
  simp only [Int.mul_sub]
  rw [prefixSum_sub, prefixSum_monomial, prefixSum_monomial]
  simp

theorem normalized_below {p r h : Nat} {s t : Int} {remainder : Nat → Int}
    (before : ∀ n, n < r → remainder n = 0)
    (later : r ≤ h) {n : Nat} (small : n < r) :
    normalized p h s t remainder n = 0 := by
  have notAt : n ≠ h := by omega
  have subSmall : n - p < r := by omega
  simp [normalized, monomial, notAt, before n small, delay, before _ subSmall]

theorem recurrence_below {e u : Nat → Int} {p r : Nat} {s : Int}
    (eBefore : ∀ n, n < r → e n = 0)
    (equation : ∀ n, u n + convolutionTail e u n = numerator p s n)
    {n : Nat} (small : n < r) :
    u n = numerator p s n := by
  have vanishes : convolutionTail e u n = 0 := by
    unfold convolutionTail
    rw [← prefixSum_zero n]
    apply prefixSum_congr
    intro j _
    have less : n - j < r := by omega
    simp [eBefore _ less]
  simpa [vanishes] using equation n

theorem recurrence_through {e u : Nat → Int} {p r : Nat} {s : Int}
    (separated : p < r)
    (eBefore : ∀ n, n < r → e n = 0)
    (equation : ∀ n, u n + convolutionTail e u n = numerator p s n)
    {n : Nat} (through : n ≤ p + r) :
    u n + convolutionTail e (numerator p s) n = numerator p s n := by
  have replace : convolutionTail e u n = convolutionTail e (numerator p s) n := by
    unfold convolutionTail
    apply prefixSum_congr
    intro j _
    by_cases low : n - j < r
    · simp [eBefore _ low]
    · have jSmall : j < r := by omega
      rw [recurrence_below eBefore equation jSmall]
  rw [← replace]
  exact equation n

/-- First overflow of the coefficients of the normalized inverse.

`p` is the least positive period and `r` the least period not divisible by
`p`. The input `remainder` contains the nonmultiple terms of the original
denominator, `m` is its degree, and `h` is the first multiple of `p` above
`m`. The recurrence is the coefficient equation after multiplying the
denominator and numerator by `1 - s z^p`.
-/
theorem first_overflow_of_normalized_recurrence
    {m p r h : Nat} {s t : Int} {remainder u : Nat → Int}
    (pPositive : 0 < p) (separated : p < r)
    (remainderBelowDegree : r ≤ m) (overlap : m < p + r)
    (hAboveDegree : m < h) (hDistinct : h ≠ p + r)
    (sSign : s = 1 ∨ s = -1) (tSign : t = 1 ∨ t = -1)
    (remainderBefore : ∀ n, n < r → remainder n = 0)
    (remainderAfter : ∀ n, m < n → remainder n = 0)
    (remainderBound : ∀ n, -1 ≤ remainder n ∧ remainder n ≤ 1)
    (firstSign : remainder r = 1 ∨ remainder r = -1)
    (equation : ∀ n,
      u n + convolutionTail (normalized p h s t remainder) u n =
        numerator p s n) :
    (∀ n, n < p + r → -1 ≤ u n ∧ u n ≤ 1) ∧
      u (p + r) = 2 * (s * remainder r) ∧
      (u (p + r) = 2 ∨ u (p + r) = -2) := by
  have eBefore : ∀ n, n < r → normalized p h s t remainder n = 0 :=
    fun _ hSmall => normalized_below remainderBefore (by omega) hSmall
  have uBelow : ∀ n, n < r → u n = numerator p s n :=
    fun _ hSmall => recurrence_below eBefore equation hSmall
  have uHigher : ∀ n, r ≤ n → n ≤ p + r →
      u n + normalized p h s t remainder n -
        normalized p h s t remainder (n - p) * s = 0 := by
    intro n lower upper
    have nPositive : 0 < n := by omega
    have pBefore : p < n := by omega
    have nNotZero : n ≠ 0 := by omega
    have nNotP : n ≠ p := by omega
    have raw := recurrence_through separated eBefore equation upper
    rw [convolutionTail_numerator] at raw
    simp [numerator, monomial, nNotZero, nNotP, nPositive, pBefore] at raw
    omega
  constructor
  · intro n beforePeak
    by_cases beforeR : n < r
    · rw [uBelow n beforeR]
      rcases sSign with hs | hs <;>
        by_cases atZero : n = 0 <;> by_cases atP : n = p <;>
        simp [numerator, monomial, hs, atZero, atP] <;> omega
    · have pLe : p ≤ n := by omega
      have rAfterShift : n - p < r := by omega
      have raw := uHigher n (by omega) (by omega)
      rw [eBefore _ rAfterShift] at raw
      simp [normalized, delay, pLe, remainderBefore _ rAfterShift] at raw
      by_cases atH : n = h
      · have beyond : m < n := by omega
        rw [remainderAfter _ beyond] at raw
        subst h
        rcases tSign with ht | ht <;> simp [monomial, ht] at raw <;> omega
      · simp [monomial, atH] at raw
        have bound := remainderBound n
        omega
  · have peakShift : p + r - p = r := by omega
    have peakLe : p ≤ p + r := by omega
    have pLeR : p ≤ r := by omega
    have rSubSmall : r - p < r := by omega
    have rNotH : r ≠ h := by omega
    have peakNotH : p + r ≠ h := by omega
    have atR : normalized p h s t remainder r = remainder r := by
      simp [normalized, monomial, rNotH, delay, pLeR, remainderBefore _ rSubSmall]
    have atPeak : normalized p h s t remainder (p + r) = -(s * remainder r) := by
      simp [normalized, monomial, peakNotH, delay, peakLe, peakShift,
        remainderAfter _ overlap]
    have raw := uHigher (p + r) (by omega) (by omega)
    rw [peakShift, atR, atPeak, Int.mul_comm (remainder r) s] at raw
    have peak : u (p + r) = 2 * (s * remainder r) := by omega
    refine ⟨peak, ?_⟩
    rcases sSign with hs | hs <;> rcases firstSign with hf | hf <;>
      simp [peak, hs, hf]

/-- Coefficients of `1 - ε z^m U(z)` from the coefficients of `U(z)`. -/
def parityCoefficients (m : Nat) (epsilon : Int) (u : Nat → Int) (n : Nat) : Int :=
  monomial 0 1 n - epsilon * delay m u n

/-- Convert the first overflow of the inverse into the first parity imbalance. -/
theorem first_overflow_after_delay
    {m peak : Nat} {epsilon : Int} {u : Nat → Int}
    (mPositive : 0 < m) (epsilonSign : epsilon = 1 ∨ epsilon = -1)
    (before : ∀ n, n < peak → -1 ≤ u n ∧ u n ≤ 1)
    (atPeak : u peak = 2 ∨ u peak = -2) :
    (∀ n, n < m + peak →
      -1 ≤ parityCoefficients m epsilon u n ∧
        parityCoefficients m epsilon u n ≤ 1) ∧
      (parityCoefficients m epsilon u (m + peak) = 2 ∨
        parityCoefficients m epsilon u (m + peak) = -2) := by
  constructor
  · intro n early
    by_cases inRange : m ≤ n
    · have noConstant : n ≠ 0 := by omega
      have earlyAfterShift : n - m < peak := by omega
      have hBound := before (n - m) earlyAfterShift
      rcases epsilonSign with he | he <;>
        simp [parityCoefficients, monomial, delay, inRange, noConstant, he] <;>
        omega
    · have mNotZero : m ≠ 0 := by omega
      by_cases atZero : n = 0 <;>
        simp [parityCoefficients, monomial, delay, inRange, atZero, mNotZero] <;>
        omega
  · have inRange : m ≤ m + peak := by omega
    have noConstant : m + peak ≠ 0 := by omega
    have exactShift : m + peak - m = peak := by omega
    rcases epsilonSign with he | he <;> rcases atPeak with hu | hu <;>
      simp [parityCoefficients, monomial, delay, inRange, noConstant, exactShift, he, hu]

end ParityFormula
