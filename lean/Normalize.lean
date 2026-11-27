import FirstImbalance

namespace ParityFormula

theorem prefixSum_add (f g : Nat → Int) (n : Nat) :
    prefixSum (fun j => f j + g j) n = prefixSum f n + prefixSum g n := by
  induction n with
  | zero => simp [prefixSum]
  | succ n ih =>
    simp only [prefixSum, ih]
    omega

theorem prefixSum_smul (c : Int) (f : Nat → Int) (n : Nat) :
    prefixSum (fun j => c * f j) n = c * prefixSum f n := by
  induction n with
  | zero => simp [prefixSum]
  | succ n ih => simp [prefixSum, ih, Int.mul_add]

/-- Extending a sum beyond its original index by zero terms leaves it unchanged. -/
theorem prefixSum_truncate {f : Nat → Int} {k n : Nat}
    (length : k ≤ n) (vanishes : ∀ j, k ≤ j → j < n → f j = 0) :
    prefixSum f n = prefixSum f k := by
  induction n with
  | zero =>
    have hk : k = 0 := by omega
    simp [hk]
  | succ n ih =>
    by_cases same : k = n + 1
    · simp [same]
    · have smaller : k ≤ n := by omega
      have previous := ih smaller (fun j lower upper => vanishes j lower (by omega))
      rw [prefixSum, vanishes n smaller (by omega), previous, Int.add_zero]

theorem prefixSum_shift_one (f : Nat → Int) (n : Nat) :
    prefixSum f (n + 1) = f 0 + prefixSum (fun j => f (j + 1)) n := by
  induction n with
  | zero => simp [prefixSum]
  | succ n ih =>
    change prefixSum f (n + 1) + f (n + 1) =
      f 0 + (prefixSum (fun j => f (j + 1)) n + f (n + 1))
    rw [ih, Int.add_assoc]

theorem prefixSum_reverse (f : Nat → Int) (n : Nat) :
    prefixSum (fun j => f (n - j)) (n + 1) = prefixSum f (n + 1) := by
  induction n generalizing f with
  | zero => simp [prefixSum]
  | succ n ih =>
    rw [prefixSum_shift_one f (n + 1)]
    have inner : prefixSum (fun j => f (n + 1 - j)) (n + 1) =
        prefixSum (fun j => f ((n - j) + 1)) (n + 1) := by
      apply prefixSum_congr
      intro j bound
      have same : n + 1 - j = (n - j) + 1 := by omega
      rw [same]
    change prefixSum (fun j => f (n + 1 - j)) (n + 1) + f (n + 1 - (n + 1)) =
      f 0 + prefixSum (fun j => f (j + 1)) (n + 1)
    rw [inner, ih (fun j => f (j + 1)), Nat.sub_self, Int.add_comm]

/-- Coefficients of the product of two formal integer series. -/
def convolution (d u : Nat → Int) (n : Nat) : Int :=
  prefixSum (fun j => d (n - j) * u j) (n + 1)

theorem convolution_congr {d u d' u' : Nat → Int} {n : Nat}
    (dAgree : ∀ i, i ≤ n → d i = d' i)
    (uAgree : ∀ i, i ≤ n → u i = u' i) :
    convolution d u n = convolution d' u' n := by
  unfold convolution
  apply prefixSum_congr
  intro j range
  rw [dAgree _ (by omega), uAgree _ (by omega)]

theorem convolution_comm (d u : Nat → Int) (n : Nat) :
    convolution d u n = convolution u d n := by
  unfold convolution
  rw [← prefixSum_reverse (fun j => u (n - j) * d j) n]
  apply prefixSum_congr
  intro j bound
  have same : n - (n - j) = j := by omega
  rw [same, Int.mul_comm]

theorem convolution_add_left (a b u : Nat → Int) (n : Nat) :
    convolution (fun j => a j + b j) u n =
      convolution a u n + convolution b u n := by
  unfold convolution
  simp only [Int.add_mul]
  rw [prefixSum_add]

theorem convolution_sub_left (a b u : Nat → Int) (n : Nat) :
    convolution (fun j => a j - b j) u n =
      convolution a u n - convolution b u n := by
  unfold convolution
  simp only [Int.sub_mul]
  rw [prefixSum_sub]

theorem convolution_smul_left (c : Int) (a u : Nat → Int) (n : Nat) :
    convolution (fun j => c * a j) u n = c * convolution a u n := by
  unfold convolution
  simp only [Int.mul_assoc]
  rw [prefixSum_smul]

theorem convolution_add_right (a b u : Nat → Int) (n : Nat) :
    convolution u (fun j => a j + b j) n =
      convolution u a n + convolution u b n := by
  rw [convolution_comm u, convolution_add_left, convolution_comm a, convolution_comm b]

theorem convolution_sub_right (a b u : Nat → Int) (n : Nat) :
    convolution u (fun j => a j - b j) n =
      convolution u a n - convolution u b n := by
  rw [convolution_comm u, convolution_sub_left, convolution_comm a, convolution_comm b]

theorem convolution_smul_right (c : Int) (a u : Nat → Int) (n : Nat) :
    convolution u (fun j => c * a j) n = c * convolution u a n := by
  rw [convolution_comm u, convolution_smul_left, convolution_comm a]

theorem convolution_zero_left (u : Nat → Int) (n : Nat) :
    convolution (fun _ => 0) u n = 0 := by
  unfold convolution
  simp only [Int.zero_mul, prefixSum_zero]

theorem convolution_zero_right (u : Nat → Int) (n : Nat) :
    convolution u (fun _ => 0) n = 0 := by
  rw [convolution_comm, convolution_zero_left]

theorem convolution_monomial_zero_right (u : Nat → Int) (n : Nat) :
    convolution u (monomial 0 1) n = u n := by
  unfold convolution
  rw [prefixSum_monomial]
  simp

theorem convolution_monomial_zero_left (u : Nat → Int) (n : Nat) :
    convolution (monomial 0 1) u n = u n := by
  rw [convolution_comm, convolution_monomial_zero_right]

theorem convolution_delay_left (offset : Nat) (d u : Nat → Int) (n : Nat) :
    convolution (delay offset d) u n = delay offset (convolution d u) n := by
  by_cases enough : offset ≤ n
  · rw [delay, if_pos enough]
    unfold convolution
    have shorter : n - offset + 1 ≤ n + 1 := by omega
    have trim : prefixSum (fun j => delay offset d (n - j) * u j) (n + 1) =
        prefixSum (fun j => delay offset d (n - j) * u j) (n - offset + 1) := by
      apply prefixSum_truncate shorter
      intro j lower _
      have absent : ¬ offset ≤ n - j := by omega
      simp [delay, absent]
    rw [trim]
    apply prefixSum_congr
    intro j bound
    have fits : offset ≤ n - j := by omega
    have same : n - j - offset = n - offset - j := by omega
    simp [delay, fits, same]
  · rw [delay, if_neg enough, convolution, ← prefixSum_zero (n + 1)]
    apply prefixSum_congr
    intro j _
    have absent : ¬ offset ≤ n - j := by omega
    simp [delay, absent]

theorem convolution_delay_right (offset : Nat) (d u : Nat → Int) (n : Nat) :
    convolution d (delay offset u) n = delay offset (convolution d u) n := by
  rw [convolution_comm d, convolution_delay_left]
  simp only [delay, convolution_comm u]

theorem delay_monomial_zero (offset : Nat) (c : Int) :
    delay offset (monomial 0 c) = monomial offset c := by
  funext n
  by_cases equal : n = offset
  · subst n
    simp [delay, monomial]
  · by_cases enough : offset ≤ n
    · have nonzero : n - offset ≠ 0 := by omega
      simp [delay, monomial, equal, enough, nonzero]
    · simp [delay, monomial, equal, enough]

theorem smul_monomial (c : Int) (degree : Nat) (coefficient : Int) (n : Nat) :
    c * monomial degree coefficient n = monomial degree (c * coefficient) n := by
  by_cases equal : n = degree <;> simp [monomial, equal]

theorem convolution_monomial_left (degree : Nat) (coefficient : Int)
    (u : Nat → Int) (n : Nat) :
    convolution (monomial degree coefficient) u n = coefficient * delay degree u n := by
  have asDelay : monomial degree coefficient = fun j =>
      coefficient * delay degree (monomial 0 1) j := by
    funext j
    rw [delay_monomial_zero, smul_monomial, Int.mul_one]
  rw [asDelay, convolution_smul_left, convolution_delay_left]
  have identity : convolution (monomial 0 1) u = u :=
    funext (convolution_monomial_zero_left u)
  rw [identity]

/-- Multiply both sides of the original inverse equation by `1 - s z^p`. -/
theorem normalize_inverse {d u : Nat → Int} {p : Nat} {s : Int}
    (inverse : ∀ n, convolution d u n = monomial 0 1 n) :
    ∀ n, convolution (fun j => d j - s * delay p d j) u n = numerator p s n := by
  intro n
  rw [convolution_sub_left, convolution_smul_left, convolution_delay_left, inverse n]
  have fullInverse : convolution d u = monomial 0 1 := funext inverse
  rw [fullInverse, delay_monomial_zero, smul_monomial]
  simp [numerator]

/-- The first multiple of `p` strictly above `m`, for positive `p`. -/
def nextMultiple (m p : Nat) : Nat :=
  (m / p + 1) * p

theorem nextMultiple_spec {m p : Nat} (pPositive : 0 < p) :
    m < nextMultiple m p ∧ p ∣ nextMultiple m p ∧
      (∀ n, p ∣ n → m < n → nextMultiple m p ≤ n) := by
  unfold nextMultiple
  refine ⟨(Nat.div_lt_iff_lt_mul pPositive).mp (by omega),
    Nat.dvd_mul_left _ _, ?_⟩
  intro n divisible above
  have product : n / p * p = n := Nat.div_mul_cancel divisible
  have quotient : m / p < n / p := by
    apply (Nat.div_lt_iff_lt_mul pPositive).mpr
    rwa [product]
  simpa [product] using Nat.mul_le_mul_right p (show m / p + 1 ≤ n / p by omega)

/-- The geometric part of `D`, truncated immediately before its next term. -/
def geometric (p h : Nat) (s : Int) (n : Nat) : Int :=
  if n < h ∧ p ∣ n then s ^ (n / p) else 0

/-- The same geometric terms, restricted directly by the length of the word. -/
def geometricBelow (p m : Nat) (s : Int) (n : Nat) : Int :=
  if n ≤ m ∧ p ∣ n then s ^ (n / p) else 0

theorem geometric_eq_below {p m : Nat} {s : Int} (pPositive : 0 < p) :
    geometric p (nextMultiple m p) s = geometricBelow p m s := by
  funext n
  rcases nextMultiple_spec (m := m) pPositive with ⟨above, _, least⟩
  by_cases divisible : p ∣ n
  · by_cases below : n ≤ m
    · have enters : n < nextMultiple m p := by omega
      simp [geometric, geometricBelow, below, divisible, enters]
    · have leaves : ¬ n < nextMultiple m p := by
        have ge := least n divisible (by omega)
        omega
      simp [geometric, geometricBelow, below, divisible, leaves]
  · simp [geometric, geometricBelow, divisible]

theorem sign_pow (s : Int) (sSign : s = 1 ∨ s = -1) (n : Nat) :
    s ^ n = 1 ∨ s ^ n = -1 := by
  induction n with
  | zero => exact Or.inl (Int.pow_zero s)
  | succ n ih =>
    rw [Int.pow_succ]
    rcases sSign with hs | hs <;> rcases ih with power | power <;>
      rw [power, hs] <;> decide

/-- Multiplication by `1 - s z^p` cancels the intermediate geometric terms. -/
theorem geometric_difference {p h : Nat} {s : Int}
    (pPositive : 0 < p) (hPositive : 0 < h) (hMultiple : p ∣ h) (n : Nat) :
    geometric p h s n - s * delay p (geometric p h s) n =
      monomial 0 1 n - monomial h (s ^ (h / p)) n := by
  have pLeH := Nat.le_of_dvd hPositive hMultiple
  by_cases nZero : n = 0
  · subst n
    have pNotZero : ¬ p ≤ 0 := by omega
    have hNotZero : 0 ≠ h := by omega
    simp [geometric, delay, monomial, pNotZero, hNotZero, hPositive, Nat.dvd_zero,
      Int.pow_zero]
  · by_cases pFits : p ≤ n
    · have equivalence : p ∣ n ↔ p ∣ n - p := by
        constructor
        · intro hn
          exact Nat.dvd_sub pFits hn (Nat.dvd_refl p)
        · intro hn
          have combined := Nat.dvd_add hn (Nat.dvd_refl p)
          simpa [Nat.sub_add_cancel pFits] using combined
      have expanded : s ^ (n / p) = s * s ^ ((n - p) / p) := by
        rw [Nat.div_eq_sub_div pPositive pFits, Int.pow_succ]
        exact Int.mul_comm _ _
      by_cases divides : p ∣ n
      · have dividesShift : p ∣ n - p := equivalence.mp divides
        by_cases before : n < h
        · have beforeShift : n - p < h := by omega
          have notH : n ≠ h := by omega
          simp [geometric, delay, monomial, pFits, before, beforeShift, notH,
            nZero, divides, dividesShift, expanded]
        · by_cases atH : n = h
          · have beforeShift : n - p < h := by omega
            subst h
            simp [geometric, delay, monomial, pFits, beforeShift, nZero,
              dividesShift, expanded]
          · have after : h < n := by omega
            have beyondH := Nat.dvd_sub (show h ≤ n by omega) divides hMultiple
            have positiveDifference : 0 < n - h := by omega
            have atLeastP := Nat.le_of_dvd positiveDifference beyondH
            have beyondShift : ¬ n - p < h := by omega
            simp [geometric, delay, monomial, pFits, before, beyondShift, atH, nZero]
      · have notDividesShift : ¬ p ∣ n - p := fun hd => divides (equivalence.mpr hd)
        have notH : n ≠ h := fun hn => divides (by simpa [hn] using hMultiple)
        simp [geometric, delay, monomial, pFits, divides, notDividesShift, nZero, notH]
    · have nPositive : 0 < n := by omega
      have notDivides : ¬ p ∣ n := fun hd => pFits (Nat.le_of_dvd nPositive hd)
      have notH : n ≠ h := by omega
      simp [geometric, delay, monomial, pFits, notDivides, notH, nZero]

theorem normalized_denominator_of_split
    {d remainder : Nat → Int} {p h : Nat} {s : Int}
    (pPositive : 0 < p) (hPositive : 0 < h) (hMultiple : p ∣ h)
    (split : ∀ n, d n = geometric p h s n + remainder n) :
    ∀ n, d n - s * delay p d n =
      monomial 0 1 n + normalized p h s (s ^ (h / p)) remainder n := by
  intro n
  have shifted : delay p d n =
      delay p (geometric p h s) n + delay p remainder n := by
    by_cases fits : p ≤ n <;> simp [delay, fits, split]
  rw [split n, shifted, Int.mul_add]
  have firstLast := geometric_difference (s := s) pPositive hPositive hMultiple n
  unfold normalized
  omega

theorem convolution_eq_tail_of_zero {e : Nat → Int} (eZero : e 0 = 0)
    (u : Nat → Int) (n : Nat) :
    convolution e u n = convolutionTail e u n := by
  simp [convolution, convolutionTail, prefixSum, eZero]

theorem first_overflow_of_geometric_split
    {d remainder u : Nat → Int} {m p r h : Nat} {s : Int}
    (pPositive : 0 < p) (separated : p < r)
    (remainderBelowDegree : r ≤ m) (overlap : m < p + r)
    (hAboveDegree : m < h) (hMultiple : p ∣ h) (hDistinct : h ≠ p + r)
    (sSign : s = 1 ∨ s = -1)
    (remainderBefore : ∀ n, n < r → remainder n = 0)
    (remainderAfter : ∀ n, m < n → remainder n = 0)
    (remainderBound : ∀ n, -1 ≤ remainder n ∧ remainder n ≤ 1)
    (firstSign : remainder r = 1 ∨ remainder r = -1)
    (split : ∀ n, d n = geometric p h s n + remainder n)
    (inverse : ∀ n, convolution d u n = monomial 0 1 n) :
    (∀ n, n < p + r → -1 ≤ u n ∧ u n ≤ 1) ∧
      u (p + r) = 2 * (s * remainder r) ∧
      (u (p + r) = 2 ∨ u (p + r) = -2) := by
  have poly := normalized_denominator_of_split pPositive (by omega) hMultiple split
  have shifted := normalize_inverse (p := p) (s := s) inverse
  rw [funext poly] at shifted
  have eZero : normalized p h s (s ^ (h / p)) remainder 0 = 0 :=
    normalized_below remainderBefore (by omega) (by omega)
  have equation : ∀ n,
      u n + convolutionTail (normalized p h s (s ^ (h / p)) remainder) u n =
        numerator p s n := by
    intro n
    have atN := shifted n
    rwa [convolution_add_left, convolution_monomial_zero_left,
      convolution_eq_tail_of_zero eZero] at atN
  exact first_overflow_of_normalized_recurrence pPositive separated remainderBelowDegree
    overlap hAboveDegree hDistinct sSign (sign_pow _ sSign _) remainderBefore
    remainderAfter remainderBound firstSign equation

/-- With no nonmultiple terms, the inverse is bounded at every index. -/
theorem geometric_inverse_bounded {p h : Nat} {s : Int} {u : Nat → Int}
    (pPositive : 0 < p) (pSmaller : p < h) (hMultiple : p ∣ h)
    (sSign : s = 1 ∨ s = -1)
    (inverse : ∀ n, convolution (geometric p h s) u n = monomial 0 1 n) :
    ∀ n, -1 ≤ u n ∧ u n ≤ 1 := by
  have normalizedEq := normalize_inverse (p := p) (s := s) inverse
  rw [funext (geometric_difference (s := s) pPositive (by omega) hMultiple)] at normalizedEq
  have recurrence : ∀ n, u n - s ^ (h / p) * delay h u n = numerator p s n := by
    intro n
    have atN := normalizedEq n
    rwa [convolution_sub_left, convolution_monomial_zero_left, convolution_monomial_left] at atN
  intro n
  induction n using Nat.strongInductionOn with
  | ind n ih =>
    have atN := recurrence n
    by_cases enough : h ≤ n
    · have nonzero : n ≠ 0 := by omega
      have notP : n ≠ p := by omega
      have earlier := ih (n - h) (by omega)
      rcases sign_pow s sSign (h / p) with hs | hs <;>
        simp [numerator, monomial, delay, enough, nonzero, notP, hs] at atN <;>
        omega
    · rw [show delay h u n = 0 by simp [delay, enough], Int.mul_zero, Int.sub_zero] at atN
      rw [atN]
      rcases sSign with hs | hs <;>
        by_cases atZero : n = 0 <;> by_cases atP : n = p <;>
        simp [numerator, monomial, hs, atZero, atP] <;>
        omega

/-- Pass the uniform bound from the inverse series to the parity coefficients. -/
theorem parity_coefficients_bounded {m : Nat} {epsilon : Int} {u : Nat → Int}
    (mPositive : 0 < m) (epsilonSign : epsilon = 1 ∨ epsilon = -1)
    (bound : ∀ n, -1 ≤ u n ∧ u n ≤ 1) :
    ∀ n, -1 ≤ parityCoefficients m epsilon u n ∧ parityCoefficients m epsilon u n ≤ 1 := by
  intro n
  by_cases inRange : m ≤ n
  · have noConstant : n ≠ 0 := by omega
    have atShift := bound (n - m)
    rcases epsilonSign with he | he <;>
      simp [parityCoefficients, monomial, delay, inRange, noConstant, he] <;>
      omega
  · have mNotZero : m ≠ 0 := by omega
    by_cases atZero : n = 0 <;>
      simp [parityCoefficients, monomial, delay, inRange, atZero, mNotZero] <;>
      omega

end ParityFormula
