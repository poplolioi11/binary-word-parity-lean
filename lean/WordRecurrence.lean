import SignedWords
import Normalize

namespace ParityWord

open ParityFormula

noncomputable def signedDenominator (f : Word) (n : Nat) : Int :=
  overlapCoeff f n + monomial f.length (signWord f) n

noncomputable def inverseCoefficients (f : Word) (n : Nat) : Int :=
  signWord f * firstHitIndex f (f.length + n)

private theorem monomial_eq_scaled_delay (d : Nat) (c : Int) :
    monomial d c = fun n => c * delay d (monomial 0 1) n := by
  funext n
  by_cases he : n = d
  · subst n
    simp [monomial, delay]
  · by_cases hle : d ≤ n
    · have nz : n-d ≠ 0 := by omega
      simp [monomial, delay, he, hle, nz]
    · simp [monomial, delay, he, hle]

private theorem convolution_monomial_left (d : Nat) (c : Int)
    (u : Nat → Int) (n : Nat) :
    convolution (monomial d c) u n = c * delay d u n := by
  rw [monomial_eq_scaled_delay, convolution_smul_left, convolution_delay_left]
  congr 1
  apply congrArg (fun v => delay d v n)
  funext k
  exact convolution_monomial_zero_left u k

theorem signedDenominator_firstHit (f : Word) (hf : 0 < f.length) (n : Nat) :
    convolution (signedDenominator f) (firstHitIndex f) n =
      signWord f * delay f.length (monomial 0 1) n := by
  unfold signedDenominator
  rw [convolution_add_left, convolution_monomial_left]
  change prefixSum (fun j => overlapCoeff f (n-j) * firstHitIndex f j) (n+1) + _ = _
  rw [← firstHit_overlap_identity]
  by_cases h : f.length ≤ n
  · simp only [delay, if_pos h]
    rw [← Int.mul_add, avoidance_add_firstHit f hf]
  · simp [delay, h]

theorem firstHit_eq_scaled_inverse (f : Word) :
    firstHitIndex f = fun n => signWord f * delay f.length (inverseCoefficients f) n := by
  funext n
  by_cases h : f.length ≤ n
  · have e : f.length + (n-f.length) = n := by omega
    simp only [delay, if_pos h, inverseCoefficients, e]
    rcases signWord_unit f with s | s <;> rw [s] <;> omega
  · rw [firstHitIndex_before (by omega)]
    simp [delay, h]

theorem signedDenominator_inverse (f : Word) (hf : 0 < f.length) (n : Nat) :
    convolution (signedDenominator f) (inverseCoefficients f) n = monomial 0 1 n := by
  have h := signedDenominator_firstHit f hf (f.length+n)
  rw [firstHit_eq_scaled_inverse f, convolution_smul_right, convolution_delay_right] at h
  have hlen : f.length ≤ f.length+n := by omega
  have e : f.length+n-f.length = n := by omega
  simp only [delay, if_pos hlen, e] at h
  rcases signWord_unit f with s | s <;> rw [s] at h <;> omega

theorem avoidance_eq_parityCoefficients (f : Word) (hf : 0 < f.length) (n : Nat) :
    avoidanceIndex f n = parityCoefficients f.length (signWord f) (inverseCoefficients f) n := by
  have h := avoidance_add_firstHit f hf n
  rw [firstHit_eq_scaled_inverse f] at h
  unfold parityCoefficients
  simp only at h
  omega

end ParityWord
