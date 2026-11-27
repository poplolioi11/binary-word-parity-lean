import FirstOccurrence
import WeightedWords
import FirstImbalance

namespace ParityWord

open ParityFormula

noncomputable local instance propDecision (p : Prop) : Decidable p := Classical.propDecidable p

noncomputable def avoidingWords (f : Word) (n : Nat) :=
  keep (Avoids f) (binaryWords n)

noncomputable def firstHitWords (f : Word) (n : Nat) :=
  keep (FirstHitEnd f) (binaryWords n)

/-- One unit for each even word and minus one unit for each odd word. -/
noncomputable def avoidanceIndex (f : Word) (n : Nat) : Int :=
  intSum signWord (avoidingWords f n)

noncomputable def firstHitIndex (f : Word) (n : Nat) : Int :=
  intSum signWord (firstHitWords f n)

theorem mem_avoidingWords (f : Word) (n : Nat) (x : Word) :
    x ∈ avoidingWords f n ↔ x.length = n ∧ Avoids f x := by
  rw [avoidingWords, mem_keep_iff, mem_binaryWords]

theorem mem_firstHitWords (f : Word) (n : Nat) (x : Word) :
    x ∈ firstHitWords f n ↔ x.length = n ∧ FirstHitEnd f x := by
  rw [firstHitWords, mem_keep_iff, mem_binaryWords]

private theorem avoidingWords_distinct (f : Word) (n : Nat) :
    distinct (avoidingWords f n) := distinct_keep _ _ (distinct_binaryWords n)

private theorem firstHitWords_distinct (f : Word) (n : Nat) :
    distinct (firstHitWords f n) := distinct_keep _ _ (distinct_binaryWords n)

private theorem sign_snoc (x : Word) (b : Bool) :
    signWord (x ++ [b]) = signWord x * (if b then -1 else 1) := by
  rw [signWord_append]
  cases b <;> rfl

theorem firstHitIndex_before {f : Word} {n : Nat} (short : n < f.length) :
    firstHitIndex f n = 0 := by
  unfold firstHitIndex
  apply intSum_ext signWord _ [] (firstHitWords_distinct f n) (by trivial)
  intro x
  constructor
  · intro hx
    obtain ⟨hlen, p, rfl, _⟩ := (mem_firstHitWords f n x).mp hx
    simp at hlen
    omega
  · simp

/-- Appending either bit gives opposite weights. The resulting words divide
into avoiding words and words whose first hit ends at the appended bit. -/
theorem avoidance_add_firstHit (f : Word) (hf : 0 < f.length) (n : Nat) :
    avoidanceIndex f n + firstHitIndex f n = monomial 0 1 n := by
  cases n with
  | zero =>
    have hAvoid := avoids_empty hf
    rw [firstHitIndex_before hf]
    simp [avoidanceIndex, avoidingWords, keep, binaryWords, intSum, hAvoid, signWord,
      monomial]
  | succ n =>
    let xs := avoidingWords f n
    let zeroWords := xs.map (fun x => x ++ [false])
    let oneWords := xs.map (fun x => x ++ [true])
    have hSets :
        intSum signWord (avoidingWords f (n+1) ++ firstHitWords f (n+1)) =
        intSum signWord (zeroWords ++ oneWords) := by
      apply intSum_ext
      · apply distinct_append _ _ (avoidingWords_distinct f (n+1))
          (firstHitWords_distinct f (n+1))
        intro x ha hb
        exact avoids_not_firstHitEnd ((mem_avoidingWords f (n+1) x).mp ha).2
          ((mem_firstHitWords f (n+1) x).mp hb).2
      · apply distinct_append
        · exact distinct_map _ (avoidingWords_distinct f n) (fun _ _ _ _ h => (snoc_unique h).1)
        · exact distinct_map _ (avoidingWords_distinct f n) (fun _ _ _ _ h => (snoc_unique h).1)
        · intro x h₀ h₁
          obtain ⟨a, _, ha⟩ := mem_map_iff.mp h₀
          obtain ⟨b, _, hb⟩ := mem_map_iff.mp h₁
          have := (snoc_unique (ha.trans hb.symm)).2
          contradiction
      · intro x
        rw [mem_append_iff, mem_append_iff, mem_avoidingWords, mem_firstHitWords]
        change (x.length = n+1 ∧ Avoids f x) ∨
            (x.length = n+1 ∧ FirstHitEnd f x) ↔
            x ∈ xs.map (fun a => a ++ [false]) ∨ x ∈ xs.map (fun a => a ++ [true])
        rw [mem_map_iff, mem_map_iff]
        constructor
        · intro h
          have hlen : x.length = n+1 := h.elim And.left And.left
          have hnon : x ≠ [] := by rintro rfl; simp at hlen
          have hClass : Avoids f x ∨ FirstHitEnd f x :=
            h.elim (fun ha => Or.inl ha.2) (fun hh => Or.inr hh.2)
          obtain ⟨a, b, ha, rfl⟩ := (appendBit_iff f x).mpr ⟨hnon, hClass⟩
          have hmem : a ∈ xs := (mem_avoidingWords f n a).mpr ⟨by simpa using hlen, ha⟩
          cases b with
          | false => exact Or.inl ⟨a, hmem, rfl⟩
          | true => exact Or.inr ⟨a, hmem, rfl⟩
        · intro h
          have hex : ∃ a b, a ∈ xs ∧ x = a ++ [b] := by
            rcases h with ⟨a, ha, hx⟩ | ⟨a, ha, hx⟩
            · exact ⟨a, false, ha, hx.symm⟩
            · exact ⟨a, true, ha, hx.symm⟩
          obtain ⟨a, b, ha, hx⟩ := hex
          have ha' := (mem_avoidingWords f n a).mp ha
          have hlen : x.length = n + 1 := by simp [hx, ha'.1]
          rcases ((appendBit_iff f x).mp ⟨a, b, ha'.2, hx⟩).2 with hav | hhit
          · exact Or.inl ⟨hlen, hav⟩
          · exact Or.inr ⟨hlen, hhit⟩
    calc
      avoidanceIndex f (n+1) + firstHitIndex f (n+1) =
          intSum signWord (avoidingWords f (n+1) ++ firstHitWords f (n+1)) :=
        (intSum_append _ _ _).symm
      _ = intSum signWord (zeroWords ++ oneWords) := hSets
      _ = monomial 0 1 (n+1) := by
        simp only [zeroWords, oneWords, intSum_append, intSum_map, sign_snoc, Bool.false_eq_true,
          ↓reduceIte, intSum_mul]
        simp [monomial, Int.mul_neg] <;> omega

noncomputable def overlapCoeff (f : Word) (s : Nat) : Int :=
  if Overlap f s then signWord (f.drop (f.length - s)) else 0

noncomputable def joinGroup (f : Word) (n j : Nat) : List Word :=
  if Overlap f (n-j) then
    (firstHitWords f j).map (fun x => x ++ f.drop (f.length - (n-j)))
  else []

noncomputable def joinedBefore (f : Word) (n : Nat) : Nat → List Word
  | 0 => []
  | j+1 => joinedBefore f n j ++ joinGroup f n j

private theorem joinGroup_mem (f : Word) (n j : Nat) (x : Word) :
    x ∈ joinGroup f n j ↔ ∃ hit : Word, hit.length = j ∧ FirstHitEnd f hit ∧
      Overlap f (n-j) ∧ x = hit ++ f.drop (f.length - (n-j)) := by
  by_cases hs : Overlap f (n-j)
  · rw [joinGroup, if_pos hs, mem_map_iff]
    simp only [mem_firstHitWords]
    constructor
    · rintro ⟨hit, ⟨hlen, hh⟩, he⟩
      exact ⟨hit, hlen, hh, hs, he.symm⟩
    · rintro ⟨hit, hlen, hh, _, he⟩
      exact ⟨hit, ⟨hlen, hh⟩, he.symm⟩
  · rw [joinGroup, if_neg hs]
    constructor
    · simp
    · rintro ⟨hit, _, _, h, _⟩
      exact (hs h).elim

private theorem joinedBefore_mem (f : Word) (n lim : Nat) (x : Word) :
    x ∈ joinedBefore f n lim ↔ ∃ j, j < lim ∧ x ∈ joinGroup f n j := by
  induction lim with
  | zero => simp [joinedBefore, Nat.not_lt_zero]
  | succ lim ih =>
    rw [joinedBefore, mem_append_iff, ih]
    constructor
    · rintro (⟨j, hj, hm⟩ | hm)
      · exact ⟨j, by omega, hm⟩
      · exact ⟨lim, by omega, hm⟩
    · rintro ⟨j, hj, hm⟩
      by_cases e : j = lim
      · exact Or.inr (e ▸ hm)
      · exact Or.inl ⟨j, by omega, hm⟩

private theorem joinGroup_distinct (f : Word) (n j : Nat) :
    distinct (joinGroup f n j) := by
  by_cases h : Overlap f (n-j)
  · rw [joinGroup, if_pos h]
    apply distinct_map _ (firstHitWords_distinct f j)
    intro x y hx hy e
    have h₁ := ((mem_firstHitWords f j x).mp hx).2
    have h₂ := ((mem_firstHitWords f j y).mp hy).2
    exact (firstHitOverlap_unique h₁ h₂ h h rfl e).1
  · rw [joinGroup, if_neg h]
    trivial

private theorem joinedBefore_distinct (f : Word) (n lim : Nat) :
    distinct (joinedBefore f n lim) := by
  induction lim with
  | zero => trivial
  | succ lim ih =>
    rw [joinedBefore]
    refine distinct_append _ _ ih (joinGroup_distinct f n lim) ?_
    intro x hSmall hLast
    obtain ⟨j, hj, hJ⟩ := (joinedBefore_mem f n lim x).mp hSmall
    obtain ⟨v, hvl, hV, hvO, hX⟩ := (joinGroup_mem f n j x).mp hJ
    obtain ⟨w, hwl, hW, hwO, hX'⟩ := (joinGroup_mem f n lim x).mp hLast
    have h := congrArg List.length (firstHitOverlap_unique hV hW hvO hwO hX hX').1
    omega

private theorem joinedBefore_count (f : Word) (n lim : Nat) :
    intSum signWord (joinedBefore f n lim) =
      prefixSum (fun j => overlapCoeff f (n-j) * firstHitIndex f j) lim := by
  induction lim with
  | zero => rfl
  | succ lim ih =>
    rw [joinedBefore, intSum_append, prefixSum, ih]
    have hs : intSum signWord (joinGroup f n lim) =
        overlapCoeff f (n-lim) * firstHitIndex f lim := by
      by_cases h : Overlap f (n-lim)
      · simp only [joinGroup, overlapCoeff, if_pos h, intSum_map,
          signWord_append, intSum_mul, firstHitIndex, Int.mul_comm]
      · simp [joinGroup, overlapCoeff, h, intSum]
    rw [hs]

/-- The signed sum for an avoiding prefix with the entire pattern appended
equals the sum for a first hit with the permitted overlapping tail appended. -/
theorem firstHit_overlap_identity (f : Word) (n : Nat) :
    delay f.length (fun j => signWord f * avoidanceIndex f j) n =
      prefixSum (fun j => overlapCoeff f (n-j) * firstHitIndex f j) (n+1) := by
  let left := if f.length ≤ n then
    (avoidingWords f (n-f.length)).map (fun x => x ++ f) else []
  have leftCount : intSum signWord left =
      delay f.length (fun j => signWord f * avoidanceIndex f j) n := by
    by_cases h : f.length ≤ n
    · simp only [left, delay, if_pos h, intSum_map, signWord_append, intSum_mul,
        avoidanceIndex]
      rw [Int.mul_comm]
    · simp [left, delay, h, intSum]
  have leftDistinct : distinct left := by
    by_cases h : f.length ≤ n
    · simp only [left, if_pos h]
      apply distinct_map _ (avoidingWords_distinct f (n-f.length))
      intro x y _hx _hy he
      exact avoids_appendPattern_unique rfl he
    · simp [left, h, distinct]
  have leftMem (x : Word) : x ∈ left ↔
      x.length = n ∧ ∃ a, Avoids f a ∧ x = a ++ f := by
    by_cases h : f.length ≤ n
    · simp only [left, if_pos h, mem_map_iff, mem_avoidingWords]
      constructor
      · rintro ⟨a, ⟨hlen, ha⟩, he⟩
        have hxLen : x.length = n := by rw [← he]; simp; omega
        exact ⟨hxLen, a, ha, he.symm⟩
      · rintro ⟨hlen, a, ha, rfl⟩
        have haLen : a.length = n - f.length := by simp at hlen; omega
        exact ⟨a, ⟨haLen, ha⟩, rfl⟩
    · simp only [left, if_neg h]
      constructor
      · simp
      · rintro ⟨hlen, a, _ha, rfl⟩
        simp at hlen
        omega
  rw [← leftCount, ← joinedBefore_count]
  apply intSum_ext _ _ _ leftDistinct (joinedBefore_distinct f n (n+1))
  intro x
  rw [leftMem, joinedBefore_mem]
  constructor
  · rintro ⟨hlen, h⟩
    obtain ⟨hit, s, hH, hS, hX⟩ := (firstHitOverlap_iff f x).mp h
    have hLen := firstHitOverlap_length hS hX
    have hShift : n-hit.length = s := by omega
    refine ⟨hit.length, by omega, (joinGroup_mem f n hit.length x).mpr ?_⟩
    rw [hShift]
    exact ⟨hit, rfl, hH, hS, hX⟩
  · rintro ⟨j, hj, h⟩
    obtain ⟨hit, hHitLen, hH, hS, hX⟩ := (joinGroup_mem f n j x).mp h
    have hLen := firstHitOverlap_length hS hX
    exact ⟨by omega, (firstHitOverlap_iff f x).mpr ⟨hit, n-j, hH, hS, hX⟩⟩

end ParityWord
