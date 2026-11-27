import Lean

namespace ParityWord

abbrev Word := List Bool

def OccursAt (f x : Word) (i : Nat) : Prop :=
  ∃ p t : Word, p.length = i ∧ x = p ++ f ++ t

def Avoids (f x : Word) : Prop :=
  ∀ i, ¬ OccursAt f x i

def FirstAt (f x : Word) (i : Nat) : Prop :=
  OccursAt f x i ∧ ∀ j, j < i → ¬ OccursAt f x j

def FirstHitEnd (f x : Word) : Prop :=
  ∃ p : Word, x = p ++ f ∧ FirstAt f x p.length

def Overlap (f : Word) (s : Nat) : Prop :=
  s < f.length ∧ f.drop s = f.take (f.length - s)

private theorem alignAppend {a b u v : Word} (h : a ++ u = b ++ v)
    (hlen : a.length ≤ b.length) :
    ∃ t : Word, b = a ++ t ∧ u = t ++ v := by
  induction a generalizing b with
  | nil =>
    exact ⟨b, by simp, by simpa using h⟩
  | cons head a ih =>
    cases b with
    | nil => simp at hlen
    | cons other b =>
      have hh : head = other ∧ a ++ u = b ++ v := by simpa using h
      have hle : a.length ≤ b.length := by simpa using hlen
      obtain ⟨t, hb, hu⟩ := ih hh.2 hle
      exact ⟨t, by simp [hb, hh.1], hu⟩

private theorem samePrefix {a b u v : Word} (h : a ++ u = b ++ v)
    (hlen : a.length = b.length) : a = b ∧ u = v := by
  obtain ⟨t, hb, hu⟩ := alignAppend h (Nat.le_of_eq hlen)
  have ht : t.length = 0 := by
    have he : b.length = a.length + t.length := by simpa using congrArg List.length hb
    omega
  cases t with
  | nil => exact ⟨by simpa using hb.symm, by simpa using hu⟩
  | cons _ _ => simp at ht

private theorem takeDrop (x : Word) (i : Nat) : x.take i ++ x.drop i = x := by
  induction i generalizing x with
  | zero => simp
  | succ i ih =>
    cases x with
    | nil => simp
    | cons b x => simp [List.take, List.drop, ih]

private theorem takeAppendLength (a b : Word) : (a ++ b).take a.length = a := by
  induction a with
  | nil => simp
  | cons head a ih => simp [List.take, ih]

private theorem dropAppendLength (a b : Word) : (a ++ b).drop a.length = b := by
  induction a with
  | nil => simp
  | cons head a ih => simpa [List.drop] using ih

private theorem lengthTake {x : Word} {i : Nat} (hi : i ≤ x.length) :
    (x.take i).length = i := by
  induction i generalizing x with
  | zero => simp
  | succ i ih =>
    cases x with
    | nil => simp at hi
    | cons b x =>
      have h : i ≤ x.length := by simpa using hi
      simp [List.take, ih h]

private theorem leastInBound (P : Nat → Prop) (n : Nat)
    (h : ∃ k, k ≤ n ∧ P k) :
    ∃ j, j ≤ n ∧ P j ∧ ∀ k, k < j → ¬ P k := by
  induction n with
  | zero =>
    obtain ⟨k, hk, hp⟩ := h
    have he : k = 0 := by omega
    subst k
    exact ⟨0, by omega, hp, by omega⟩
  | succ n ih =>
    cases Classical.em (∃ k, k ≤ n ∧ P k) with
    | inl hex =>
      obtain ⟨j, hj, hp, hfirst⟩ := ih hex
      exact ⟨j, by omega, hp, hfirst⟩
    | inr hex =>
      obtain ⟨j, hj, hp⟩ := h
      have he : j = n + 1 := by
        apply Classical.byContradiction
        intro hne
        have hle : j ≤ n := by omega
        exact hex ⟨j, hle, hp⟩
      exact ⟨j, hj, hp, fun k hk hpk => hex ⟨k, by omega, hpk⟩⟩

private theorem occursLen {f x : Word} {i : Nat} (h : OccursAt f x i) :
    i + f.length ≤ x.length := by
  obtain ⟨p, t, hp, hx⟩ := h
  rw [hx]
  simp [List.length_append, hp]
  omega

private theorem occursExtend {f x : Word} {i : Nat} (h : OccursAt f x i)
    (tail : Word) : OccursAt f (x ++ tail) i := by
  obtain ⟨p, t, hp, hx⟩ := h
  exact ⟨p, t ++ tail, hp, by simp [hx, List.append_assoc]⟩

private theorem occursRestrict {f x t : Word} {i : Nat}
    (h : OccursAt f (x ++ t) i) (hfit : i + f.length ≤ x.length) :
    OccursAt f x i := by
  obtain ⟨p, r, hp, hpr⟩ := h
  have hle : (p ++ f).length ≤ x.length := by simpa [List.length_append, hp] using hfit
  obtain ⟨rem, hx, _⟩ := alignAppend hpr.symm hle
  exact ⟨p, rem, hp, hx⟩

private theorem suffixStart (a f : Word) : OccursAt f (a ++ f) a.length :=
  ⟨a, [], rfl, by simp⟩

theorem occursAt_iff_slice (f x : Word) (i : Nat) :
    OccursAt f x i ↔ i + f.length ≤ x.length ∧ (x.drop i).take f.length = f := by
  constructor
  · intro h
    refine ⟨occursLen h, ?_⟩
    obtain ⟨p, t, hp, hx⟩ := h
    rw [← hp, hx, List.append_assoc, dropAppendLength, takeAppendLength]
  · rintro ⟨hfit, he⟩
    refine ⟨x.take i, (x.drop i).drop f.length, lengthTake (by omega), ?_⟩
    calc
      x = x.take i ++ x.drop i := (takeDrop x i).symm
      _ = x.take i ++ ((x.drop i).take f.length ++ (x.drop i).drop f.length) :=
        congrArg (fun t => x.take i ++ t) (takeDrop (x.drop i) f.length).symm
      _ = x.take i ++ f ++ (x.drop i).drop f.length := by simp [he, List.append_assoc]

theorem avoids_empty {f : Word} (hf : 0 < f.length) : Avoids f [] := by
  intro i h
  have hfit := occursLen h
  simp at hfit
  omega

theorem firstHitEnd_length {f x : Word} (h : FirstHitEnd f x) :
    f.length ≤ x.length := by
  obtain ⟨p, hpx, _⟩ := h
  have hlen : x.length = p.length + f.length := by simp [hpx]
  omega

private theorem firstAtUnique {f x : Word} {i j : Nat}
    (hi : FirstAt f x i) (hj : FirstAt f x j) : i = j := by
  have hnotlt : ¬ i < j := fun h => hj.2 i h hi.1
  have hnotgt : ¬ j < i := fun h => hi.2 j h hj.1
  omega

private theorem firstAtAppend {f x : Word} {i : Nat} (h : FirstAt f x i)
    (tail : Word) : FirstAt f (x ++ tail) i := by
  refine ⟨occursExtend h.1 tail, ?_⟩
  intro j hj hocc
  have hi := occursLen h.1
  exact h.2 j hj (occursRestrict hocc (by omega))

theorem overlapSplit {f : Word} {s : Nat} (h : Overlap f s) :
    ∃ a m : Word,
      a.length = s ∧ f = a ++ m ∧ f = m ++ f.drop (f.length - s) := by
  obtain ⟨hlt, heq⟩ := h
  have hLast : f = f.drop s ++ f.drop (f.length - s) := by
    exact (takeDrop f (f.length - s)).symm.trans
      (congrArg (fun m => m ++ f.drop (f.length - s)) heq.symm)
  exact ⟨f.take s, f.drop s, lengthTake (by omega), (takeDrop f s).symm, hLast⟩

private theorem overlapOfSplit {f a m t : Word} (ha : f = a ++ m)
    (hm : f = m ++ t) (hlt : a.length < f.length) :
    Overlap f a.length ∧ t = f.drop (f.length - a.length) := by
  have hlen : f.length = a.length + m.length := by simpa using congrArg List.length ha
  have hsub : f.length - a.length = m.length := by omega
  refine ⟨⟨hlt, ?_⟩, ?_⟩
  · have hd : f.drop a.length = m := by
      rw [ha]
      exact dropAppendLength a m
    have ht : f.take m.length = m := by
      rw [hm]
      exact takeAppendLength m t
    exact hd.trans ((congrArg (fun i => f.take i) hsub).trans ht).symm
  · rw [hsub, hm]
    exact (dropAppendLength m t).symm

theorem overlapTailLength {f : Word} {s : Nat} (h : Overlap f s) :
    (f.drop (f.length - s)).length = s := by
  obtain ⟨a, m, hl, ha, hm⟩ := overlapSplit h
  have hlen₁ : f.length = a.length + m.length := by simpa using congrArg List.length ha
  have hlen₂ : f.length = m.length + (f.drop (f.length - s)).length := by
    simpa using congrArg List.length hm
  omega

/-- The first occurrence in an avoiding word followed by the pattern itself
determines the unique shift between the first occurrence and the last. -/
theorem firstHitOverlap_iff (f x : Word) :
    (∃ a : Word, Avoids f a ∧ x = a ++ f) ↔
    ∃ (hit : Word) (s : Nat),
      FirstHitEnd f hit ∧ Overlap f s ∧ x = hit ++ f.drop (f.length - s) := by
  constructor
  · rintro ⟨a, hav, rfl⟩
    obtain ⟨i, hi, hocc, hfirst⟩ := leastInBound (OccursAt f (a ++ f)) a.length
      ⟨a.length, Nat.le_refl _, suffixStart a f⟩
    obtain ⟨p, t, hp, hx⟩ := hocc
    have hEnds : p ++ (f ++ t) = a ++ f := by simpa [List.append_assoc] using hx.symm
    obtain ⟨b, ha, hb⟩ := alignAppend hEnds
      (show p.length ≤ a.length by omega)
    have hlt : b.length < f.length := by
      apply Classical.byContradiction
      intro hnot
      have hle : f.length ≤ b.length := by omega
      obtain ⟨rem, hbf, _⟩ := alignAppend hb hle
      exact hav i ⟨p, rem, hp, by simp [ha, hbf, List.append_assoc]⟩
    obtain ⟨m, hf₁, hf₂⟩ := alignAppend hb.symm (show b.length ≤ f.length by omega)
    obtain ⟨hOverlap, ht⟩ := overlapOfSplit hf₁ hf₂ hlt
    have hStart : FirstAt f (p ++ f) p.length := by
      refine ⟨suffixStart p f, ?_⟩
      intro j hj hEarly
      apply hfirst j (by omega)
      rw [hx]
      exact occursExtend hEarly t
    exact ⟨p ++ f, b.length, ⟨p, rfl, hStart⟩, hOverlap, hx.trans
      (congrArg (fun tail => p ++ f ++ tail) ht)⟩
  · rintro ⟨hit, s, ⟨p, rfl, hFirst⟩, hOverlap, hx⟩
    obtain ⟨b, m, hb, hfm, hft⟩ := overlapSplit hOverlap
    have hhit : p ++ f = (p ++ b) ++ m := by
      simp [hfm, List.append_assoc]
    refine ⟨p ++ b, ?_, hx.trans ?_⟩
    · intro j hocc
      have hFit := occursLen hocc
      have hLen : (p ++ b).length = p.length + s := by simp [hb]
      have hlt := hOverlap.1
      have hEarly : j < p.length := by omega
      apply hFirst.2 j hEarly
      rw [hhit]
      exact occursExtend hocc m
    · calc
        (p ++ f) ++ f.drop (f.length - s) =
            ((p ++ b) ++ m) ++ f.drop (f.length - s) := by rw [← hhit]
        _ = (p ++ b) ++ (m ++ f.drop (f.length - s)) := List.append_assoc _ _ _
        _ = (p ++ b) ++ f := congrArg _ hft.symm

/-- Both parts of an overlap decomposition are uniquely determined by the
original word. -/
theorem firstHitOverlap_unique {f x hit₁ hit₂ : Word} {s₁ s₂ : Nat}
    (h₁ : FirstHitEnd f hit₁) (h₂ : FirstHitEnd f hit₂)
    (hs₁ : Overlap f s₁) (hs₂ : Overlap f s₂)
    (hx₁ : x = hit₁ ++ f.drop (f.length - s₁))
    (hx₂ : x = hit₂ ++ f.drop (f.length - s₂)) : hit₁ = hit₂ ∧ s₁ = s₂ := by
  obtain ⟨p, hp, hi⟩ := h₁
  obtain ⟨q, hq, hj⟩ := h₂
  have hi' : FirstAt f x p.length := by
    rw [hx₁]
    exact firstAtAppend hi _
  have hj' : FirstAt f x q.length := by
    rw [hx₂]
    exact firstAtAppend hj _
  have he := firstAtUnique hi' hj'
  have hlen : hit₁.length = hit₂.length := by simp [hp, hq, he]
  obtain ⟨hh, ht⟩ := samePrefix (hx₁.symm.trans hx₂) hlen
  have htil : (f.drop (f.length - s₁)).length = (f.drop (f.length - s₂)).length :=
    congrArg List.length ht
  exact ⟨hh, by simpa only [overlapTailLength hs₁, overlapTailLength hs₂] using htil⟩

theorem firstHitOverlap_length {f x hit : Word} {s : Nat} (hs : Overlap f s)
    (hx : x = hit ++ f.drop (f.length - s)) : x.length = hit.length + s := by
  simp [hx, overlapTailLength hs]

private theorem existsAppendBit (x : Word) (hne : x ≠ []) :
    ∃ (a : Word) (b : Bool), x = a ++ [b] := by
  induction x with
  | nil => exact False.elim (hne rfl)
  | cons v x ih =>
    by_cases hx : x = []
    · exact ⟨[], v, by simp [hx]⟩
    · obtain ⟨a, b, hab⟩ := ih hx
      exact ⟨v :: a, b, congrArg (List.cons v) hab⟩

theorem avoids_not_firstHitEnd {f x : Word} (hAvoid : Avoids f x) :
    ¬ FirstHitEnd f x := by
  rintro ⟨p, _, hFirst⟩
  exact hAvoid p.length hFirst.1

/-- Appending one bit to an avoiding word gives either another avoiding word
or a word whose first hit ends at the appended bit. -/
theorem appendBit_iff (f x : Word) :
    (∃ (a : Word) (b : Bool), Avoids f a ∧ x = a ++ [b]) ↔
    x ≠ [] ∧ (Avoids f x ∨ FirstHitEnd f x) := by
  constructor
  · rintro ⟨a, b, hAvoid, rfl⟩
    have hlen : (a ++ [b]).length = a.length + 1 := by simp
    refine ⟨?_, ?_⟩
    · intro hnil
      have hz := congrArg List.length hnil
      simp at hz
    · cases Classical.em (Avoids f (a ++ [b])) with
      | inl hNew => exact Or.inl hNew
      | inr hNew =>
        have hex : ∃ i, OccursAt f (a ++ [b]) i := by
          apply Classical.byContradiction
          intro hn
          exact hNew (fun i hi => hn ⟨i, hi⟩)
        have atEnd : ∀ i, OccursAt f (a ++ [b]) i →
            i + f.length = (a ++ [b]).length := by
          intro i hi
          have hFit := occursLen hi
          apply Classical.byContradiction
          intro hn
          exact hAvoid i (occursRestrict hi (by omega))
        obtain ⟨i, ⟨p, t, hp, hx⟩⟩ := hex
        have ho : OccursAt f (a ++ [b]) i := ⟨p, t, hp, hx⟩
        have hEnd := atEnd i ho
        have hLen : (a ++ [b]).length = p.length + f.length + t.length := by
          simpa [Nat.add_assoc] using congrArg List.length hx
        have hZero : t.length = 0 := by omega
        have hNil : t = [] := by
          cases t with
          | nil => rfl
          | cons _ _ => simp at hZero
        refine Or.inr ⟨p, by simpa [hNil] using hx, ?_, ?_⟩
        · rw [hp]
          exact ho
        · intro j hj hocc
          have hOther := atEnd j hocc
          omega
  · rintro ⟨hn, h⟩
    obtain ⟨a, b, hx⟩ := existsAppendBit x hn
    refine ⟨a, b, ?_, hx⟩
    intro j hocc
    have hExt : OccursAt f x j := by
      rw [hx]
      exact occursExtend hocc [b]
    cases h with
    | inl hAvoid => exact hAvoid j hExt
    | inr hHit =>
      obtain ⟨p, hp, hFirst⟩ := hHit
      have hHitLength : x.length = p.length + f.length := by simp [hp]
      have hLen : x.length = a.length + 1 := by simp [hx]
      have hFit := occursLen hocc
      exact hFirst.2 j (by omega) hExt

theorem appendBit_unique {x a₁ a₂ : Word} {b₁ b₂ : Bool}
    (h₁ : x = a₁ ++ [b₁]) (h₂ : x = a₂ ++ [b₂]) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  have hLen₁ : x.length = a₁.length + 1 := by simp [h₁]
  have hLen₂ : x.length = a₂.length + 1 := by simp [h₂]
  obtain ⟨ha, hb⟩ := samePrefix (h₁.symm.trans h₂) (show a₁.length = a₂.length by omega)
  exact ⟨ha, by simpa using hb⟩

theorem avoids_appendPattern_unique {f x a b : Word}
    (ha : x = a ++ f) (hb : x = b ++ f) : a = b := by
  have hla : x.length = a.length + f.length := by simp [ha]
  have hlb : x.length = b.length + f.length := by simp [hb]
  exact (samePrefix (ha.symm.trans hb) (show a.length = b.length by omega)).1

theorem firstHitOverlap_fiber (f x : Word) (n : Nat) :
    (∃ a : Word, a.length + f.length = n ∧ Avoids f a ∧ x = a ++ f) ↔
    ∃ (hit : Word) (s : Nat),
      hit.length + s = n ∧ FirstHitEnd f hit ∧ Overlap f s ∧
      x = hit ++ f.drop (f.length - s) := by
  constructor
  · rintro ⟨a, hlen, hAvoid, ha⟩
    obtain ⟨hit, s, hHit, hs, hx⟩ := (firstHitOverlap_iff f x).mp ⟨a, hAvoid, ha⟩
    have hnx : x.length = n := by simpa only [ha, List.length_append] using hlen
    exact ⟨hit, s, (firstHitOverlap_length hs hx).symm.trans hnx, hHit, hs, hx⟩
  · rintro ⟨hit, s, hlen, hHit, hs, hx⟩
    obtain ⟨a, hAvoid, ha⟩ := (firstHitOverlap_iff f x).mpr ⟨hit, s, hHit, hs, hx⟩
    have hnx : x.length = n := (firstHitOverlap_length hs hx).trans hlen
    exact ⟨a, by simpa only [ha, List.length_append] using hnx, hAvoid, ha⟩

theorem appendBit_fiber (f x : Word) (n : Nat) :
    (∃ (a : Word) (b : Bool), a.length = n ∧ Avoids f a ∧ x = a ++ [b]) ↔
    x.length = n + 1 ∧ (Avoids f x ∨ FirstHitEnd f x) := by
  constructor
  · rintro ⟨a, b, hlen, hAvoid, hx⟩
    exact ⟨by simp [hx, hlen], ((appendBit_iff f x).mp ⟨a, b, hAvoid, hx⟩).2⟩
  · rintro ⟨hlen, h⟩
    have hne : x ≠ [] := by
      intro hz
      rw [hz] at hlen
      simp at hlen
    obtain ⟨a, b, hAvoid, hx⟩ := (appendBit_iff f x).mpr ⟨hne, h⟩
    have hlen' : x.length = a.length + 1 := by simp [hx]
    exact ⟨a, b, by omega, hAvoid, hx⟩

private theorem atDrop (x : Word) (s i : Nat) :
    (x.drop s).getD i false = x.getD (i + s) false := by
  induction s generalizing x with
  | zero => rfl
  | succ s ih =>
    cases x with
    | nil => simp
    | cons a x =>
      change (x.drop s).getD i false = (a :: x).getD ((i + s) + 1) false
      rw [List.getD_cons_succ]
      exact ih x

private theorem atTake {x : Word} {j i : Nat} (hi : i < j) :
    (x.take j).getD i false = x.getD i false := by
  induction j generalizing x i with
  | zero => omega
  | succ j ih =>
    cases x with
    | nil => simp
    | cons a x =>
      cases i with
      | zero => rfl
      | succ i =>
        have h : i < j := by omega
        simpa only [List.take, List.getD_cons_succ] using ih (x := x) h

/-- List overlaps agree with the pointwise period formulation at every
position where the two copies of the pattern overlap. -/
theorem overlap_iff_positions (f : Word) (s : Nat) (hs : s < f.length) :
    Overlap f s ↔ ∀ i, i + s < f.length → f.getD i false = f.getD (i + s) false := by
  constructor
  · rintro ⟨_, he⟩ i hi
    have hBefore : i < f.length - s := by omega
    rw [← atDrop f s i, he, atTake hBefore]
  · intro h
    refine ⟨hs, ?_⟩
    apply List.ext_get
    · rw [List.length_drop, lengthTake (by omega)]
    · intro i hl hr
      have hBefore : i < f.length - s := by
        simpa only [List.length_drop] using hl
      have he : (f.drop s).getD i false = (f.take (f.length - s)).getD i false := by
        rw [atDrop, atTake hBefore]
        exact (h i (by omega)).symm
      simpa only [List.getD, List.get?_eq_get hl, List.get?_eq_get hr,
        Option.getD_some] using he

end ParityWord
