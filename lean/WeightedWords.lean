import Lean

namespace ParityWord

def intSum (value : α → Int) : List α → Int
  | [] => 0
  | x :: xs => value x + intSum value xs

theorem intSum_append (value : α → Int) (xs ys : List α) :
    intSum value (xs ++ ys) = intSum value xs + intSum value ys := by
  induction xs with
  | nil => simp [intSum]
  | cons x xs ih => simp [intSum, ih, Int.add_assoc]

theorem intSum_map (f : α → β) (value : β → Int) (xs : List α) :
    intSum value (xs.map f) = intSum (fun x => value (f x)) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [intSum, ih]

theorem intSum_mul (value : α → Int) (xs : List α) (c : Int) :
    intSum (fun x => value x * c) xs = intSum value xs * c := by
  induction xs with
  | nil => simp [intSum]
  | cons x xs ih => simp [intSum, ih, Int.add_mul]

theorem intSum_congr (xs : List α) (f g : α → Int)
    (same : ∀ x, x ∈ xs → f x = g x) : intSum f xs = intSum g xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [intSum]
    rw [same x (by simp), ih (fun y hy => same y (by simp [hy]))]

def distinct : List α → Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ distinct xs

theorem mem_append_iff (x : α) (xs ys : List α) :
    x ∈ xs ++ ys ↔ x ∈ xs ∨ x ∈ ys := by
  induction xs with
  | nil => simp
  | cons y xs ih => simp [ih, or_assoc]

theorem mem_map_iff {f : α → β} {y : β} {xs : List α} :
    y ∈ xs.map f ↔ ∃ x, x ∈ xs ∧ f x = y := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    constructor
    · intro h
      rcases List.mem_cons.mp h with h | h
      · exact ⟨a, by simp, h.symm⟩
      · obtain ⟨x, hx, he⟩ := ih.mp h
        exact ⟨x, by simp [hx], he⟩
    · rintro ⟨x, hx, he⟩
      rcases List.mem_cons.mp hx with hx | hx
      · subst x
        exact List.mem_cons.mpr (Or.inl he.symm)
      · exact List.mem_cons.mpr (Or.inr (ih.mpr ⟨x, hx, he⟩))

theorem distinct_map {f : α → β} (xs : List α) (hd : distinct xs)
    (inj : ∀ x y, x ∈ xs → y ∈ xs → f x = f y → x = y) :
    distinct (xs.map f) := by
  induction xs with
  | nil => trivial
  | cons a xs ih =>
    change f a ∉ xs.map f ∧ distinct (xs.map f)
    refine ⟨?_, ih hd.2 (fun x y hx hy => inj x y (by simp [hx]) (by simp [hy]))⟩
    intro ha
    obtain ⟨x, hx, he⟩ := mem_map_iff.mp ha
    have eq := inj x a (by simp [hx]) (by simp) he
    exact hd.1 (eq ▸ hx)

theorem distinct_append (xs ys : List α) (hx : distinct xs) (hy : distinct ys)
    (disjoint : ∀ x, x ∈ xs → x ∉ ys) : distinct (xs ++ ys) := by
  induction xs with
  | nil => exact hy
  | cons a xs ih =>
    refine ⟨?_, ih hx.2 (fun x h => disjoint x (by simp [h]))⟩
    intro h
    rcases (mem_append_iff a xs ys).mp h with h | h
    · exact hx.1 h
    · exact disjoint a (by simp) h

theorem remove_marked {value : α → Int} {x : α} {xs : List α}
    (hx : x ∈ xs) (hd : distinct xs) :
    ∃ ys : List α, distinct ys ∧
      (∀ y, y ∈ ys ↔ y ∈ xs ∧ y ≠ x) ∧
      intSum value xs = value x + intSum value ys := by
  induction xs with
  | nil => simp at hx
  | cons a as ih =>
    rcases List.mem_cons.mp hx with eq | hx
    · subst a
      refine ⟨as, hd.2, ?_, rfl⟩
      intro y
      constructor
      · intro h
        refine ⟨by simp [h], ?_⟩
        rintro rfl
        exact hd.1 h
      · rintro ⟨h, ne⟩
        exact (List.mem_cons.mp h).resolve_left ne
    · obtain ⟨ys, hys, hm, hs⟩ := ih hx hd.2
      have ne : a ≠ x := fun h => hd.1 (h.symm ▸ hx)
      refine ⟨a :: ys, ⟨fun h => hd.1 ((hm a).mp h).1, hys⟩, ?_, ?_⟩
      · intro y
        simp only [List.mem_cons, hm]
        constructor
        · rintro (rfl | ⟨h, hne⟩)
          · exact ⟨Or.inl rfl, ne⟩
          · exact ⟨Or.inr h, hne⟩
        · rintro ⟨rfl | h, hne⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨h, hne⟩
      · simp only [intSum]
        rw [hs]
        omega

theorem intSum_ext (value : α → Int) (xs ys : List α) (hx : distinct xs)
    (hy : distinct ys) (hm : ∀ x, x ∈ xs ↔ x ∈ ys) :
    intSum value xs = intSum value ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons a ys => have := (hm a).mpr (by simp); simp at this
  | cons a xs ih =>
    obtain ⟨zs, hzs, hmem, hs⟩ := remove_marked (value := value)
      ((hm a).mp (by simp)) hy
    rw [hs]
    simp only [intSum]
    rw [ih zs hx.2 hzs]
    intro x
    rw [hmem, ← hm x]
    constructor
    · intro h
      refine ⟨by simp [h], ?_⟩
      rintro rfl
      exact hx.1 h
    · rintro ⟨h, ne⟩
      exact (List.mem_cons.mp h).resolve_left ne

noncomputable local instance allDecidable (p : Prop) : Decidable p := Classical.propDecidable p

noncomputable def keep (predicate : α → Prop) (xs : List α) : List α :=
  xs.filter (fun x => decide (predicate x))

theorem mem_keep_iff (predicate : α → Prop) (xs : List α) (x : α) :
    x ∈ keep predicate xs ↔ x ∈ xs ∧ predicate x := by
  unfold keep
  rw [List.mem_filter]
  exact ⟨fun h => ⟨h.1, of_decide_eq_true h.2⟩,
    fun h => ⟨h.1, decide_eq_true h.2⟩⟩

theorem distinct_keep (predicate : α → Prop) (xs : List α) (hd : distinct xs) :
    distinct (keep predicate xs) := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
    by_cases hx : predicate x
    · have he : keep predicate (x :: xs) = x :: keep predicate xs := by simp [keep, hx]
      rw [he]
      exact ⟨fun h => hd.1 ((mem_keep_iff predicate xs x).mp h).1, ih hd.2⟩
    · have he : keep predicate (x :: xs) = keep predicate xs := by simp [keep, hx]
      rw [he]
      exact ih hd.2

def signWord : List Bool → Int
  | [] => 1
  | false :: xs => signWord xs
  | true :: xs => -(signWord xs)

theorem signWord_append (xs ys : List Bool) :
    signWord (xs ++ ys) = signWord xs * signWord ys := by
  induction xs with
  | nil => simp [signWord]
  | cons x xs ih => cases x <;> simp [signWord, ih, Int.neg_mul]

theorem signWord_unit (xs : List Bool) : signWord xs = 1 ∨ signWord xs = -1 := by
  induction xs with
  | nil => exact Or.inl rfl
  | cons x xs ih => cases x <;> rcases ih with ih | ih <;> simp [signWord, ih]

def binaryWords : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 =>
    let xs := binaryWords n
    (xs.map (fun x => x ++ [false])) ++ (xs.map (fun x => x ++ [true]))

theorem snoc_unique {x y : List α} {a b : α} (he : x ++ [a] = y ++ [b]) :
    x = y ∧ a = b := by
  induction x generalizing y with
  | nil =>
    cases y with
    | nil => simpa using he
    | cons y ys =>
      have hl := congrArg List.length he
      simp at hl
  | cons x xs ih =>
    cases y with
    | nil =>
      have hl := congrArg List.length he
      simp at hl
    | cons y ys =>
      have he' : x = y ∧ xs ++ [a] = ys ++ [b] := by simpa using he
      obtain ⟨h₁, h₂⟩ := ih he'.2
      exact ⟨by rw [he'.1, h₁], h₂⟩

theorem exists_snoc {x : List α} (hne : x ≠ []) :
    ∃ y a, x = y ++ [a] := by
  induction x with
  | nil => exact (hne rfl).elim
  | cons x xs ih =>
    cases xs with
    | nil => exact ⟨[], x, rfl⟩
    | cons y ys =>
      obtain ⟨z, a, hz⟩ := ih (by simp)
      exact ⟨x :: z, a, by simpa using congrArg (List.cons x) hz⟩

theorem mem_binaryWords (n : Nat) (x : List Bool) :
    x ∈ binaryWords n ↔ x.length = n := by
  induction n generalizing x with
  | zero => cases x <;> simp [binaryWords]
  | succ n ih =>
    change x ∈ (binaryWords n).map (fun y => y ++ [false]) ++
      (binaryWords n).map (fun y => y ++ [true]) ↔ x.length = n + 1
    rw [mem_append_iff, mem_map_iff, mem_map_iff]
    constructor
    · rintro (⟨y, hm, rfl⟩ | ⟨y, hm, rfl⟩) <;> simp [(ih y).mp hm]
    · intro h
      obtain ⟨y, b, rfl⟩ := exists_snoc (x := x) (by rintro rfl; simp at h)
      have hy : y ∈ binaryWords n := (ih y).mpr (by simpa using h)
      cases b with
      | false => exact Or.inl ⟨y, hy, rfl⟩
      | true => exact Or.inr ⟨y, hy, rfl⟩

theorem distinct_binaryWords (n : Nat) : distinct (binaryWords n) := by
  induction n with
  | zero => simp [binaryWords, distinct]
  | succ n ih =>
    apply distinct_append
    · exact distinct_map _ ih (fun _ _ _ _ h => (snoc_unique h).1)
    · exact distinct_map _ ih (fun _ _ _ _ h => (snoc_unique h).1)
    · intro x h₀ h₁
      obtain ⟨a, _, ha⟩ := mem_map_iff.mp h₀
      obtain ⟨b, _, hb⟩ := mem_map_iff.mp h₁
      have := (snoc_unique (ha.trans hb.symm)).2
      contradiction

end ParityWord
