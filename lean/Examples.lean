import ParityTheorem

namespace ParityWord

open BinaryAvoidance

def example01001 : Word := [false, true, false, false, true]

private theorem notPeriod1 : ¬ Period (letter example01001) 5 1 := by
  intro h
  have clash := h 0 (by decide)
  have impossible : false ≠ true := by decide
  exact impossible clash

private theorem notPeriod2 : ¬ Period (letter example01001) 5 2 := by
  intro h
  have clash := h 1 (by decide)
  have impossible : true ≠ false := by decide
  exact impossible clash

private theorem notPeriod4 : ¬ Period (letter example01001) 5 4 := by
  intro h
  have clash := h 0 (by decide)
  have impossible : false ≠ true := by decide
  exact impossible clash

theorem example01001_least : LeastPeriod example01001 3 := by
  refine ⟨⟨by decide, by decide, ?_⟩, ?_⟩
  · intro i hi
    change i + 3 < 5 at hi
    have e : i = 0 ∨ i = 1 := by omega
    rcases e with rfl | rfl <;> decide
  · intro q hq
    by_cases h : 3 ≤ q
    · exact h
    · have qPos := hq.1
      have e : q = 1 ∨ q = 2 := by omega
      rcases e with rfl | rfl
      · exact (notPeriod1 hq.2.2).elim
      · exact (notPeriod2 hq.2.2).elim

theorem example01001_nonmultiple : FirstNonmultiplePeriod example01001 3 5 := by
  refine ⟨⟨by decide, by decide, periodAtLength _ _⟩, by decide, ?_⟩
  intro q hq nd
  by_cases h : 5 ≤ q
  · exact h
  · have qBound := example01001_least.2 q hq
    have e : q = 3 ∨ q = 4 := by omega
    rcases e with rfl | rfl
    · exact (nd (by decide)).elim
    · exact (notPeriod4 hq.2.2).elim

theorem example01001_first_at_13 :
    (∀ n, n < 13 → Balances example01001 n) ∧
    (avoidanceIndex example01001 13 = 2 ∨ avoidanceIndex example01001 13 = -2) :=
  first_imbalance_formula example01001_least example01001_nonmultiple

end ParityWord

#print axioms ParityWord.avoidanceIndex_eq_difference
#print axioms ParityWord.first_imbalance_formula
#print axioms ParityWord.no_imbalance_of_all_periods_multiple
#print axioms ParityWord.parity_imbalance_dichotomy
#print axioms ParityWord.unbordered_power_of_balanced
#print axioms ParityWord.example01001_first_at_13
