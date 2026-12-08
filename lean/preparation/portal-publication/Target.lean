import Mathlib.Data.Finset.Powerset
import Mathlib.Order.Fin.Basic
import Mathlib.Data.Fintype.Prod

/-- A cell of a square crossword grid, indexed by row and column. -/
abbrev CrosswordCell (n : ℕ) := Fin n × Fin n

/-- Two cells lie in the same across word when their horizontal interval is white. -/
def crosswordSameAcross {n : ℕ} (white : Finset (CrosswordCell n))
    (c d : CrosswordCell n) : Prop :=
  c.1 = d.1 ∧
    ∀ j : Fin n, min c.2 d.2 ≤ j → j ≤ max c.2 d.2 → (c.1, j) ∈ white

/-- Two cells lie in the same down word when their vertical interval is white. -/
def crosswordSameDown {n : ℕ} (white : Finset (CrosswordCell n))
    (c d : CrosswordCell n) : Prop :=
  c.2 = d.2 ∧
    ∀ i : Fin n, min c.1 d.1 ≤ i → i ≤ max c.1 d.1 → (i, c.2) ∈ white

/-- A complete placement occupies exactly one white cell of every across and down word. -/
def crosswordCompletePlacement {n : ℕ} (white rooks : Finset (CrosswordCell n)) : Prop :=
  rooks ⊆ white ∧
    (∀ c ∈ rooks, ∀ d ∈ rooks, c ≠ d →
      ¬ crosswordSameAcross white c d ∧ ¬ crosswordSameDown white c d) ∧
    ∀ c ∈ white,
      (∃ d ∈ rooks, crosswordSameAcross white c d) ∧
      (∃ d ∈ rooks, crosswordSameDown white c d)

open Classical in
/-- The number of complete non-attacking rook placements on the given crossword grid. -/
noncomputable def crosswordRookCount {n : ℕ} (white : Finset (CrosswordCell n)) : ℕ :=
  (white.powerset.filter (fun rooks => crosswordCompletePlacement white rooks)).card

/-- Lewis and Won, Question 4.2, first part: every positive count is attained. -/
def wishpool_target_prop : Prop :=
  ∀ r : ℕ, 0 < r → ∃ n : ℕ, 0 < n ∧ ∃ white : Finset (CrosswordCell n),
    crosswordRookCount white = r
