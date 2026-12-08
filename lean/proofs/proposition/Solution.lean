-- trureturing-ref: e06a13acafb2078b0f9de23b9d7aeb845b287ea0
import Target
import D5.S3.Combinatorics.CrosswordRookCounts

private theorem crosswordRookCount_empty (n : ℕ) :
    crosswordRookCount (∅ : Finset (CrosswordCell n)) = 1 := by
  have valid : crosswordCompletePlacement (∅ : Finset (CrosswordCell n)) ∅ := by
    simp [crosswordCompletePlacement]
  classical
  have filtered : ({∅} : Finset (Finset (CrosswordCell n))).filter
      (crosswordCompletePlacement ∅) = {∅} := by
    ext rooks
    simp only [Finset.mem_filter, Finset.mem_singleton]
    constructor
    · exact And.left
    · rintro rfl
      exact ⟨rfl, valid⟩
  simp only [crosswordRookCount, Finset.powerset_empty, filtered, Finset.card_singleton]

theorem wishpool_solution : wishpool_target_prop := by
  intro r _
  obtain ⟨n, white, count⟩ := D5.S3.Combinatorics.CrosswordRookCounts.result r
  change crosswordRookCount white = r at count
  cases n with
  | zero =>
      have empty : white = ∅ := by
        ext c
        exact Fin.elim0 c.1
      have hr : 1 = r := (crosswordRookCount_empty 0).symm.trans (empty ▸ count)
      exact ⟨1, Nat.zero_lt_succ 0, ∅, (crosswordRookCount_empty 1).trans hr⟩
  | succ n =>
      exact ⟨n + 1, Nat.zero_lt_succ n, white, count⟩
