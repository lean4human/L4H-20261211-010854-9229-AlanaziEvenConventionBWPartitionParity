import Target
import ParityBridge
import Conjecture10_1

/-- Apply Kaan Basmacı's injection result to the exact partition subtypes
    in the even case of Alanazi et al., Conjecture 10.1. -/
theorem wishpool_solution : wishpool_target_prop := by
  rintro n ⟨m, rfl⟩ hn
  dsimp only
  rw [ParityBridge.count_even, ParityBridge.count_odd, ← two_mul]
  exact conjecture_10_1 m (by omega)
