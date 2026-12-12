import Target
import Checked

open SunDiscriminant24 Finset

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have hv := h (8797853 : ℝ) (by norm_num)
  rw [show ⌊(8797853 : ℝ)⌋₊ = 8797853 by exact Nat.floor_natCast 8797853] at hv
  change (∑ n ∈ Icc 1 8797853,
    (-1 : ℤ) ^ (n + ArithmeticFunction.cardFactors n) * character n) < 0 at hv
  rw [witness checked] at hv
  exact lt_irrefl _ hv
