import UniformSums

open MeasureTheory Set
open scoped ENNReal

/-- Chaudhary and Khandelwal, arXiv:2610.24197v2, Problem 5.1.
This restatement uses the expectation of f(2U) on the right. -/
theorem problem_5_1 (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (g : ℝ → ℝ≥0∞) (density : μ = volume.withDensity g)
    (bound : ∀ᵐ s ∂volume, g s ≤ 2)
    (moment : Integrable (fun s => s) μ)
    (order : ∀ f : ℝ → ℝ, Continuous f → ConvexOn ℝ univ f → Integrable f μ →
      (∫ s, f s ∂μ) ≤ ∫ u in (0:ℝ)..1, f (2*u)) :
    ∃ π : Measure (ℝ × ℝ), IsProbabilityMeasure π ∧
      π.map Prod.fst = volume.restrict (Icc 0 1) ∧
      π.map Prod.snd = volume.restrict (Icc 0 1) ∧
      π.map (fun p => p.1 + p.2) = μ := by
  apply (Packing.density_two_iff density bound).mpr
  refine ⟨moment, fun f c v i => ?_⟩
  have h := order f c v i
  rw [intervalIntegral.integral_comp_mul_left f (by norm_num : (2:ℝ) ≠ 0),
    mul_zero,mul_one,smul_eq_mul] at h
  linarith only [h]

#print axioms problem_5_1
