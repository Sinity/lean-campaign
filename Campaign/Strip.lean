import Mathlib.Analysis.Complex.CauchyIntegral

/-! # Vertical translation of the integral over one period -/

open Complex Set

namespace Campaign

/-- Integrating a periodic holomorphic function along one full period is
independent of the height in a closed strip. No decay at infinity is needed.
The period and the displacement may have either sign. -/
theorem integral_period_shift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {f : ℂ → E} {T : ℝ} (p : Function.Periodic f (T : ℂ)) (a s t : ℝ)
    (d : ∀ z : ℂ, z.im ∈ uIcc s t → DifferentiableAt ℂ f z) :
    (∫ x : ℝ in a..a + T, f (x + s * I)) = ∫ x : ℝ in a..a + T, f (x + t * I) := by
  let z : ℂ := a + s * I
  let w : ℂ := ((a + T : ℝ) : ℂ) + t * I
  have zr : z.re = a := by simp [z]
  have zi : z.im = s := by simp [z]
  have wr : w.re = a + T := by simp [w]
  have wi : w.im = t := by simp [w]
  have h := integral_boundary_rect_eq_zero_of_differentiableOn f z w (by
    intro x hx
    apply DifferentiableAt.differentiableWithinAt
    apply d
    rw [← zi, ← wi]
    exact hx.2)
  have e (y : ℝ) : f (((a + T : ℝ) : ℂ) + y * I) = f (a + y * I) := by
    rw [ofReal_add, add_right_comm, p]
  simp only [zr, zi, wr, wi, e, add_sub_cancel_right] at h
  exact sub_eq_zero.mp h

end Campaign
