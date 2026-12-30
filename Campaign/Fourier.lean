import Mathlib.Analysis.Fourier.AddCircle

/-! # Polynomial decay for Fourier coefficients of a smooth periodic function

A derivative chain avoids differentiating on the quotient. Only the first and
last functions need uniform bounds. The index zero and order zero are allowed.
-/

namespace Campaign.UnitCircle
open Real MeasureTheory

noncomputable section

abbrev Signal := C(AddCircle (1 : ℝ), ℂ)

def lift (f : Signal) (x : ℝ) := f (x : AddCircle (1 : ℝ))

def HasDerivative (f g : Signal) := ∀ x, HasDerivAt (lift f) (lift g x) x

lemma coeff_norm (f : Signal) (j : ℤ) : ‖AddCircle.fourierCoeff f j‖ ≤ ‖f‖ := by
  rw [AddCircle.fourierCoeff]
  have h : ∀ᵐ x ∂AddCircle.haarAddCircle, ‖AddCircle.fourier (-j) x • f x‖ ≤ ‖f‖ := by
    apply ae_of_all
    intro x
    rw [norm_smul, AddCircle.fourier_apply, Circle.norm_coe, one_mul]
    exact f.norm_coe_le_norm x
  simpa using norm_integral_le_of_norm_le_const h

lemma interval_coeff (f : Signal) (j : ℤ) :
    AddCircle.fourierCoeff f j = AddCircle.fourierCoeffOn (show (0 : ℝ) < 1 by norm_num) (lift f) j := by
  rw [AddCircle.fourierCoeff_eq_intervalIntegral _ _ 0, AddCircle.fourierCoeffOn_eq_integral]
  simp [lift]

lemma deriv_coeff {f g : Signal} (h : HasDerivative f g) {j : ℤ} (hj : j ≠ 0) :
    AddCircle.fourierCoeff g j = (2 * π * Complex.I * (j : ℂ)) * AddCircle.fourierCoeff f j := by
  have a : Continuous (lift g) := g.continuous.comp (by fun_prop : Continuous
    (fun x : ℝ => (x : AddCircle (1 : ℝ))))
  have e : lift f 1 = lift f 0 := by
    unfold lift
    rw [AddCircle.coe_period, AddCircle.coe_zero]
  rw [interval_coeff f, interval_coeff g, AddCircle.fourierCoeffOn_of_hasDerivAt
    _ hj (fun x _ => h x) (a.intervalIntegrable _ _), e, sub_self, mul_zero]
  have p : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have q : (j : ℂ) ≠ 0 := by exact_mod_cast hj
  push_cast
  field_simp
  ring

/-- Iterate the Fourier differentiation identity, retaining the exact multiplier. -/
theorem derivative_chain (g : ℕ → Signal) {m : ℕ} (d : ∀ i < m, HasDerivative (g i) (g (i+1)))
    {j : ℤ} (hj : j ≠ 0) :
    AddCircle.fourierCoeff (g m) j =
      (2 * π * Complex.I * (j : ℂ)) ^ m * AddCircle.fourierCoeff (g 0) j := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [deriv_coeff (d m (by omega)) hj, ih (fun i hi => d i (by omega)), pow_succ', ← mul_assoc]

/-- A sharp bound away from frequency zero. -/
theorem decay (g : ℕ → Signal) {m : ℕ} (d : ∀ i < m, HasDerivative (g i) (g (i+1)))
    {j : ℤ} (hj : j ≠ 0) :
    (2 * π * |(j : ℝ)|) ^ m * ‖AddCircle.fourierCoeff (g 0) j‖ ≤ ‖g m‖ := by
  have q := coeff_norm (g m) j
  rw [derivative_chain g d hj, norm_mul, norm_pow, norm_mul, norm_mul, norm_mul, Complex.norm_I,
    Complex.norm_real, Real.norm_eq_abs, abs_of_pos pi_pos, Complex.norm_intCast] at q
  simpa using q

/-- Uniform bound, including the mean, for applications with a single weight. -/
theorem decay_all (g : ℕ → Signal) {m : ℕ} (d : ∀ i < m, HasDerivative (g i) (g (i+1)))
    {B : ℝ} (b : ‖g 0‖ ≤ B) (c : ‖g m‖ ≤ B) (j : ℤ) :
    (max 1 |(j : ℝ)|) ^ m * ‖AddCircle.fourierCoeff (g 0) j‖ ≤ B := by
  by_cases a : |(j : ℝ)| ≤ 1
  · rw [max_eq_left a, one_pow, one_mul]
    exact (coeff_norm _ j).trans b
  rw [max_eq_right (not_le.mp a).le]
  have hj : j ≠ 0 := by rintro rfl; simp at a
  have h₁ := le_mul_of_one_le_left (abs_nonneg (j : ℝ))
    (show 1 ≤ 2 * π by linarith [Real.two_le_pi])
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) h₁ m)
    (norm_nonneg _)).trans ((decay g d hj).trans c)

end
end Campaign.UnitCircle
