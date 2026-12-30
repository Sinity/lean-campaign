import Campaign

#print axioms Campaign.integral_period_shift
#print axioms Campaign.UnitCircle.derivative_chain
#print axioms Campaign.UnitCircle.decay
#print axioms Campaign.UnitCircle.decay_all

example (f : Campaign.UnitCircle.Signal) (j : ℤ) :
    (max 1 |(j : ℝ)|) ^ 0 * ‖AddCircle.fourierCoeff f j‖ ≤ ‖f‖ := by
  exact Campaign.UnitCircle.decay_all (fun _ => f) (m := 0)
    (fun i hi => by omega) le_rfl le_rfl j

#print axioms Campaign.RankOne.affine_det
#print axioms Campaign.RankOne.average_update
#print axioms Campaign.RankOne.average_rank_one
