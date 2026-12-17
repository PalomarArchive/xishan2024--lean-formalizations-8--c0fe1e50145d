module
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Matrix.Normed

@[expose] public section
namespace Vienna14
open Matrix Filter Asymptotics
open scoped Topology Matrix Norms.Operator

/-- Second-degree expansion of the matrix exponential along a real line. -/
theorem exp_real_line_remainder {n : ℕ} (K : Matrix (Fin n) (Fin n) ℂ) :
    (fun t : ℝ => NormedSpace.exp ((t : ℂ) • K) -
      (1 + (t : ℂ) • K + (((t : ℂ)^2) / 2) • K^2)) =o[𝓝 0]
        (fun t : ℝ => t^2) := by
  have hh := (NormedSpace.exp_hasFPowerSeriesAt_zero (𝕂 := ℂ)
    (𝔸 := Matrix (Fin n) (Fin n) ℂ)).isBigO_sub_partialSum_pow 3
  have hc : Tendsto (fun t : ℝ => (t : ℂ) • K) (𝓝 0) (𝓝 0) := by
    have h : ContinuousAt (fun t : ℝ => (t : ℂ) • K) 0 :=
      Complex.continuous_ofReal.continuousAt.smul continuousAt_const
    change Tendsto (fun t : ℝ => (t : ℂ) • K) (𝓝 0) (𝓝 (((0 : ℝ) : ℂ) • K)) at h
    rw [Complex.ofReal_zero, zero_smul] at h
    exact h
  have h := hh.comp_tendsto hc
  have hpart (A : Matrix (Fin n) (Fin n) ℂ) :
      (NormedSpace.expSeries ℂ (Matrix (Fin n) (Fin n) ℂ)).partialSum 3 A =
        1 + A + (2 : ℂ)⁻¹ • A^2 := by
    simp [FormalMultilinearSeries.partialSum, NormedSpace.expSeries_apply_eq,
      Finset.sum_range_succ, Nat.factorial]
  change (fun t : ℝ => NormedSpace.exp (0 + (t : ℂ) • K) -
    (NormedSpace.expSeries ℂ (Matrix (Fin n) (Fin n) ℂ)).partialSum 3 ((t : ℂ) • K))
      =O[𝓝 0] (fun t : ℝ => ‖(t : ℂ) • K‖^3) at h
  simp only [zero_add, hpart, norm_smul, Complex.norm_real] at h
  have hpoly (t : ℝ) :
      (2 : ℂ)⁻¹ • (((t : ℂ) • K)^2) = (((t : ℂ)^2) / 2) • K^2 := by
    rw [smul_pow, smul_smul]
    congr 1
    ring
  simp_rw [hpoly] at h
  have he : (fun t : ℝ => (‖t‖ * ‖K‖)^3) =O[𝓝 0] (fun t : ℝ => t^3) := by
    apply Asymptotics.IsBigO.of_norm_right
    conv_lhs => intro t; rw [mul_pow, mul_comm (‖t‖^3), ← norm_pow t 3]
    exact (Asymptotics.isBigO_refl (fun t : ℝ => ‖t^3‖) _).const_mul_left (‖K‖^3)
  exact (h.trans he).trans_isLittleO (Asymptotics.isLittleO_pow_pow (by decide : 2 < 3))

end Vienna14
#print axioms Vienna14.exp_real_line_remainder

