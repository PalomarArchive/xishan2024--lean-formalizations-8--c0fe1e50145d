module
public import Vienna14.CompressionTheorem
public import Vienna14.RankTwoQuadraticDescent
@[expose] public section
namespace Vienna14
open Matrix
open scoped Matrix Topology

/-- Liu's sharp rank-two scalar-compression guarantee, using the
quaternionic normal directions and the existing verified variational path. -/
theorem common_rank_two_compression {n m : ℕ} (hbound : m+2 ≤ n)
    (H : Fin m → Square n) (hH : ∀ j, (H j)ᴴ = H j) :
    ∃ X : Frame n 2, Isometry X ∧ ∀ j, IsScalar (compress X (H j)) := by
  have hkn : 2 ≤ n := by omega
  have hk : 0 < (2:ℕ) := by decide
  obtain ⟨X,hX,hmin⟩ := exists_compression_minimizer hkn H
  obtain ⟨U,hU,hUX⟩ := exists_isometry_complement X hX
  let R := fun j => offDiagonalCompression (H j) X U
  let T := fun j => tracelessPart (compress X (H j))
  let D := fun j => shiftedComplement (H j) X U
  have hHerm (j : Fin m) : (T j)ᴴ = T j :=
    tracelessPart_hermitian _ (compressed_hermitian X _ (hH j))
  have hTr (j : Fin m) : (T j).trace = 0 := tracelessPart_trace hk _
  have hpaths (Y : Frame (n-2) 2) :
      ∃ f : ℝ → ℝ,
        (∃ δ > 0, ∀ t, |t| < δ → f 0 ≤ f t) ∧
        ∀ e > 0, ∃ δ > 0, ∀ t, |t| < δ →
          |f t - f 0 - compressionLinear R T Y * t -
            compressionQuadratic R T D (∑ j, T j * T j) Y * t^2| ≤ e*t^2 := by
    let f := fun t => compressionObjective H (exponentialNormalPath X U Y t)
    have h0 : f 0 = compressionObjective H X := by simp [f, exponentialNormalPath_zero]
    have h := normalPath_objective_quadratic H X U Y hk hH hX hU hUX
    have hq : HasQuadraticApprox f (f 0) (compressionLinear R T Y)
        (compressionQuadratic R T D (∑ j, T j*T j) Y) := by rw [h0]; exact h
    refine ⟨f, ⟨1, one_pos, fun t _ => ?_⟩, ?_⟩
    · rw [h0]
      exact hmin _ (exponentialNormalPath_isometry X U Y t hX)
    · intro e he
      obtain ⟨δ,hδ,hδ'⟩ := Metric.eventually_nhds_iff.mp
        ((show (fun t => f t - quadraticApprox (f 0) (compressionLinear R T Y)
            (compressionQuadratic R T D (∑ j, T j*T j) Y) t) =o[𝓝 0]
              (fun t : ℝ => t^2) from hq).def he)
      refine ⟨δ,hδ, fun t ht => ?_⟩
      have hs := hδ' (by simpa [Real.dist_eq] using ht)
      simp only [quadraticApprox, Real.norm_eq_abs, abs_pow, sq_abs, smul_eq_mul] at hs
      convert hs using 2
      ring
  have hs (Y : Frame (n-2) 2) : compressionLinear R T Y = 0 ∧
      0 ≤ compressionQuadratic R T D (∑ j, T j*T j) Y := by
    obtain ⟨f,hmin,hrem⟩ := hpaths Y
    exact variation_signs_of_quadratic_remainder f _ _ hmin hrem
  have hz := rank_two_residual_zero_of_variation R T D (by omega) hHerm hTr
    (first_variation_stationary R T (fun Y => (hs Y).1)) (fun Y => (hs Y).2)
  refine ⟨X,hX,fun j => ⟨(compress X (H j)).trace / (2 : ℂ), ?_⟩⟩
  exact sub_eq_zero.mp (hz j)

#print axioms common_rank_two_compression
end Vienna14
