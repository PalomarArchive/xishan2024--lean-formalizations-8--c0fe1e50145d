module
public import Vienna35.ReplicaProjector

@[expose] public section
namespace Vienna35
noncomputable section
open Set Metric MeasureTheory
open scoped BigOperators Classical InnerProductSpace

variable {X I : Type*} [Fintype X] [Fintype I] [DecidableEq I]
local instance : InnerProductSpace ℝ (EuclideanSpace ℂ X) := InnerProductSpace.complexToReal

def haarMoment : Matrix (I → X) (I → X) ℂ :=
  sphereMoment (uniformSphere : Measure (UnitVectors X))

def overlapScalar (k : ℕ) (v₀ : UnitVectors X) : ℂ :=
  ∫ v : UnitVectors X, ((‖⟪v₀.val, v.val⟫_ℂ‖ ^ (2*k) : ℝ) : ℂ) ∂uniformSphere

private theorem overlapScalar_constant (k : ℕ) (v₀ w : UnitVectors X) :
    overlapScalar k v₀ = overlapScalar k w := by
  have hh (t : UnitVectors X) : overlapScalar k t =
      ((∫ v : UnitVectors X, ‖⟪t.val, v.val⟫_ℂ‖ ^ (2*k) ∂uniformSphere : ℝ) : ℂ) :=
    integral_complex_ofReal
  rw [hh, hh]
  exact congrArg Complex.ofReal (sphere_overlap_moment_constant k v₀ w)

theorem haarMoment_diagonal (v₀ : UnitVectors X) (u : EuclideanSpace ℂ X) :
    matrixExpectation (haarMoment (X := X) (I := I)) (fun x => ∏ i, u (x i)) =
      overlapScalar (Fintype.card I) v₀ * ((‖u‖ ^ (2 * Fintype.card I) : ℝ) : ℂ) := by
  have ht : Nontrivial (EuclideanSpace ℂ X) :=
    nontrivial_of_ne v₀.val 0 (by
      intro hh
      have hv := mem_sphere_zero_iff_norm.mp v₀.property
      simp [hh] at hv)
  letI : IsProbabilityMeasure (uniformSphere : Measure (UnitVectors X)) := ⟨uniformSphere_univ⟩
  rw [haarMoment, diagonal_sphereMoment]
  by_cases hu : u = 0
  · by_cases hk : Fintype.card I = 0
    · simp [overlapScalar, hk]
    · have hp : 2 * Fintype.card I ≠ 0 := mul_ne_zero (by decide) hk
      simp [hu, hp]
  · let w : UnitVectors X :=
      ⟨((‖u‖⁻¹ : ℝ) : ℂ) • u, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real,
          Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg u)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr hu)]⟩
    have hw : (‖u‖ : ℂ) • w.val = u := by
      dsimp [w]
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hu), one_smul]
    have hg (v : UnitVectors X) :
        ((‖⟪u, v.val⟫_ℂ‖ ^ (2 * Fintype.card I) : ℝ) : ℂ) =
        ((‖⟪w.val, v.val⟫_ℂ‖ ^ (2 * Fintype.card I) : ℝ) : ℂ) *
          ((‖u‖ ^ (2 * Fintype.card I) : ℝ) : ℂ) := by
      have hi : ⟪u, v.val⟫_ℂ = (‖u‖ : ℂ) * ⟪w.val, v.val⟫_ℂ := by
        calc
          _ = ⟪(‖u‖ : ℂ) • w.val, v.val⟫_ℂ := congrArg (fun x => ⟪x, v.val⟫_ℂ) hw.symm
          _ = _ := by rw [inner_smul_left, Complex.conj_ofReal]
      rw [hi, norm_mul, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg u),
        mul_pow, Complex.ofReal_mul, mul_comm]
    simp_rw [hg, integral_mul_const]
    change overlapScalar (Fintype.card I) w * _ = _
    rw [overlapScalar_constant _ w v₀]

theorem expectation_sub_smul {Y : Type*} [Fintype Y] (M N : Matrix Y Y ℂ)
    (c : ℂ) (u : Y → ℂ) :
    matrixExpectation (M - c • N) u =
      matrixExpectation M u - c * matrixExpectation N u := by
  simp only [matrixExpectation, Matrix.sub_mulVec, Matrix.smul_mulVec,
    Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_sub, Finset.sum_sub_distrib,
    Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- The actual Haar moment is a scalar times the permutation projector.
Scalarity uses polynomial diagonal uniqueness, not an assumed irreducibility claim. -/
theorem haarMoment_eq_scalar_projector (v₀ : UnitVectors X) :
    haarMoment (X := X) (I := I) =
      overlapScalar (Fintype.card I) v₀ • replicaProjector := by
  apply sub_eq_zero.mp
  apply replicaSymmetric_zero_of_all_diagonals
  · intro p q x y
    have hA : ReplicaSymmetric (haarMoment (X := X) (I := I)) := by
      intro p q x y
      unfold haarMoment
      rw [sphereMoment_reindex_left, sphereMoment_reindex_right]
    have hB := replicaProjector_symmetric (X := X) (I := I) p q x y
    simp only [Matrix.sub_apply, Matrix.smul_apply, hA p q x y, hB]
  · intro v
    let u : EuclideanSpace ℂ X := WithLp.toLp 2 v
    change matrixExpectation (haarMoment (X := X) (I := I) -
      overlapScalar (Fintype.card I) v₀ • replicaProjector) (fun x => ∏ i, u (x i)) = 0
    rw [expectation_sub_smul, haarMoment_diagonal v₀, diagonal_replicaProjector, sub_self]

/-- Trace-one normalization determines the scalar, with no assumption on the dimension. -/
theorem haarMoment_eq_normalized_projector (v₀ : UnitVectors X) :
    haarMoment (X := X) (I := I) =
      ((replicaProjector (X := X) (I := I)).trace)⁻¹ • replicaProjector := by
  have ht : Nontrivial (EuclideanSpace ℂ X) :=
    nontrivial_of_ne v₀.val 0 (by
      intro hh
      have hv := mem_sphere_zero_iff_norm.mp v₀.property
      simp [hh] at hv)
  letI : IsProbabilityMeasure (uniformSphere : Measure (UnitVectors X)) := ⟨uniformSphere_univ⟩
  have htrace : (haarMoment (X := X) (I := I)).trace = 1 := trace_sphereMoment _
  rw [haarMoment_eq_scalar_projector v₀, Matrix.trace_smul, smul_eq_mul] at htrace
  have hne : (replicaProjector (X := X) (I := I)).trace ≠ 0 := by
    intro h
    simp [h] at htrace
  rw [haarMoment_eq_scalar_projector v₀]
  congr 1
  rw [← one_div]
  exact (eq_div_iff hne).2 htrace

#print axioms Vienna35.haarMoment_eq_normalized_projector
end
end Vienna35
