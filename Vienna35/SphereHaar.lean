module
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

@[expose] public section
namespace Vienna35
noncomputable section

open Set Metric MeasureTheory
open scoped Pointwise ENNReal

section Angular
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- The sphere map induced by a real linear isometry, hence by a complex
unitary under restriction of scalars. -/
def sphereAction (u : E ≃ₗᵢ[ℝ] E) (v : sphere (0 : E) 1) :
    sphere (0 : E) 1 :=
  ⟨u v.1, by simp⟩

theorem measurable_sphereAction (u : E ≃ₗᵢ[ℝ] E) :
    Measurable (sphereAction u) :=
  (u.continuous.measurable.comp measurable_subtype_coe).subtype_mk

theorem radial_preimage_sphere (u : E ≃ₗᵢ[ℝ] E) (s : Set (sphere (0 : E) 1)) :
    Ioo (0 : ℝ) 1 • (Subtype.val '' (sphereAction u ⁻¹' s)) =
      u ⁻¹' (Ioo (0 : ℝ) 1 • (Subtype.val '' s)) := by
  ext x
  constructor
  · rintro ⟨r, hr, z, ⟨v, hv, rfl⟩, rfl⟩
    exact ⟨r, hr, u v.1, ⟨sphereAction u v, hv, rfl⟩, (u.map_smul r v.1).symm⟩
  · rintro ⟨r, hr, z, ⟨v, hv, rfl⟩, he⟩
    let w := sphereAction u.symm v
    have hw : sphereAction u w = v := Subtype.ext (u.apply_symm_apply v.1)
    refine ⟨r, hr, w.1, ⟨w, ?_, rfl⟩, ?_⟩
    · change sphereAction u w ∈ s
      rwa [hw]
    · apply u.injective
      rw [u.map_smul]
      simpa [w, sphereAction] using he

theorem measurePreserving_sphereAction (μ : Measure E) (u : E ≃ₗᵢ[ℝ] E)
    (hu : MeasurePreserving u μ μ) :
    MeasurePreserving (sphereAction u) μ.toSphere μ.toSphere := by
  refine ⟨measurable_sphereAction u, ?_⟩
  ext s hs
  rw [Measure.map_apply (measurable_sphereAction u) hs,
    μ.toSphere_apply' ((measurable_sphereAction u) hs), μ.toSphere_apply' hs,
    radial_preimage_sphere u s]
  congr 1
  calc
    _ = _ := (u.toContinuousLinearEquiv.toHomeomorph.measurableEmbedding.map_apply μ _).symm
    _ = _ := congrArg (fun m : Measure E => m _) hu.map_eq

end Angular

section Normalized

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- Normalized angular measure of Lebesgue volume in a real Hilbert space. -/
noncomputable def uniformSphere : Measure (sphere (0 : E) 1) :=
  ((volume : Measure E).toSphere univ)⁻¹ • (volume : Measure E).toSphere

/-- Orthogonal invariance of the normalized sphere law. -/
theorem uniformSphere_invariant (u : E ≃ₗᵢ[ℝ] E) :
    MeasurePreserving (sphereAction u) uniformSphere uniformSphere := by
  have hu := measurePreserving_sphereAction (volume : Measure E) u u.measurePreserving
  exact hu.smul_measure _

theorem uniformSphere_univ [Nontrivial E] :
    (uniformSphere : Measure (sphere (0 : E) 1)) univ = 1 := by
  let ν := (volume : Measure E).toSphere
  have hν : ν ≠ 0 := Measure.toSphere_ne_zero _
  have h0 : ν univ ≠ 0 := fun h => hν (Measure.measure_univ_eq_zero.mp h)
  have ht : ν univ ≠ ∞ := measure_ne_top _ _
  change ((ν univ)⁻¹ • ν) univ = 1
  rw [Measure.smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel h0 ht

end Normalized

section ComplexUnitary
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℂ E]

local instance : InnerProductSpace ℝ E := InnerProductSpace.complexToReal

/-- The action of a complex unitary preserves the normalized angular law
of its underlying real Hilbert space. -/
theorem uniformSphere_unitary (u : E ≃ₗᵢ[ℂ] E) :
    MeasurePreserving
      (sphereAction (⟨u.toLinearEquiv.restrictScalars ℝ, u.norm_map⟩ : E ≃ₗᵢ[ℝ] E))
      uniformSphere uniformSphere :=
  uniformSphere_invariant _

end ComplexUnitary

#print axioms Vienna35.uniformSphere_unitary
#print axioms Vienna35.uniformSphere_univ

#print axioms Vienna35.uniformSphere_invariant
end
end Vienna35
