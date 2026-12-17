module
public import Vienna35.HaarMomentStructure
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

@[expose] public section
namespace Vienna35
noncomputable section

open Set Metric MeasureTheory
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [FiniteDimensional ℂ E]

/-- Equal-norm vectors are related by a unitary: match the one-dimensional
subspaces and extend the isometry to the whole Hilbert space. -/
theorem unitary_transitive_norm {x y : E} (h : ‖x‖ = ‖y‖) :
    ∃ u : E ≃ₗᵢ[ℂ] E, u x = y := by
  by_cases hx : x = 0
  · have hy : y = 0 := norm_eq_zero.mp (by simpa [hx] using h.symm)
    exact ⟨LinearIsometryEquiv.refl ℂ E, by simp [hx, hy]⟩
  · let f := LinearMap.toSpanSingleton ℂ E x
    let g := LinearMap.toSpanSingleton ℂ E y
    have hf : Function.Injective f := by
      intro a b hab
      have he : (a - b) • x = 0 := by rw [sub_smul]; exact sub_eq_zero.mpr hab
      exact sub_eq_zero.mp ((smul_eq_zero.mp he).resolve_right hx)
    let l := LinearEquiv.ofInjective f hf
    let L : LinearMap.range f →ₗᵢ[ℂ] E :=
      { toLinearMap := g.comp l.symm.toLinearMap
        norm_map' := by
          intro v
          obtain ⟨a, rfl⟩ := l.surjective v
          change ‖g (l.symm (l a))‖ = ‖(l a : E)‖
          rw [l.symm_apply_apply]
          change ‖a • y‖ = ‖a • x‖
          rw [norm_smul, norm_smul, h] }
    let u : E ≃ₗᵢ[ℂ] E := LinearIsometryEquiv.ofSurjective L.extend
      (LinearMap.injective_iff_surjective.mp L.extend.injective)
    refine ⟨u, ?_⟩
    have h1 : ((l 1 : LinearMap.range f) : E) = x := LinearMap.toSpanSingleton_apply_one ℂ E x
    rw [← h1]
    change L.extend ((l 1 : LinearMap.range f) : E) = y
    rw [L.extend_apply]
    change g (l.symm (l 1)) = y
    rw [l.symm_apply_apply]
    exact LinearMap.toSpanSingleton_apply_one ℂ E y

section Angular
variable [MeasurableSpace E] [BorelSpace E]
local instance : InnerProductSpace ℝ E := InnerProductSpace.complexToReal

def sphereUnitary (u : E ≃ₗᵢ[ℂ] E) : sphere (0 : E) 1 ≃ₜ sphere (0 : E) 1 where
  toFun := sphereAction (⟨u.toLinearEquiv.restrictScalars ℝ, u.norm_map⟩ : E ≃ₗᵢ[ℝ] E)
  invFun := sphereAction (⟨u.symm.toLinearEquiv.restrictScalars ℝ, u.symm.norm_map⟩ : E ≃ₗᵢ[ℝ] E)
  left_inv v := Subtype.ext (u.symm_apply_apply v.1)
  right_inv v := Subtype.ext (u.apply_symm_apply v.1)
  continuous_toFun := u.continuous.comp continuous_subtype_val |>.subtype_mk _
  continuous_invFun := u.symm.continuous.comp continuous_subtype_val |>.subtype_mk _

/-- Angular moments of squared overlap do not depend on the unit test vector. -/
theorem sphere_overlap_moment_constant (n : ℕ) (x y : sphere (0 : E) 1) :
    (∫ v : sphere (0 : E) 1, ‖⟪x.val, v.val⟫_ℂ‖ ^ (2*n) ∂uniformSphere) =
    ∫ v : sphere (0 : E) 1, ‖⟪y.val, v.val⟫_ℂ‖ ^ (2*n) ∂uniformSphere := by
  obtain ⟨u, hu⟩ := unitary_transitive_norm
    ((mem_sphere_zero_iff_norm.mp x.property).trans (mem_sphere_zero_iff_norm.mp y.property).symm)
  let U := sphereUnitary u
  have hU : MeasurePreserving U uniformSphere uniformSphere := uniformSphere_unitary u
  calc
    _ = ∫ v : sphere (0 : E) 1, ‖⟪y.val, (U v).val⟫_ℂ‖ ^ (2*n) ∂uniformSphere := by
      congr 1
      funext v
      change ‖⟪x.val, v.val⟫_ℂ‖ ^ (2*n) = ‖⟪y.val, u v.val⟫_ℂ‖ ^ (2*n)
      rw [← hu, u.inner_map_map]
    _ = _ := hU.integral_comp U.measurableEmbedding (fun v : sphere (0 : E) 1 => ‖⟪y.val, v.val⟫_ℂ‖ ^ (2*n))

end Angular
#print axioms Vienna35.sphere_overlap_moment_constant
end
end Vienna35
