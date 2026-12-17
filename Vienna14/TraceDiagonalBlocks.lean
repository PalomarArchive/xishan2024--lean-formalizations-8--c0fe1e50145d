module
public import Vienna14.ComplexTraceCongruence
@[expose] public section
noncomputable section
namespace Vienna14
open scoped BigOperators
abbrev RealResidueCarrier (b : Bool) : Type :=
  by cases b; exact ℝ; exact ℂ

instance realResidueField (b : Bool) : Field (RealResidueCarrier b) := by
  cases b <;> infer_instance

instance realResidueAlgebra (b : Bool) : Algebra ℝ (RealResidueCarrier b) := by
  cases b <;> infer_instance

abbrev RealResidueDim (b : Bool) := if b then 2 else 1

def residueBilinearBlock (b : Bool) (m : ℕ)
    (q u v : RealResidueCarrier b) : ℝ := by
  cases b
  · exact (m:ℝ)*q*u*v
  · exact (2*(m:ℝ))*(q*u*v : ℂ).re

def residueWeights (b : Bool) (m : ℕ) (q : RealResidueCarrier b) :
    Fin (RealResidueDim b) → ℝ := by
  cases b
  · exact fun _ => (m:ℝ)*q
  · exact if q = 0 then 0 else ![2*(m:ℝ),-(2*(m:ℝ))]

theorem residueBilinearBlock_diagonalize (b : Bool) (m : ℕ) (q : RealResidueCarrier b) :
    ∃ e : (Fin (RealResidueDim b) → ℝ) ≃ₗ[ℝ] RealResidueCarrier b, ∀ u v,
      residueBilinearBlock b m q (e u) (e v) =
        ∑ i, residueWeights b m q i*u i*v i := by
  cases b with
  | false =>
    let e : (Fin 1 → ℝ) ≃ₗ[ℝ] ℝ :=
      { toFun := fun x => x 0
        invFun := fun r _ => r
        left_inv := fun x => funext (fun i => congrArg x (Subsingleton.elim 0 i))
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    refine ⟨e,fun u v => ?_⟩
    change (m:ℝ)*q*u 0*v 0 = ∑ i : Fin 1, (m:ℝ)*q*u i*v i
    rw [Fin.sum_univ_one]
  | true =>
    let e0 : (Fin 2 → ℝ) ≃ₗ[ℝ] ℝ × ℝ :=
      { toFun := fun x => (x 0,x 1)
        invFun := fun r => ![r.1,r.2]
        left_inv := fun x => funext (fun i => by fin_cases i <;> rfl)
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    by_cases hq : q = 0
    · refine ⟨e0.trans Complex.equivRealProdCLM.symm.toLinearEquiv,fun u v => ?_⟩
      simp [residueBilinearBlock,residueWeights,hq]
    · obtain ⟨e,he⟩ := complex_residue_congruence q hq
      refine ⟨e0.trans e,fun u v => ?_⟩
      simp only [residueBilinearBlock,residueWeights,hq,LinearEquiv.trans_apply,he]
      change (2*(m:ℝ))*(u 0*v 0-u 1*v 1) = ∑ i : Fin 2, (![2*(m:ℝ),-(2*(m:ℝ))] : Fin 2 → ℝ) i*u i*v i
      rw [Fin.sum_univ_two]
      simp
      ring

end Vienna14
#print axioms Vienna14.residueBilinearBlock_diagonalize

