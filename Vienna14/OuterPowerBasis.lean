module
public import Vienna14.OuterWeightedCharpoly
public import Vienna14.OuterCriticalGrid
public import Vienna14.ReductionSpecialization
public import Vienna14.ReductionMulMatrix
public import Vienna14.SeparableCyclicBasis
@[expose] public section
noncomputable section
namespace Vienna14
open MvPolynomial
open scoped BigOperators Matrix
theorem outerRelations_specialize {M : ℕ} (H : MvPolynomial (Fin M) ℝ) (d : ℕ)
    (U : ℝ) (i : Fin M) :
    map (Polynomial.evalRingHom U) (outerRelations H d i) = outerCriticalRealRelations H d U i := by
  have he : (Polynomial.evalRingHom U).comp (Polynomial.C : ℝ →+* Polynomial ℝ) = RingHom.id ℝ := by
    ext r
    simp [Polynomial.evalRingHom,Polynomial.eval₂RingHom]
  have ht : (Polynomial.evalRingHom U) (Polynomial.C (1/(d:ℝ)) * Polynomial.X) = U/(d:ℝ) := by
    rw [map_mul]
    simp [Polynomial.evalRingHom,Polynomial.eval₂RingHom,div_eq_mul_inv,mul_comm]
  unfold outerRelations outerCriticalRealRelations
  rw [map_add,map_one,map_mul,map_C,ht,map_map,he,map_id]

def outerWeightedElement {M : ℕ} (H : MvPolynomial (Fin M) ℝ) (d : ℕ) (U : ℝ) :
    PurePowerQuotient (d-1) (outerCriticalRealRelations H d U) :=
  Ideal.Quotient.mk _ (weightedVariablePolynomial (4*((d-1 : ℕ):ℝ)+1))

theorem outerWeightedCharpoly_eq_regular_at {M : ℕ} (H : MvPolynomial (Fin M) ℝ)
    (d : ℕ) (hd : H.totalDegree < d-1) (U : ℝ) :
    (outerWeightedCharpoly H d hd).map (Polynomial.evalRingHom U) =
      (Algebra.leftMulMatrix (purePowerBasis (d-1) (outerCriticalRealRelations H d U)
        (outerCriticalRealRelations_degree H d hd U)) (outerWeightedElement H d U)).charpoly := by
  classical
  let f := Polynomial.evalRingHom U
  let w : ℝ := 4*((d-1 : ℕ):ℝ)+1
  let g := outerCriticalRealRelations H d U
  let hg := outerCriticalRealRelations_degree H d hd U
  let W := weightedVariablePolynomial (M := M) w
  have hspec : (fun i => map f (outerRelations H d i)) = g :=
    funext (outerRelations_specialize H d U)
  have hspecW : map f (map Polynomial.C W) = W := by
    rw [map_map,show f.comp (Polynomial.C : ℝ →+* Polynomial ℝ) = RingHom.id ℝ by
      ext r; simp [f,Polynomial.evalRingHom,Polynomial.eval₂RingHom],map_id]
  unfold outerWeightedCharpoly
  have hgf (i : Fin M) : (map f (outerRelations H d i)).totalDegree < d-1 := by
    rw [outerRelations_specialize H d U i]
    exact hg i
  rw [← Matrix.charpoly_map, reductionMatrix_map _ _ _ _ hgf]
  have he : reductionMatrix (d-1) (fun i => map f (outerRelations H d i))
      hgf (map f (map Polynomial.C W)) =
      (Algebra.leftMulMatrix (purePowerBasis (d-1) g hg) (outerWeightedElement H d U))ᵀ := by
    have hsame (F G : Fin M → MvPolynomial (Fin M) ℝ) (h : F = G)
        (hF : ∀ i, (F i).totalDegree < d-1) (hG : ∀ i, (G i).totalDegree < d-1) :
        reductionMatrix (d-1) F hF (map f (map Polynomial.C W)) =
          reductionMatrix (d-1) G hG (map f (map Polynomial.C W)) := by
      subst G
      rfl
    rw [hsame _ _ hspec hgf hg]
    rw [hspecW]
    ext a b
    rw [reductionMatrix_eq_mul_repr,Matrix.transpose_apply,Algebra.leftMulMatrix_apply,LinearMap.toMatrix_apply]
    rfl
  rw [he,Matrix.charpoly_transpose]

def outerPowerBasis {M : ℕ} (H : MvPolynomial (Fin M) ℝ)
    (d : ℕ) (hd : H.totalDegree < d-1) (U : ℝ)
    (hsep : ((outerWeightedCharpoly H d hd).map (Polynomial.evalRingHom U)).Separable) :
    PowerBasis ℝ (PurePowerQuotient (d-1) (outerCriticalRealRelations H d U)) := by
  classical
  let B := (d-1)^M
  have hB : 0 < B := pow_pos (by omega) _
  let _ : Nonempty (Fin B) := ⟨⟨0,hB⟩⟩
  let g := outerCriticalRealRelations H d U
  let hg := outerCriticalRealRelations_degree H d hd U
  let V := outerWeightedElement H d U
  have hdim : Module.finrank ℝ (PurePowerQuotient (d-1) g) = B := by
    rw [finrank_purePowerQuotient (d-1) g hg,Fintype.card_fin]
  have hsep' : (Algebra.leftMulMatrix (purePowerBasis (d-1) g hg) V).charpoly.Separable := by
    rw [← outerWeightedCharpoly_eq_regular_at H d hd U]
    exact hsep
  have hli := powers_linearIndependent_of_mulCharpoly_separable (purePowerBasis (d-1) g hg) V B
    (by simp [B]) hsep'
  let pb := Module.Basis.mk hli (hli.span_eq_top_of_card_eq_finrank (by simp [hdim])).ge
  exact ⟨V,B,pb,Module.Basis.mk_apply _ _⟩

end Vienna14

#print axioms Vienna14.outerPowerBasis
