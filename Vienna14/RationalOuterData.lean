module
public import Vienna14.WeightedRationalLift
public import Vienna14.OuterHeightPolynomial
public import Vienna14.ExecutableRationalPolynomial
@[expose] public section
namespace Vienna14
open MvPolynomial Polynomial
open scoped BigOperators Matrix
noncomputable section

def ratOuterRelations {κ : Type*} (H : MvPolynomial κ ℚ) (d : ℕ) (i : κ) :
    MvPolynomial κ (Polynomial ℚ) :=
  1 + MvPolynomial.C (Polynomial.C (1/(d:ℚ)) * Polynomial.X) *
    MvPolynomial.map Polynomial.C (pderiv i H)

theorem ratOuterRelations_degree {κ : Type*} [Fintype κ]
    (H : MvPolynomial κ ℚ) (d : ℕ) (hd : H.totalDegree < d-1) (i : κ) :
    (ratOuterRelations H d i).totalDegree < d-1 := by
  unfold ratOuterRelations
  apply (totalDegree_add _ _).trans_lt
  rw [max_lt_iff,totalDegree_one]
  refine ⟨by omega,(totalDegree_mul _ _).trans_lt ?_⟩
  rw [totalDegree_C,zero_add]
  exact ((totalDegree_map_le_generic _ _).trans (totalDegree_pderiv_le_ring H i)).trans_lt hd

theorem ratOuterRelations_cast {κ : Type*} (H : MvPolynomial κ ℚ) (d : ℕ) (i : κ) :
    MvPolynomial.map (Polynomial.mapRingHom (Rat.castHom ℝ)) (ratOuterRelations H d i) =
      outerRelations (MvPolynomial.map (Rat.castHom ℝ) H) d i := by
  let f := Rat.castHom ℝ
  let F := Polynomial.mapRingHom f
  have hf : F.comp (Polynomial.C : ℚ →+* Polynomial ℚ) = Polynomial.C.comp f := by
    apply RingHom.ext
    intro r
    exact Polynomial.map_C _
  have hC : F (Polynomial.C (1/(d:ℚ)) * Polynomial.X) =
      Polynomial.C (1/(d:ℝ))*Polynomial.X := by
    change (Polynomial.C (1/(d:ℚ)) * Polynomial.X : Polynomial ℚ).map f = _
    rw [Polynomial.map_mul,Polynomial.map_C,Polynomial.map_X]
    congr 1
    simp [f]
  unfold ratOuterRelations outerRelations
  rw [map_add,map_one,map_mul,MvPolynomial.map_C,hC,MvPolynomial.map_map,hf,←
    MvPolynomial.map_map, pderiv_map]

theorem mapPolynomialC_cast {κ : Type*} (H : MvPolynomial κ ℚ) :
    MvPolynomial.map (Polynomial.mapRingHom (Rat.castHom ℝ)) (MvPolynomial.map Polynomial.C H) =
      MvPolynomial.map Polynomial.C (MvPolynomial.map (Rat.castHom ℝ) H) := by
  let f := Rat.castHom ℝ
  let F := Polynomial.mapRingHom f
  have hf : F.comp (Polynomial.C : ℚ →+* Polynomial ℚ) = Polynomial.C.comp f := by
    apply RingHom.ext
    intro r
    exact Polynomial.map_C _
  change MvPolynomial.map F (MvPolynomial.map Polynomial.C H) = _
  rw [MvPolynomial.map_map,MvPolynomial.map_map,hf]

/-- The exact rational matrix before specializing the parameter U. -/
def ratOuterMultiplicationMatrix {κ : Type*} [DecidableEq κ] [Fintype κ]
    (H W : MvPolynomial κ ℚ) (d : ℕ) (hd : H.totalDegree < d-1) :
    Matrix (κ → Fin (d-1)) (κ → Fin (d-1)) (Polynomial ℚ) :=
  reductionMatrix (d-1) (ratOuterRelations H d) (ratOuterRelations_degree H d hd)
    (MvPolynomial.map Polynomial.C W)

theorem ratOuterMultiplicationMatrix_cast {κ : Type*} [DecidableEq κ] [Fintype κ]
    (H W : MvPolynomial κ ℚ) (d : ℕ) (hd : H.totalDegree < d-1)
    (hreal : (MvPolynomial.map (Rat.castHom ℝ) H).totalDegree < d-1) :
    (ratOuterMultiplicationMatrix H W d hd).map (Polynomial.mapRingHom (Rat.castHom ℝ)) =
      reductionMatrix (d-1) (outerRelations (MvPolynomial.map (Rat.castHom ℝ) H) d)
      (outerRelations_degree _ d hreal) (MvPolynomial.map Polynomial.C (MvPolynomial.map (Rat.castHom ℝ) W)) := by
  let F := Polynomial.mapRingHom (Rat.castHom ℝ)
  have he : (fun i => MvPolynomial.map F (ratOuterRelations H d i)) =
      outerRelations (MvPolynomial.map (Rat.castHom ℝ) H) d := funext (ratOuterRelations_cast H d)
  have hdeg := fun i => ((totalDegree_map_le_generic F _).trans_lt (ratOuterRelations_degree H d hd i))
  unfold ratOuterMultiplicationMatrix
  rw [reductionMatrix_map _ _ _ _ hdeg,mapPolynomialC_cast]
  have hsame (r s : κ → MvPolynomial κ (Polynomial ℝ)) (hs : r = s)
      (hr : ∀ i, (r i).totalDegree < d-1) (hss : ∀ i, (s i).totalDegree < d-1) :
      reductionMatrix (d-1) r hr (MvPolynomial.map Polynomial.C (MvPolynomial.map (Rat.castHom ℝ) W)) =
      reductionMatrix (d-1) s hss (MvPolynomial.map Polynomial.C (MvPolynomial.map (Rat.castHom ℝ) W)) := by
    subst s
    rfl
  exact hsame _ _ he _ _

def ratWeightedVariable {M : ℕ} (w : ℚ) : MvPolynomial (Fin M) ℚ :=
  ∑ i : Fin M, MvPolynomial.C (w^i.val) * MvPolynomial.X i

theorem ratWeightedVariable_cast {M : ℕ} (w : ℚ) :
    MvPolynomial.map (Rat.castHom ℝ) (ratWeightedVariable (M := M) w) =
      weightedVariablePolynomial (M := M) (w:ℝ) := by
  unfold ratWeightedVariable weightedVariablePolynomial
  simp [map_sum,map_mul,MvPolynomial.map_C,MvPolynomial.map_X]

def ratOuterWeightedCharpoly {M : ℕ} (H : MvPolynomial (Fin M) ℚ) (d : ℕ)
    (hd : H.totalDegree < d-1) : Polynomial (Polynomial ℚ) :=
  (ratOuterMultiplicationMatrix H (ratWeightedVariable (4*((d-1:ℕ):ℚ)+1)) d hd).charpoly

theorem ratOuterWeightedCharpoly_cast {M : ℕ} (H : MvPolynomial (Fin M) ℚ) (d : ℕ)
    (hd : H.totalDegree < d-1)
    (hreal : (MvPolynomial.map (Rat.castHom ℝ) H).totalDegree < d-1) :
    (ratOuterWeightedCharpoly H d hd).map (Polynomial.mapRingHom (Rat.castHom ℝ)) =
      outerWeightedCharpoly (MvPolynomial.map (Rat.castHom ℝ) H) d hreal := by
  unfold ratOuterWeightedCharpoly outerWeightedCharpoly
  rw [← Matrix.charpoly_map,ratOuterMultiplicationMatrix_cast _ _ _ _ hreal,ratWeightedVariable_cast]
  congr 4
  push_cast
  rfl

#print axioms ratOuterWeightedCharpoly_cast
end
end Vienna14
