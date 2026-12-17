module
public import Vienna14.OuterWeightedCharpoly
public import Vienna14.BivariateCharpolyDegree
public import Vienna14.ParameterDiscriminant
@[expose] public section
noncomputable section
namespace Vienna14
open MvPolynomial
open scoped BigOperators Matrix
theorem outerRelation_coeff_natDegree_le {M : ℕ} (H : MvPolynomial (Fin M) ℝ)
    (d : ℕ) (i : Fin M) (u : Fin M →₀ ℕ) : ((outerRelations H d i).coeff u).natDegree ≤ 1 := by
  classical
  unfold outerRelations
  rw [AddMonoidAlgebra.coeff_add,Finsupp.add_apply,MvPolynomial.coeff_C_mul,MvPolynomial.coeff_map]
  have h₁ : ((1 : MvPolynomial (Fin M) (Polynomial ℝ)).coeff u).natDegree ≤ 1 := by
    rw [← C_1,coeff_C]
    split <;> simp
  have h₂ : ((Polynomial.C (1/(d:ℝ)) * Polynomial.X) *
      Polynomial.C ((pderiv i H).coeff u)).natDegree ≤ 1 := by
    apply Polynomial.natDegree_mul_le.trans
    rw [Polynomial.natDegree_C,add_zero]
    exact (Polynomial.natDegree_mul_le).trans (by simp)
  exact Polynomial.natDegree_add_le_of_degree_le h₁ h₂

theorem weightedVariablePolynomial_totalDegree {M : ℕ} (w : ℝ) :
    (weightedVariablePolynomial (M := M) w).totalDegree ≤ 1 := by
  unfold weightedVariablePolynomial
  apply totalDegree_finsetSum_le
  intro i hi
  exact (totalDegree_mul _ _).trans (by simp only [totalDegree_C,totalDegree_X,zero_add]; exact le_rfl)

theorem outerWeightedCharpoly_coeff_parameter_degree {M : ℕ} (H : MvPolynomial (Fin M) ℝ)
    (d : ℕ) (hd : H.totalDegree < d-1) (j : ℕ) :
    ((outerWeightedCharpoly H d hd).coeff j).natDegree ≤ (d-1)^M * (M*(d-1)+1) := by
  classical
  have he : ∀ a b, (reductionMatrix (d-1) (outerRelations H d) (outerRelations_degree H d hd)
      (map Polynomial.C (weightedVariablePolynomial (M := M) (4*((d-1 : ℕ):ℝ)+1))) a b).natDegree ≤
        M*(d-1)+1 := by
    intro a b
    have HH := reductionMatrix_natDegree (d-1) (outerRelations H d) (outerRelations_degree H d hd)
      1 0 (outerRelation_coeff_natDegree_le H d)
      (map Polynomial.C (weightedVariablePolynomial (M := M) (4*((d-1 : ℕ):ℝ)+1)))
      (fun j => by rw [coeff_map,Polynomial.natDegree_C]) a b
    apply HH.trans
    simp only [zero_add,mul_one,Fintype.card_fin]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
      ((totalDegree_map_le_generic _ _).trans (weightedVariablePolynomial_totalDegree _))
  unfold outerWeightedCharpoly
  have HH := charpoly_coeff_natDegree_le _ _ he j
  simpa using HH

theorem outerWeightedCharpoly_in_exact_window {M : ℕ} (H : MvPolynomial (Fin M) ℝ)
    (d : ℕ) (hd : H.totalDegree < d-1) (U₀ : ℕ) :
    let B := (d-1)^M
    ∃ U : ℕ, U₀ ≤ U ∧ U ≤ U₀ + 2*B^2*(M*(d-1)+1) ∧
      ((outerWeightedCharpoly H d hd).map (Polynomial.evalRingHom (U:ℝ))).Separable := by
  let P := outerWeightedCharpoly H d hd
  let B := (d-1)^M
  let E := M*(d-1)+1
  have hB : 0 < B := pow_pos (by omega) _
  have hp : P.natDegree = B := outerWeightedCharpoly_natDegree H d hd
  obtain ⟨U,hlo,hhi,hsep⟩ := exists_separable_parameter_in_window P (outerWeightedCharpoly_monic H d hd)
    (hp.symm ▸ hB) (outerWeightedCharpoly_zero_separable H d hd) U₀
  have hdeg := parameterDiscriminant_natDegree_le P (B*E) (outerWeightedCharpoly_coeff_parameter_degree H d hd)
  refine ⟨U,hlo,hhi.trans (Nat.add_le_add_left (hdeg.trans ?_) _),hsep⟩
  rw [hp]
  calc
    (B-1+B)*(B*E) ≤ (B+B)*(B*E) := Nat.mul_le_mul_right _ (by omega)
    _ = 2*B^2*E := by ring

end Vienna14

#print axioms Vienna14.outerWeightedCharpoly_in_exact_window
