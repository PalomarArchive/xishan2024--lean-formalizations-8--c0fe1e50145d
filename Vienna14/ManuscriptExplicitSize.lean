module
public import Vienna14.NestedReductionDegree
public import Vienna14.GramPolynomialDegree
public import Vienna14.ManuscriptExactGuarantee
import all Vienna14.DecisionCells
@[expose] public section
noncomputable section
namespace Vienna14
open MvPolynomial Polynomial
open scoped BigOperators Matrix
set_option maxHeartbeats 1200000

theorem nestedCoeffBound_sub {σ R : Type*} [CommRing R]
    {P Q : Polynomial (MvPolynomial σ R)} {d : ℕ}
    (hp : nestedCoeffBound P d) (hq : nestedCoeffBound Q d) :
    nestedCoeffBound (P-Q) d := by
  intro i
  rw [Polynomial.coeff_sub]
  exact (totalDegree_sub _ _).trans (max_le (hp i) (hq i))

theorem nestedCoeffBound_X {σ R : Type*} [CommRing R] :
    nestedCoeffBound (Polynomial.X : Polynomial (MvPolynomial σ R)) 0 := by
  intro i
  rw [Polynomial.coeff_X]
  split <;> simp

theorem nested_symbolic_det_leading_degree {ι σ : Type*} [Fintype ι] [DecidableEq ι]
    (P : MvPolynomial ι (MvPolynomial σ ℝ)) (hP : P.totalDegree ≤ 4)
    (hPD : ∀ u, (P.coeff u).totalDegree ≤ 4) (C₀ : ℝ) :
    (penaltyDetPolynomial P hP C₀).leadingCoeff.totalDegree ≤
      4*(4*Fintype.card ι+7)*5^Fintype.card ι := by
  let N := Fintype.card ι
  let P' := MvPolynomial.map Polynomial.C P
  let T : Polynomial (MvPolynomial σ ℝ) := Polynomial.X
  let T6 : Polynomial (MvPolynomial σ ℝ) := Polynomial.C (MvPolynomial.C (-(1/6:ℝ))) * T
  let C0 : Polynomial (MvPolynomial σ ℝ) := Polynomial.C (MvPolynomial.C C₀)
  let hP' : P'.totalDegree ≤ 4 := (totalDegree_map_le_generic _ _).trans hP
  let G := symbolicRelations P' T6
  let hG := symbolicRelations_degree P' hP' T6
  let W := symbolicObjective P' T C0
  have hT : nestedCoeffBound T 0 := nestedCoeffBound_X
  have hT6 : nestedCoeffBound T6 0 := by
    simpa only [T6,zero_add] using nestedCoeffBound_mul
      (nestedCoeffBound_C (MvPolynomial.C (-(1/6:ℝ))) 0 (by simp)) hT
  have hC : nestedCoeffBound C0 4 := nestedCoeffBound_C _ _ (by simp)
  have hD (u : ι →₀ ℕ) : nestedCoeffBound (P'.coeff u) 4 := by
    rw [show P'.coeff u = Polynomial.C (P.coeff u) by unfold P'; rw [MvPolynomial.coeff_map]]
    exact nestedCoeffBound_C _ _ (hPD u)
  have hGcoeff (i : ι) (u : ι →₀ ℕ) : nestedCoeffBound ((G i).coeff u) 4 := by
    classical
    unfold G symbolicRelations
    rw [MvPolynomial.coeff_C_mul,MvPolynomial.coeff_pderiv]
    have H := nestedCoeffBound_mul hT6
      (nestedCoeffBound_mul (nestedCoeffBound_nat (R := ℝ) (σ := σ) ((u i)+1) 0)
        (hD (u+Finsupp.single i 1)))
    simpa [nsmul_eq_mul,mul_comm,mul_left_comm,mul_assoc] using H
  have hWcoeff (u : ι →₀ ℕ) : nestedCoeffBound (W.coeff u) 4 := by
    classical
    unfold W symbolicObjective
    rw [AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,AddMonoidAlgebra.coeff_sub,Finsupp.sub_apply,MvPolynomial.coeff_C,
      MvPolynomial.coeff_C_mul,MvPolynomial.coeff_sum]
    apply nestedCoeffBound_sub (nestedCoeffBound_sub ?_ ?_) ?_
    · split <;> first | exact hC | exact nestedCoeffBound_zero _
    · simpa only [zero_add] using nestedCoeffBound_mul hT (hD u)
    · apply nestedCoeffBound_sum
      intro i _
      rw [MvPolynomial.coeff_X_pow]
      split
      · simpa only [Nat.cast_one] using (nestedCoeffBound_nat (σ := σ) (R := ℝ) 1 4)
      · exact nestedCoeffBound_zero _
  have hWd : W.totalDegree ≤ 6 := by
    unfold W symbolicObjective
    apply (totalDegree_sub _ _).trans
    rw [max_le_iff]
    constructor
    · apply (totalDegree_sub _ _).trans
      rw [max_le_iff,totalDegree_C]
      exact ⟨by omega,(totalDegree_mul _ _).trans (by rw [totalDegree_C,zero_add]; omega)⟩
    · exact totalDegree_finsetSum_le (fun i _ => by simp [totalDegree_X_pow])
  have hbound (i j : ι → Fin 5) :
      nestedCoeffBound (reductionMatrix 5 G hG W i j) (4*(4*N+7)) := by
    intro u
    apply (reductionMatrix_nestedCoeffBound 5 G hG 4 4 hGcoeff W hWcoeff i j u).trans
    dsimp [N]
    omega
  have hdet := determinant_nestedCoeffBound_le _ _ hbound
  have hl := hdet (penaltyDetPolynomial P hP C₀).natDegree
  change (((penaltyDetPolynomial P hP C₀).coeff (penaltyDetPolynomial P hP C₀).natDegree).totalDegree) ≤ _ at hl
  rw [Polynomial.coeff_natDegree,Fintype.card_fun,Fintype.card_fin] at hl
  simpa [N,Nat.mul_comm] using hl

theorem decisionGamma_leading_degree_bound (n k e : ℕ) :
    (decisionGamma n k e).leadingCoeff.totalDegree ≤
      4*(4*Fintype.card (FrameCoord n k)+7)*5^Fintype.card (FrameCoord n k) :=
  nested_symbolic_det_leading_degree _ (decisionNested_degree n k e)
    (nested_error_coefficient_degree n k e) _

theorem manuscript_model_bound_explicit (n k e : ℕ) :
    (manuscriptOuterDegree n k e (gramPolynomial n e)-1)^Fintype.card (ErrorCoord n e) ≤
      (3+4*e+8*(4*(2*n*k)+7)*5^(2*n*k))^(2*e*n^2) := by
  let N := Fintype.card (FrameCoord n k)
  let M := Fintype.card (ErrorCoord n e)
  have hN : N = 2*n*k := by simp [N]; ring
  have hM : M = 2*e*n^2 := by simp [M]; ring
  have hball : (1 - ∑ i : ErrorCoord n e, MvPolynomial.X i ^ 2 :
      MvPolynomial (ErrorCoord n e) ℝ).totalDegree ≤ 2 := by
    apply (totalDegree_sub _ _).trans
    rw [max_le_iff,totalDegree_one]
    exact ⟨by omega,totalDegree_finsetSum_le (fun i _ => by simp [totalDegree_X_pow])⟩
  have hdg := gramPolynomial_degree_le n e
  have hΓ := decisionGamma_leading_degree_bound n k e
  let hγ := (decisionGamma n k e).leadingCoeff
  have hprod : ((gramPolynomial n e)*hγ).totalDegree ≤ 2*e + 4*(4*N+7)*5^N :=
    (totalDegree_mul _ _).trans (Nat.add_le_add hdg hΓ)
  have hdeg : (decisionCellPolynomial n k e (gramPolynomial n e)).totalDegree ≤
      2 + 2*(2*e + 4*(4*N+7)*5^N) := by
    unfold decisionCellPolynomial
    exact (totalDegree_mul _ _).trans (Nat.add_le_add hball
      ((totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ hprod)))
  change (manuscriptOuterDegree n k e (gramPolynomial n e)-1)^M ≤ _
  rw [← hN,← hM]
  apply Nat.pow_le_pow_left
  unfold manuscriptOuterDegree
  rw [show (decisionCellPolynomial n k e (gramPolynomial n e)).totalDegree + 2 - 1 =
      (decisionCellPolynomial n k e (gramPolynomial n e)).totalDegree + 1 by omega]
  exact (Nat.add_le_add_right hdeg 1).trans_eq (by ring)

#print axioms decisionGamma_leading_degree_bound
#print axioms manuscript_model_bound_explicit
end Vienna14
