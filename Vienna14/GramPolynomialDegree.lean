module
public import Vienna14.GramPolynomial
public import Vienna14.ReductionDet
@[expose] public section
namespace Vienna14
open MvPolynomial Matrix
open scoped Matrix
noncomputable section

theorem totalDegree_det_le {ι σ R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (A : Matrix ι ι (MvPolynomial σ R)) (D : ℕ)
    (hD : ∀ i j, (A i j).totalDegree ≤ D) :
    A.det.totalDegree ≤ Fintype.card ι * D := by
  classical
  rw [Matrix.det_apply']
  apply totalDegree_finsetSum_le
  intro π _
  apply (totalDegree_mul _ _).trans
  rw [← map_intCast (MvPolynomial.C : R →+* MvPolynomial σ R),totalDegree_C,zero_add]
  exact (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum (fun i _ => hD (π i) i)).trans (by simp))

theorem totalDegree_polynomialRealPart_le {σ : Type*} (P : MvPolynomial σ ℂ) :
    (polynomialRealPart P).totalDegree ≤ P.totalDegree := by
  unfold polynomialRealPart
  apply totalDegree_finsetSum_le
  intro u hu
  exact (totalDegree_monomial_le _ _).trans (le_totalDegree hu)

theorem gramPolynomial_degree_le (n e : ℕ) :
    (gramPolynomial n e).totalDegree ≤ 2*e := by
  unfold gramPolynomial
  apply (totalDegree_polynomialRealPart_le _).trans
  have h (r s : Fin e) : (symbolicGram (n := n) r s).totalDegree ≤ 2 := by
    unfold symbolicGram
    apply totalDegree_finsetSum_le
    intro ij _
    apply (totalDegree_mul _ _).trans
    have h₀ : (symbolicErrorStar r ij.1 ij.2).totalDegree ≤ 1 := by
      unfold symbolicErrorStar
      apply (totalDegree_sub _ _).trans
      rw [max_le_iff]
      exact ⟨by simp,(totalDegree_mul _ _).trans (by simp)⟩
    have h₁ : (symbolicError s ij.1 ij.2).totalDegree ≤ 1 := by
      unfold symbolicError
      apply (totalDegree_add _ _).trans
      rw [max_le_iff]
      exact ⟨by simp,(totalDegree_mul _ _).trans (by simp)⟩
    exact Nat.add_le_add h₀ h₁
  simpa [Nat.mul_comm] using totalDegree_det_le (symbolicGram (n := n) (e := e)) 2 h

#print axioms gramPolynomial_degree_le
end
end Vienna14
