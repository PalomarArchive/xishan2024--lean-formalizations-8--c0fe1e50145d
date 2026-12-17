module
public import Vienna14.WeightedSamplingCover
import all Vienna14.WeightedSamplingCover
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
@[expose] public section
namespace Vienna14
open MvPolynomial
noncomputable section

theorem ballPolynomial_degree {κ : Type*} [Fintype κ] [Nonempty κ] :
    (1 - ∑ i : κ, X i ^ 2 : MvPolynomial κ ℝ).totalDegree = 2 := by
  classical
  let i : κ := Classical.arbitrary κ
  let m : κ →₀ ℕ := Finsupp.single i 2
  have hm : m ≠ 0 := by simp [m]
  have hcoeff : (1 - ∑ i : κ, X i ^ 2 : MvPolynomial κ ℝ).coeff m = -1 := by
    have ht : (∑ j : κ, (X j ^ 2 : MvPolynomial κ ℝ)).coeff m = 1 := by
      rw [MvPolynomial.coeff_sum,Finset.sum_eq_single i]
      · simp [MvPolynomial.coeff_X_pow,m]
      · intro j _ hji
        have hf : Finsupp.single j (2:ℕ) ≠ m := by
          intro he
          have hh := congrArg (fun b : κ →₀ ℕ => b i) he
          simp [m,hji] at hh
        simp [MvPolynomial.coeff_X_pow,hf]
      · simp
    change (AddMonoidAlgebra.coeff _ m) = _
    rw [AddMonoidAlgebra.coeff_sub]
    change (1 : MvPolynomial κ ℝ).coeff m -
      (∑ i : κ, X i ^ 2 : MvPolynomial κ ℝ).coeff m = _
    rw [ht,MvPolynomial.coeff_one,ite_eq_right (Ne.symm hm),zero_sub]
  have hlo := le_totalDegree (p := (1 - ∑ i : κ, X i ^ 2 : MvPolynomial κ ℝ))
    (s := m) (mem_support_iff.mpr (hcoeff ▸ (show (-1:ℝ) ≠ 0 by norm_num)))
  have hlo' : 2 ≤ (1 - ∑ i : κ, X i ^ 2 : MvPolynomial κ ℝ).totalDegree := by
    simpa [m,Finsupp.sum_single_index] using hlo
  apply le_antisymm _ hlo'
  rw [sub_eq_add_neg]
  apply (totalDegree_add _ _).trans
  rw [totalDegree_one,totalDegree_neg,zero_max]
  exact totalDegree_finsetSum_le (fun j _ => by simp [totalDegree_X_pow])

theorem decisionCellPolynomial_even_degree (n k e : ℕ) (g : MvPolynomial (ErrorCoord n e) ℝ) :
    Even (decisionCellPolynomial n k e g).totalDegree := by
  let q := g * (decisionGamma n k e).leadingCoeff
  by_cases hq : q = 0
  · simp [decisionCellPolynomial,show g * (decisionGamma n k e).leadingCoeff = 0 from hq]
  by_cases he : Nonempty (ErrorCoord n e)
  · have := he
    have hb := ballPolynomial_degree (κ := ErrorCoord n e)
    have hb0 : (1 - ∑ i : ErrorCoord n e, X i ^ 2 : MvPolynomial (ErrorCoord n e) ℝ) ≠ 0 := by
      intro H
      rw [H,totalDegree_zero] at hb
      contradiction
    unfold decisionCellPolynomial
    change Even ((1 - ∑ i, X i ^ 2) * q ^ 2).totalDegree
    rw [totalDegree_mul_of_isDomain hb0 (pow_ne_zero _ hq),hb,pow_two,
      totalDegree_mul_of_isDomain hq hq]
    refine ⟨q.totalDegree+1,?_⟩
    omega
  · have : IsEmpty (ErrorCoord n e) := not_nonempty_iff.mp he
    unfold decisionCellPolynomial
    change Even ((1 - ∑ i : ErrorCoord n e, X i ^ 2) * q ^ 2).totalDegree
    simp only [Finset.univ_eq_empty,Finset.sum_empty,sub_zero,one_mul,pow_two,
      totalDegree_mul_of_isDomain hq hq]
    exact ⟨q.totalDegree,rfl⟩

def manuscriptOuterDegree (n k e : ℕ) (g : MvPolynomial (ErrorCoord n e) ℝ) : ℕ :=
    (decisionCellPolynomial n k e g).totalDegree+2

theorem manuscriptOuterDegree_spec (n k e : ℕ) (g : MvPolynomial (ErrorCoord n e) ℝ) :
    Even (manuscriptOuterDegree n k e g) ∧
    (decisionCellPolynomial n k e g).totalDegree < manuscriptOuterDegree n k e g - 1 ∧
    ∀ d : ℕ, Even d → (decisionCellPolynomial n k e g).totalDegree < d →
      manuscriptOuterDegree n k e g ≤ d := by
  obtain ⟨r,hr⟩ := decisionCellPolynomial_even_degree n k e g
  unfold manuscriptOuterDegree
  refine ⟨⟨r+1,by omega⟩,by omega,?_⟩
  rintro d ⟨q,hq⟩ h
  omega

theorem decisionCellPolynomial_lt_manuscriptOuterDegree (n k e : ℕ)
    (g : MvPolynomial (ErrorCoord n e) ℝ) :
    (decisionCellPolynomial n k e g).totalDegree < manuscriptOuterDegree n k e g - 1 :=
  (manuscriptOuterDegree_spec n k e g).2.1

theorem reindexedDecisionCellPolynomial_lt_manuscriptOuterDegree (n k e : ℕ)
    (g : MvPolynomial (ErrorCoord n e) ℝ) :
    (reindexedDecisionCellPolynomial n k e g).totalDegree < manuscriptOuterDegree n k e g - 1 := by
  unfold reindexedDecisionCellPolynomial
  exact (totalDegree_rename_le _ _).trans_lt (decisionCellPolynomial_lt_manuscriptOuterDegree n k e g)

#print axioms manuscriptOuterDegree_spec
end
end Vienna14
