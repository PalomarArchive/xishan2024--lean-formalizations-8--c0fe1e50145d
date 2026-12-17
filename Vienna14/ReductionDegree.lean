module
public import Vienna14.ReductionDet
public import Mathlib.Algebra.Polynomial.BigOperators
@[expose] public section
noncomputable section
namespace Vienna14
open MvPolynomial
open scoped BigOperators
/-- Degree of every coordinate grows by at most one per exponent-weight
decrease when all relation coefficients are affine in the exterior variable. -/
theorem reductionCoordinates_natDegree {ι R : Type*} [Fintype ι] [CommRing R]
    (q : ℕ) (g : ι → MvPolynomial ι (Polynomial R))
    (hg : ∀ i, (g i).totalDegree < q)
    (D : ℕ) (hD : ∀ i u, ((g i).coeff u).natDegree ≤ D)
    (a : ι →₀ ℕ) (b : ι → Fin q) :
    (reductionCoordinates q g hg a b).natDegree ≤ exponentWeight a * D := by
  classical
  apply (measure exponentWeight).wf.induction a
  intro a ih
  by_cases h : ∀ i, a i < q
  · rw [reductionCoordinates.eq_def q g hg a,dite_eq_left h]
    split <;> simp
  · let hb : ∃ i, q ≤ a i := by simpa only [not_forall,not_lt] using h
    let i := hb.choose
    let s := a - Finsupp.single i q
    have he := exponentSplit q a i hb.choose_spec
    rw [reductionCoordinates.eq_def q g hg a,dite_eq_right h]
    change (∑ u ∈ (g i).support.attach,
      (g i).coeff u.1 * reductionCoordinates q g hg (s + u.1) b).natDegree ≤ exponentWeight a * D
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro u hu
    have hs : exponentWeight s + q = exponentWeight a := he.2
    have hu' := (le_totalDegree u.2).trans_lt (hg i)
    rw [Finsupp.sum_fintype _ _ (by simp)] at hu'
    change exponentWeight u.1 < q at hu'
    have hl : exponentWeight (s + u.1) < exponentWeight a := by
      rw [exponentWeight_add]
      omega
    apply Polynomial.natDegree_mul_le.trans
    have hbound := Nat.add_le_add (hD i u.1) (ih (s+u.1) hl)
    apply hbound.trans
    rw [add_comm, ← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ hl

theorem reductionMatrix_natDegree {ι R : Type*} [Fintype ι] [CommRing R]
    (q : ℕ) (g : ι → MvPolynomial ι (Polynomial R))
    (hg : ∀ i, (g i).totalDegree < q)
    (D E : ℕ) (hD : ∀ i u, ((g i).coeff u).natDegree ≤ D)
    (W : MvPolynomial ι (Polynomial R)) (hE : ∀ u, (W.coeff u).natDegree ≤ E)
    (a b : ι → Fin q) :
    (reductionMatrix q g hg W a b).natDegree ≤
      E + (Fintype.card ι * (q-1) + W.totalDegree) * D := by
  classical
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro u hu
  apply Polynomial.natDegree_mul_le.trans
  apply Nat.add_le_add (hE _)
  apply (reductionCoordinates_natDegree q g hg D hD _ _).trans
  apply Nat.mul_le_mul_right
  rw [exponentWeight_add]
  apply Nat.add_le_add
  · unfold exponentWeight
    have h (i : ι) : boundedMonomial q a i ≤ q-1 := by
      change (a i).val ≤ q-1
      have hf := (a i).isLt
      omega
    exact (Finset.sum_le_sum (fun i _ => h i)).trans (by simp)
  · have he := le_totalDegree hu
    rw [Finsupp.sum_fintype _ _ (by simp)] at he
    exact he

theorem determinant_natDegree_le {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] (M : Matrix ι ι (Polynomial R)) (D : ℕ)
    (hD : ∀ i j, (M i j).natDegree ≤ D) :
    M.det.natDegree ≤ Fintype.card ι * D := by
  classical
  rw [Matrix.det_apply']
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro σ hσ
  apply Polynomial.natDegree_mul_le.trans
  rw [Polynomial.natDegree_intCast,zero_add]
  exact (Polynomial.natDegree_prod_le _ _).trans
    ((Finset.sum_le_sum (fun i _ => hD (σ i) i)).trans (by simp))

end Vienna14
#print axioms Vienna14.reductionMatrix_natDegree
#print axioms Vienna14.determinant_natDegree_le

