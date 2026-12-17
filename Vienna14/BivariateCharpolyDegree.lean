module
public import Vienna14.ReductionDet
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
@[expose] public section
noncomputable section
namespace Vienna14
open scoped BigOperators Matrix

theorem doublePolynomial_coeff_mul_degree {R : Type*} [CommRing R]
    (p q : Polynomial (Polynomial R)) (D E : ℕ)
    (hp : ∀ j, (p.coeff j).natDegree ≤ D) (hq : ∀ j, (q.coeff j).natDegree ≤ E)
    (j : ℕ) : ((p*q).coeff j).natDegree ≤ D+E := by
  rw [Polynomial.coeff_mul]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i hi
  exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add (hp _) (hq _))

theorem doublePolynomial_coeff_prod_degree {R κ : Type*} [CommRing R]
    (s : Finset κ) (p : κ → Polynomial (Polynomial R)) (E : ℕ)
    (hp : ∀ i ∈ s, ∀ j, ((p i).coeff j).natDegree ≤ E) :
    ∀ j : ℕ, ((∏ i ∈ s, p i).coeff j).natDegree ≤ s.card*E := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro j
      simp only [Finset.prod_empty, Finset.card_empty,zero_mul,Polynomial.coeff_one]
      split <;> simp
  | @insert i s hi ih =>
      intro j
      rw [Finset.prod_insert hi,Finset.card_insert_of_notMem hi,Nat.succ_mul,add_comm]
      exact doublePolynomial_coeff_mul_degree _ _ E _ (hp i (Finset.mem_insert_self _ _))
        (ih (fun k hk => hp k (Finset.mem_insert_of_mem hk))) j

theorem charmatrix_coeff_natDegree_le {R κ : Type*} [CommRing R] [Fintype κ] [DecidableEq κ]
    (M : Matrix κ κ (Polynomial R)) (E : ℕ) (hE : ∀ i j, (M i j).natDegree ≤ E)
    (a b : κ) (j : ℕ) : ((Matrix.charmatrix M a b).coeff j).natDegree ≤ E := by
  by_cases he : a = b
  · subst b
    rw [Matrix.charmatrix_apply_eq,Polynomial.coeff_sub]
    have hx : ((Polynomial.X : Polynomial (Polynomial R)).coeff j).natDegree = 0 := by
      rw [Polynomial.coeff_X]
      split <;> simp
    have hc : ((Polynomial.C (M a a)).coeff j).natDegree ≤ E := by
      rw [Polynomial.coeff_C]
      split <;> simp [hE]
    exact (Polynomial.natDegree_sub_le _ _).trans (max_le (by simp [hx]) hc)
  · rw [Matrix.charmatrix_apply_ne _ _ _ he,Polynomial.coeff_neg,Polynomial.natDegree_neg,Polynomial.coeff_C]
    split <;> simp [hE]

theorem charpoly_coeff_natDegree_le {R κ : Type*} [CommRing R] [Fintype κ] [DecidableEq κ]
    (M : Matrix κ κ (Polynomial R)) (E : ℕ) (hE : ∀ i j, (M i j).natDegree ≤ E)
    (j : ℕ) : (M.charpoly.coeff j).natDegree ≤ Fintype.card κ*E := by
  rw [Matrix.charpoly, Matrix.det_apply', Polynomial.finsetSum_coeff]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro σ hσ
  apply doublePolynomial_coeff_mul_degree _ _ 0 (Fintype.card κ*E) ?_ ?_ j |>.trans
  · simp
  · intro j
    rw [← map_intCast (Polynomial.C : Polynomial R →+* Polynomial (Polynomial R)),Polynomial.coeff_C]
    split <;> simp
  · intro j
    simpa using doublePolynomial_coeff_prod_degree Finset.univ
      (fun i => Matrix.charmatrix M (σ i) i) E
      (fun i _ => charmatrix_coeff_natDegree_le M E hE (σ i) i) j

end Vienna14
#print axioms Vienna14.charpoly_coeff_natDegree_le

