module
public import Vienna14.ReductionAtZero

@[expose] public section
noncomputable section
namespace Vienna14
open MvPolynomial
open scoped BigOperators

theorem totalDegree_pderiv_le_ring {ι R : Type*} [Fintype ι] [CommRing R]
    (P : MvPolynomial ι R) (i : ι) : (pderiv i P).totalDegree ≤ P.totalDegree := by
  classical
  rw [show pderiv i P = ∑ u ∈ P.support, pderiv i (monomial u (P.coeff u)) by
    rw [← map_sum, support_sum_monomial_coeff]]
  apply totalDegree_finsetSum_le
  intro u hu
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans ?_
  have he := le_totalDegree hu
  rw [Finsupp.sum_fintype _ _ (by simp)] at he ⊢
  exact (Finset.sum_le_sum (fun j _ => Nat.sub_le _ _)).trans he

def symbolicRelations {ι R : Type*} [CommRing R]
    (P : MvPolynomial ι R) (T6 : R) (i : ι) : MvPolynomial ι R :=
  C T6 * pderiv i P

theorem symbolicRelations_degree {ι R : Type*} [Fintype ι] [CommRing R]
    (P : MvPolynomial ι R) (hP : P.totalDegree ≤ 4) (T6 : R) (i : ι) :
    (symbolicRelations P T6 i).totalDegree < 5 := by
  exact (totalDegree_mul _ _).trans_lt (by
    rw [totalDegree_C,zero_add]
    exact ((totalDegree_pderiv_le_ring P i).trans hP).trans_lt (by decide))

def symbolicObjective {ι R : Type*} [Fintype ι] [CommRing R]
    (P : MvPolynomial ι R) (T C0 : R) : MvPolynomial ι R :=
  C C0 - C T * P - ∑ i, X i ^ 6

/-- This is literally an element of the exterior coefficient ring R; taking
R to be a polynomial ring gives symbolic dependence by construction. -/
def symbolicCriticalDet {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (P : MvPolynomial ι R) (hP : P.totalDegree ≤ 4) (T T6 C0 : R) : R :=
  (reductionMatrix 5 (symbolicRelations P T6) (symbolicRelations_degree P hP T6)
    (symbolicObjective P T C0)).det

theorem symbolicCriticalDet_eval_eq_zero {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (P : MvPolynomial ι R) (hP : P.totalDegree ≤ 4) (T T6 C0 : R)
    (f : R →+* ℝ) (hf : f T6 = -(f T / 6)) (x : ι → ℝ)
    (hmin : ∀ y, penalizedObjective (fun z => eval z (map f P)) (f T) x ≤
      penalizedObjective (fun z => eval z (map f P)) (f T) y)
    (hC : penalizedObjective (fun z => eval z (map f P)) (f T) x = f C0) :
    f (symbolicCriticalDet P hP T T6 C0) = 0 := by
  classical
  have hm (y : ι → ℝ) : eval x (perturbedDecisionPoly (map f P) (f T)) ≤
      eval y (perturbedDecisionPoly (map f P) (f T)) := by
    simpa only [eval_perturbedDecisionPoly] using hmin y
  have hx := perturbed_min_critical_equations (map f P) (f T) x hm
  apply reductionMatrix_det_eval_zero 5 (by decide) _ _ f x
  · intro i
    rw [symbolicRelations, eval₂_mul, eval₂_C, hf, ← eval_map]
    rw [← pderiv_map]
    exact hx i
  · unfold symbolicObjective
    simp only [eval₂_sub,eval₂_mul,eval₂_C]
    change _ - (eval₂Hom f x) (∑ i, X i ^ 6) = _
    simp only [map_sum,map_pow]
    change _ - (∑ i, eval₂ f x (X i) ^ 6) = _
    simp only [eval₂_X]
    rw [← eval_map]
    unfold penalizedObjective sixthPenalty at hC
    linarith

theorem symbolicCriticalDet_eval_at_zero {ι R S : Type*} [Fintype ι]
    [DecidableEq ι] [CommRing R] [CommRing S]
    (P : MvPolynomial ι R) (hP : P.totalDegree ≤ 4) (T T6 C0 : R)
    (f : R →+* S) (ht : f T = 0) (ht6 : f T6 = 0) :
    f (symbolicCriticalDet P hP T T6 C0) = (f C0) ^ (5 ^ Fintype.card ι) := by
  classical
  rw [symbolicCriticalDet,RingHom.map_det]
  change ((reductionMatrix 5 (symbolicRelations P T6) _ (symbolicObjective P T C0)).map f).det = _
  have hz (i : ι) : map f (symbolicRelations P T6 i) = 0 := by simp [symbolicRelations,ht6]
  have he : map f (symbolicObjective P T C0) =
      C (f C0) - ∑ i, X i ^ 6 := by simp [symbolicObjective,ht]
  have hcoeff (u : ι →₀ ℕ) (hu : ∀ i, u i < 5) :
      (map f (symbolicObjective P T C0)).coeff u = if u = 0 then f C0 else 0 := by
    have hp (i : ι) : u ≠ Finsupp.single i 6 := by
      intro h
      have hh := hu i
      rw [h,Finsupp.single_eq_same] at hh
      omega
    rw [he, coeff_sub, coeff_C, coeff_sum]
    have hs : (∑ i : ι, ((X i : MvPolynomial ι S) ^ 6).coeff u) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      rw [X_pow_eq_monomial, coeff_monomial]
      simp [Ne.symm (hp i)]
    rw [hs,sub_zero]
    simp [eq_comm]
  rw [reductionMatrix_map_diagonal_of_no_low_terms _ _ _ f hz _ (f C0)
    (by simpa only [coeff_map,ite_true] using hcoeff 0 (by simp))
    (fun u hu h => by simpa [coeff_map,hu] using hcoeff u h)]
  simp [Matrix.det_diagonal]

end Vienna14
#print axioms Vienna14.symbolicCriticalDet_eval_at_zero
#print axioms Vienna14.symbolicCriticalDet_eval_eq_zero

