module
public import Vienna14.OuterHeightPolynomial
public import Mathlib.Algebra.Polynomial.Roots
@[expose] public section
noncomputable section
namespace Vienna14
open MvPolynomial
open scoped BigOperators
def outerCriticalRealRelations {κ : Type*} (H : MvPolynomial κ ℝ)
    (d : ℕ) (U : ℝ) (i : κ) : MvPolynomial κ ℝ :=
  1 + C (U/(d:ℝ)) * pderiv i H

theorem outerCriticalRealRelations_degree {κ : Type*} [Fintype κ] (H : MvPolynomial κ ℝ)
    (d : ℕ) (hd : H.totalDegree < d-1) (U : ℝ) (i : κ) :
    (outerCriticalRealRelations H d U i).totalDegree < d-1 := by
  unfold outerCriticalRealRelations
  apply (totalDegree_add _ _).trans_lt
  rw [max_lt_iff,totalDegree_one]
  refine ⟨by omega, (totalDegree_mul _ _).trans_lt ?_⟩
  rw [totalDegree_C,zero_add]
  exact (totalDegree_pderiv_le H i).trans_lt hd

def outerCriticalCoordinatePolynomial {κ : Type*} [Fintype κ] [DecidableEq κ]
    (H : MvPolynomial κ ℝ) (d : ℕ) (hd : H.totalDegree < d-1) (U : ℝ) (i : κ) :
    Polynomial ℝ :=
  (reductionMatrix (d-1) (outerCriticalRealRelations H d U)
    (outerCriticalRealRelations_degree H d hd U) (X i)).charpoly

def criticalCoordinateGrid {κ : Type*} [Fintype κ] [DecidableEq κ]
    (H : MvPolynomial κ ℝ) (d : ℕ) (hd : H.totalDegree < d-1) (U : ℝ) :
    Set (κ → ℝ) :=
  Set.univ.pi (fun i => ((outerCriticalCoordinatePolynomial H d hd U i).roots.toFinset : Set ℝ))

theorem criticalCoordinateGrid_finite {κ : Type*} [Fintype κ] [DecidableEq κ]
    (H : MvPolynomial κ ℝ) (d : ℕ) (hd : H.totalDegree < d-1) (U : ℝ) :
    (criticalCoordinateGrid H d hd U).Finite :=
  Set.Finite.pi (fun _ => Finset.finite_toSet _)

theorem outer_max_mem_criticalCoordinateGrid {κ : Type*} [Fintype κ] [DecidableEq κ]
    (H : MvPolynomial κ ℝ) (d : ℕ) (hd : H.totalDegree < d-1)
    (U : ℝ) (hU : U ≠ 0) (a : κ → ℝ)
    (hm : IsLocalMax (fun x => eval x (outerObjective H d U)) a) :
    a ∈ criticalCoordinateGrid H d hd U := by
  classical
  intro i hi
  have hmono : (outerCriticalCoordinatePolynomial H d hd U i).Monic := Matrix.charpoly_monic _
  change a i ∈ ((outerCriticalCoordinatePolynomial H d hd U i).roots.toFinset : Set ℝ)
  rw [Finset.mem_coe,Multiset.mem_toFinset, Polynomial.mem_roots hmono.ne_zero]
  have hrel (j : κ) : a j^(d-1) = eval₂ (RingHom.id ℝ) a (outerCriticalRealRelations H d U j) := by
    simpa [outerCriticalRealRelations, ← eval₂_id] using outer_max_critical H d (by omega) U hU a hm j
  have he := reductionMatrix_eval_charpoly_zero (d-1) (by omega) _ (outerCriticalRealRelations_degree H d hd U)
    (RingHom.id ℝ) a hrel (X i)
  simpa [outerCriticalCoordinatePolynomial, Polynomial.eval₂_id,Polynomial.IsRoot] using he

theorem outerPerturbation_bound {κ : Type*} [Fintype κ]
    (d : ℕ) (a : κ → ℝ) (ha : ∀ i, |a i| ≤ 1) :
    |eval a (outerPerturbation d)| ≤ (Fintype.card κ : ℝ) * ((d:ℝ)+1) := by
  simp only [outerPerturbation,map_sum,map_sub,map_pow,map_mul,eval_X,eval_C]
  calc
    _ ≤ ∑ i, |a i^d - (d:ℝ)*a i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : κ, ((d:ℝ)+1) := by
      apply Finset.sum_le_sum
      intro i hi
      refine (abs_sub _ _).trans ?_
      rw [abs_pow,abs_mul,abs_of_nonneg (Nat.cast_nonneg d : (0:ℝ) ≤ d)]
      have hn : |a i|^d ≤ 1 := pow_le_one₀ (abs_nonneg _) (ha i)
      have hm : (d:ℝ)*|a i| ≤ d := mul_le_of_le_one_right (Nat.cast_nonneg _) (ha i)
      linarith
    _ = _ := by simp [mul_add]

theorem heightRoot_uniform_positive_bound (A : Polynomial (Polynomial ℝ)) (hA : A ≠ 0) :
    ∃ η : ℝ, 0 < η ∧ ∀ t > 0, A.leadingCoeff.eval t = 0 → η ≤ t := by
  let R := {t : ℝ | 0 < t ∧ A.leadingCoeff.eval t = 0}
  have hf : R.Finite := by
    apply (Finset.finite_toSet A.leadingCoeff.roots.toFinset).subset
    intro t ht
    exact Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots (Polynomial.leadingCoeff_ne_zero.mpr hA)).mpr ht.2)
  by_cases hn : R.Nonempty
  · obtain ⟨η,hmin⟩ := hf.exists_minimal hn
    refine ⟨η,hmin.1.1,fun t ht hz => ?_⟩
    by_contra! hlt
    exact (not_le_of_gt hlt) (hmin.le_of_le ⟨ht,hz⟩ hlt.le)
  · refine ⟨1,zero_lt_one,fun t ht hz => ?_⟩
    exact (hn ⟨t,ht,hz⟩).elim

end Vienna14
#print axioms Vienna14.outer_max_mem_criticalCoordinateGrid
#print axioms Vienna14.heightRoot_uniform_positive_bound

