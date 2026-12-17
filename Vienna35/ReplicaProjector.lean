module
public import Vienna35.HaarOverlap

@[expose] public section
namespace Vienna35
noncomputable section
open scoped BigOperators Classical
open MeasureTheory Set Metric

variable {X I : Type*} [Fintype X] [Fintype I] [DecidableEq I]

def replicaProjector : Matrix (I → X) (I → X) ℂ :=
  fun x y => (Fintype.card (Equiv.Perm I) : ℂ)⁻¹ *
     ∑ p : Equiv.Perm I, if y = x ∘ p then 1 else 0

theorem replicaProjector_symmetric : ReplicaSymmetric (replicaProjector (X := X) (I := I)) := by
  intro p q x y
  have hr (u : Equiv.Perm I) : y ∘ q = (x ∘ p) ∘ u ↔ y = x ∘ (p * u * q⁻¹) := by
    constructor
    · intro h
      funext i
      have hh := congrFun h (q⁻¹ i)
      simpa [Function.comp_def, Equiv.Perm.mul_apply] using hh
    · intro h
      funext i
      have hh := congrFun h (q i)
      simpa [Function.comp_def, Equiv.Perm.mul_apply] using hh
  simp only [replicaProjector, hr]
  congr 1
  exact Equiv.sum_comp ((Equiv.mulLeft p).trans (Equiv.mulRight q⁻¹))
    (fun u => if y = x ∘ u then (1 : ℂ) else 0)

theorem replicaProjector_apply_pure (u : X → ℂ) (x : I → X) :
    (replicaProjector (X := X) (I := I)).mulVec (fun y => ∏ i, u (y i)) x =
      ∏ i, u (x i) := by
  have hp (p : Equiv.Perm I) : (∏ i, u ((x ∘ p) i)) = ∏ i, u (x i) :=
    Equiv.prod_comp p (fun i => u (x i))
  simp only [Matrix.mulVec, dotProduct, replicaProjector, mul_assoc, Finset.sum_mul,
    ← Finset.mul_sum, ite_mul, zero_mul, one_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true, hp, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, ← mul_assoc]
  have hc : (Fintype.card (Equiv.Perm I) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [inv_mul_cancel₀ hc, one_mul]

theorem diagonal_replicaProjector (u : EuclideanSpace ℂ X) :
    matrixExpectation (replicaProjector (X := X) (I := I)) (fun x => ∏ i, u (x i)) =
      ((‖u‖ ^ (2 * Fintype.card I) : ℝ) : ℂ) := by
  simp only [matrixExpectation, replicaProjector_apply_pure,
    star_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun (_ : I) (j : X) => star (u j) * u j)]
  have hu : (∑ j : X, star (u j) * u j) = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
    rw [EuclideanSpace.norm_sq_eq]
    push_cast
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_comm, ← Complex.ofReal_pow]
    exact (Complex.mul_conj _).trans (congrArg Complex.ofReal (Complex.sq_norm _).symm)
  simp only [hu, Finset.prod_const, Finset.card_univ, ← Complex.ofReal_pow, ← pow_mul]

#print axioms Vienna35.diagonal_replicaProjector
#print axioms Vienna35.replicaProjector_symmetric
end
end Vienna35
