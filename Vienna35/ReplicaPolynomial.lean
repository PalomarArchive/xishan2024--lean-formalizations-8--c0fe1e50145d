module
public import Vienna35.ConjugatePolynomial
public import Vienna35.HaarMomentStructure

@[expose] public section
namespace Vienna35
noncomputable section
open scoped BigOperators Classical

variable {X I : Type*} [Fintype X] [Fintype I] [DecidableEq I]

def replicaExponent (x y : I → X) : (X ⊕ X) →₀ ℕ :=
  ∑ i, (Finsupp.single (Sum.inl (y i)) 1 + Finsupp.single (Sum.inr (x i)) 1)

theorem replicaExponent_left (x y : I → X) (a : X) :
    replicaExponent x y (Sum.inl a) = Fintype.card {i // y i = a} := by
  simp [replicaExponent, Finsupp.sum_apply, Finsupp.single_apply, Fintype.card_subtype]

theorem replicaExponent_right (x y : I → X) (a : X) :
    replicaExponent x y (Sum.inr a) = Fintype.card {i // x i = a} := by
  simp [replicaExponent, Finsupp.sum_apply, Finsupp.single_apply, Fintype.card_subtype]

/-- Matrix with coefficients invariant under independent replica permutations. -/
def ReplicaSymmetric (M : Matrix (I → X) (I → X) ℂ) : Prop :=
  ∀ p q : Equiv.Perm I, ∀ x y, M (x ∘ p) (y ∘ q) = M x y

theorem replicaSymmetric_eq_of_exponent {M : Matrix (I → X) (I → X) ℂ}
    (hM : ReplicaSymmetric M) {x y x' y' : I → X}
    (h : replicaExponent x y = replicaExponent x' y') : M x y = M x' y' := by
  let e (a : X) : {i // x i = a} ≃ {i // x' i = a} :=
    Fintype.equivOfCardEq (by
      rw [← replicaExponent_right x y, ← replicaExponent_right x' y', h])
  let f (a : X) : {i // y i = a} ≃ {i // y' i = a} :=
    Fintype.equivOfCardEq (by
      rw [← replicaExponent_left x y, ← replicaExponent_left x' y', h])
  have hx : x' ∘ Equiv.ofFiberEquiv e = x := funext (Equiv.ofFiberEquiv_map e)
  have hy : y' ∘ Equiv.ofFiberEquiv f = y := funext (Equiv.ofFiberEquiv_map f)
  simpa [hx, hy] using hM (Equiv.ofFiberEquiv e) (Equiv.ofFiberEquiv f) x' y'

/-- The bivariate polynomial whose conjugate-slice evaluation is the
quadratic expectation on a pure tensor power. -/
def replicaPolynomial (M : Matrix (I → X) (I → X) ℂ) : PairedPolynomial X :=
  ∑ x, ∑ y, MvPolynomial.monomial (replicaExponent x y) (M x y)

theorem eval_replicaPolynomial (M : Matrix (I → X) (I → X) ℂ) (v : X → ℂ) :
    MvPolynomial.eval (Sum.elim v (fun a => star (v a))) (replicaPolynomial M) =
      matrixExpectation M (fun x => ∏ i, v (x i)) := by
  simp only [replicaPolynomial, map_sum, matrixExpectation, Matrix.mulVec, dotProduct,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  rw [replicaExponent, MvPolynomial.monomial_sum_index]
  have hm (a b : X) :
      (MvPolynomial.monomial (Finsupp.single (Sum.inl a) 1 +
         Finsupp.single (Sum.inr b) 1) 1 : PairedPolynomial X) =
      MvPolynomial.X (Sum.inl a) * MvPolynomial.X (Sum.inr b) := by
    change _ = MvPolynomial.monomial _ 1 * MvPolynomial.monomial _ 1
    rw [MvPolynomial.monomial_mul_monomial, mul_one]
  simp only [hm, map_mul, map_prod, MvPolynomial.eval_C, MvPolynomial.eval_X,
    Sum.elim_inl, Sum.elim_inr, star_prod, Finset.prod_mul_distrib]
  ring

theorem replicaPolynomial_injective_on_symmetric {M : Matrix (I → X) (I → X) ℂ}
    (hM : ReplicaSymmetric M) (h : replicaPolynomial M = 0) : M = 0 := by
  ext x y
  let k := replicaExponent x y
  have hk (x' y' : I → X) (hxy : replicaExponent x' y' = k) : M x' y' = M x y :=
    replicaSymmetric_eq_of_exponent hM hxy
  have hcoeff := congrArg (fun p : PairedPolynomial X => p.coeff k) h
  simp only [replicaPolynomial, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
    AddMonoidAlgebra.coeff_zero] at hcoeff
  have he : (∑ x' : I → X, ∑ y' : I → X, if replicaExponent x' y' = k then M x' y' else 0) =
      ∑ x' : I → X, ∑ y' : I → X, if replicaExponent x' y' = k then M x y else 0 := by
    apply Finset.sum_congr rfl
    intro x' _
    apply Finset.sum_congr rfl
    intro y' _
    split <;> simp_all only [hk]
  rw [he] at hcoeff
  let b (x' y' : I → X) : ℂ := if replicaExponent x' y' = k then 1 else 0
  have hf : (∑ x', ∑ y', b x' y') * M x y = 0 := by
    simp only [Finset.sum_mul, b, ite_mul, one_mul, zero_mul]
    exact hcoeff
  have hpos : 0 < (∑ x', ∑ y', (b x' y').re) := by
    have hnon (x' y' : I → X) : 0 ≤ (b x' y').re := by
      dsimp [b]; split <;> simp
    have h1 : (b x y).re = 1 := by simp [b, k]
    have hy : 1 ≤ ∑ y', (b x y').re := h1 ▸ Finset.single_le_sum (fun j _ => hnon x j)
      (Finset.mem_univ y)
    exact lt_of_lt_of_le zero_lt_one (hy.trans (Finset.single_le_sum
      (fun j _ => Finset.sum_nonneg (fun l _ => hnon j l)) (Finset.mem_univ x)))
  have hnz : (∑ x', ∑ y', b x' y') ≠ 0 := by
    intro hh
    have hj := congrArg Complex.re hh
    simp only [Complex.re_sum, Complex.zero_re] at hj
    linarith
  change M x y = 0
  exact (mul_eq_zero.mp hf).resolve_left hnz

theorem replicaSymmetric_zero_of_all_diagonals {M : Matrix (I → X) (I → X) ℂ}
    (hM : ReplicaSymmetric M)
    (h : ∀ v : X → ℂ, matrixExpectation M (fun x => ∏ i, v (x i)) = 0) :
    M = 0 :=
  replicaPolynomial_injective_on_symmetric hM
    (polynomial_zero_of_conjugate_slice _ (fun v => (eval_replicaPolynomial M v).trans (h v)))

#print axioms Vienna35.replicaSymmetric_zero_of_all_diagonals
end
end Vienna35
