module
public import Vienna14.CriticalDet
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section
noncomputable section
namespace Vienna14
open MvPolynomial
open scoped BigOperators

def purePowerIdeal {ι : Type*} (q : ℕ) (g : ι → MvPolynomial ι ℝ) :
    Ideal (MvPolynomial ι ℝ) := Ideal.span (Set.range fun i : ι => X i ^ q - g i)

abbrev PurePowerQuotient {ι : Type*} (q : ℕ) (g : ι → MvPolynomial ι ℝ) :=
  MvPolynomial ι ℝ ⧸ purePowerIdeal q g

def boundedMonomial {ι : Type*} [Finite ι] (q : ℕ) (a : ι → Fin q) : ι →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i => (a i).val)

private theorem boundedMonomial_apply {ι : Type*} [Finite ι] {q : ℕ} (a : ι → Fin q) (i : ι) :
    boundedMonomial q a i = (a i).val := rfl

private theorem quotient_monomial_scalar {ι : Type*} (I : Ideal (MvPolynomial ι ℝ))
    (m : ι →₀ ℕ) (r : ℝ) :
    Ideal.Quotient.mk I (monomial m r) = r • Ideal.Quotient.mk I (monomial m (1 : ℝ)) := by
  change (Ideal.Quotient.mkₐ ℝ I) (monomial m r) =
    r • (Ideal.Quotient.mkₐ ℝ I) (monomial m 1)
  rw [← map_smul]
  congr 1
  rw [Algebra.smul_def]
  change _ = C r * _
  rw [C_mul_monomial, mul_one]

/-- Degree-decreasing replacement proves the bounded monomials span.
This does not yet assert that they are independent. -/
theorem boundedMonomial_span_purePowerQuotient {ι : Type*} [Fintype ι] (q : ℕ)
    (g : ι → MvPolynomial ι ℝ) (hg : ∀ i, (g i).totalDegree < q) :
    Submodule.span ℝ (Set.range fun a : ι → Fin q =>
      (Ideal.Quotient.mk (purePowerIdeal q g)) (monomial (boundedMonomial q a) (1 : ℝ))) = ⊤ := by
  classical
  let I := purePowerIdeal q g
  let Q := Ideal.Quotient.mk I
  let V := Submodule.span ℝ (Set.range fun a : ι → Fin q =>
    Q (monomial (boundedMonomial q a) (1 : ℝ)))
  let deg (m : ι →₀ ℕ) := ∑ i, m i
  have hmono (m : ι →₀ ℕ) : Q (monomial m 1) ∈ V := by
    induction m using (measure deg).wf.induction with
    | h m ih =>
      by_cases hm : ∀ i, m i < q
      · let a (i : ι) : Fin q := ⟨m i,hm i⟩
        have he : boundedMonomial q a = m := by ext i; exact boundedMonomial_apply a i
        exact Submodule.subset_span ⟨a, congrArg (fun z => Q (monomial z 1)) he⟩
      · push Not at hm
        obtain ⟨i,hi⟩ := hm
        let s := m - Finsupp.single i q
        have hsplit : Finsupp.single i q + s = m := by
          ext j
          by_cases hj : i = j
          · subst j
            simp [s, Nat.add_sub_of_le hi]
          · simp [s, Ne.symm hj]
        have hsum : q + deg s = deg m := by
          rw [← hsplit]
          simp [deg, Finsupp.single_apply, Finset.sum_add_distrib]
        have hr : Q (X i ^ q) = Q (g i) := by
          apply sub_eq_zero.mp
          rw [← map_sub]
          exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i,rfl⟩)
        have hrewrite : Q (monomial m 1) = Q (monomial s 1 * g i) := by
          have hpoly : (X i : MvPolynomial ι ℝ)^q * monomial s 1 = monomial m 1 := by
            rw [X_pow_eq_monomial, monomial_mul_monomial, hsplit, one_mul]
          rw [← hpoly, map_mul, hr, map_mul, mul_comm]
        rw [hrewrite]
        have hs' := congrArg (fun z => Q (monomial s 1 * z)) (g i).as_sum
        change Q (monomial s 1 * g i) = Q (monomial s 1 *
          ∑ u ∈ (g i).support, monomial u ((g i).coeff u)) at hs'
        rw [hs', Finset.mul_sum, map_sum]
        apply Submodule.sum_mem V
        intro u hu
        rw [monomial_mul_monomial, one_mul, quotient_monomial_scalar]
        refine Submodule.smul_mem V _ (ih (s+u) ?_)
        change deg (s+u) < deg m
        have he : deg (s+u) = deg s + deg u := by simp [deg, Finset.sum_add_distrib]
        have hu' := (le_totalDegree hu).trans_lt (hg i)
        rw [Finsupp.sum_fintype _ _ (by simp)] at hu'
        change deg u < q at hu'
        omega
  rw [eq_top_iff]
  intro x _
  obtain ⟨P,rfl⟩ := Ideal.Quotient.mk_surjective x
  change Q P ∈ V
  rw [P.as_sum, map_sum]
  exact Submodule.sum_mem V (fun u _ => by
    rw [quotient_monomial_scalar]
    exact Submodule.smul_mem V _ (hmono u))

theorem finiteDimensional_purePowerQuotient {ι : Type*} [Fintype ι]
    (q : ℕ) (g : ι → MvPolynomial ι ℝ) (hg : ∀ i, (g i).totalDegree < q) :
    FiniteDimensional ℝ (PurePowerQuotient q g) := by
  classical
  apply Module.Finite.of_fg_top
  rw [← boundedMonomial_span_purePowerQuotient q g hg]
  exact Submodule.fg_span (Set.finite_range _)


theorem totalDegree_pderiv_le {ι : Type*} [Fintype ι] (P : MvPolynomial ι ℝ) (i : ι) :
    (pderiv i P).totalDegree ≤ P.totalDegree := by
  classical
  rw [show pderiv i P = ∑ u ∈ P.support, pderiv i (monomial u (P.coeff u)) by
    rw [← map_sum, support_sum_monomial_coeff]]
  apply totalDegree_finsetSum_le
  intro u hu
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans ?_
  have he := le_totalDegree hu
  rw [Finsupp.sum_fintype _ _ (by simp)] at he ⊢
  refine le_trans ?_ he
  exact Finset.sum_le_sum (fun j _ => Nat.sub_le _ _)

theorem finiteDimensional_criticalAlgebra {ι : Type*} [Fintype ι]
    (P : MvPolynomial ι ℝ) (t : ℝ) (hP : P.totalDegree ≤ 4) :
    FiniteDimensional ℝ (CriticalAlgebra P t) := by
  classical
  have he : criticalIdeal P t =
      purePowerIdeal 5 (fun i => C (-(t/6)) * pderiv i P) := by
    simp only [criticalIdeal, purePowerIdeal, map_neg, neg_mul, sub_neg_eq_add]
  change FiniteDimensional ℝ (MvPolynomial ι ℝ ⧸ criticalIdeal P t)
  rw [he]
  apply finiteDimensional_purePowerQuotient
  intro i
  exact (totalDegree_mul _ _).trans_lt (by
    rw [totalDegree_C, zero_add]
    exact ((totalDegree_pderiv_le P i).trans hP).trans_lt (by decide))

/-- For degree-four base objectives, no additional finite-dimensionality
assumption is needed for the determinant certificate. -/
theorem critical_det_zero_of_degree {ι : Type*} [Fintype ι]
    (P : MvPolynomial ι ℝ) (t : ℝ) (hP : P.totalDegree ≤ 4)
    (x : ι → ℝ)
    (h : ∀ i, x i^5 = -(t/6) * MvPolynomial.eval x (pderiv i P))
    (W : MvPolynomial ι ℝ) (hW : MvPolynomial.eval x W = 0) :
    (LinearMap.mulLeft ℝ ((Ideal.Quotient.mk (criticalIdeal P t)) W)).det = 0 := by
  letI := finiteDimensional_criticalAlgebra P t hP
  exact critical_det_zero P t x h W hW

end Vienna14
#print axioms Vienna14.boundedMonomial_span_purePowerQuotient
#print axioms Vienna14.finiteDimensional_purePowerQuotient

#print axioms Vienna14.critical_det_zero_of_degree

