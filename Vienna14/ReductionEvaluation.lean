module
public import Vienna14.ReductionCoordinates

@[expose] public section
noncomputable section
namespace Vienna14
open MvPolynomial
open scoped BigOperators

def exponentValue {ι S : Type*} [CommRing S] (x : ι → S) (a : ι →₀ ℕ) : S :=
  MvPolynomial.eval x (monomial a 1)

theorem exponentValue_add {ι S : Type*} [CommRing S] (x : ι → S) (a b : ι →₀ ℕ) :
    exponentValue x (a + b) = exponentValue x a * exponentValue x b := by
  rw [exponentValue,exponentValue,exponentValue, ← map_mul,monomial_mul_monomial,mul_one]

theorem exponentValue_single {ι S : Type*} [CommRing S] (x : ι → S) (i : ι) (q : ℕ) :
    exponentValue x (Finsupp.single i q) = x i ^ q := by
  rw [exponentValue, ← X_pow_eq_monomial, map_pow,eval_X]

theorem eval₂_expansion {ι R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (x : ι → S) (p : MvPolynomial ι R) :
    eval₂ f x p = ∑ a ∈ p.support, f (p.coeff a) * exponentValue x a := by
  classical
  conv_lhs => rw [p.as_sum]
  change (eval₂Hom f x) _ = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro a ha
  change eval₂ f x (monomial a (p.coeff a)) = _
  rw [exponentValue, eval₂_monomial,eval_monomial,one_mul]

/-- At any solution of the pure-power relations, the reduced coordinate
vector preserves the evaluated value of the original monomial. -/
theorem reductionCoordinates_evaluate {ι R S : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [CommRing S] (q : ℕ) (g : ι → MvPolynomial ι R)
    (hg : ∀ i, (g i).totalDegree < q) (f : R →+* S) (x : ι → S)
    (hx : ∀ i, x i ^ q = eval₂ f x (g i)) (a : ι →₀ ℕ) :
    (∑ b : ι → Fin q, f (reductionCoordinates q g hg a b) *
      exponentValue x (boundedMonomial q b)) = exponentValue x a := by
  classical
  apply (measure exponentWeight).wf.induction a
  intro a ih
  by_cases h : ∀ i, a i < q
  · simp only [reductionCoordinates.eq_def q g hg a, dite_eq_left h, apply_ite f, map_one, map_zero,
      ite_mul, one_mul,zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    apply congrArg (exponentValue x)
    ext i
    rfl
  · let hb : ∃ i, q ≤ a i := by simpa only [not_forall,not_lt] using h
    let i := hb.choose
    let s := a - Finsupp.single i q
    have he := exponentSplit q a i hb.choose_spec
    conv_rhs => rw [← he.1, exponentValue_add, exponentValue_single, hx,
      eval₂_expansion, Finset.sum_mul]
    simp only [reductionCoordinates.eq_def q g hg a,dite_eq_right h]
    change (∑ b : ι → Fin q, f (∑ u ∈ (g i).support.attach,
        (g i).coeff u.1 * reductionCoordinates q g hg (s+u.1) b) *
        exponentValue x (boundedMonomial q b)) =
      (∑ u ∈ (g i).support, f ((g i).coeff u) * exponentValue x u * exponentValue x s)
    simp_rw [map_sum, Finset.sum_mul, map_mul, mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    rw [← Finset.sum_attach (g i).support]
    apply Finset.sum_congr rfl
    intro u hu
    congr 1
    have hs : exponentWeight s + q = exponentWeight a := he.2
    have hu' := (le_totalDegree u.2).trans_lt (hg i)
    rw [Finsupp.sum_fintype _ _ (by simp)] at hu'
    change exponentWeight u.1 < q at hu'
    rw [ih (s+u.1) (by change exponentWeight (s + u.1) < exponentWeight a
                       rw [exponentWeight_add]; omega)]
    rw [exponentValue_add, mul_comm]

end Vienna14
#print axioms Vienna14.reductionCoordinates_evaluate

