module
public import Vienna14.ReductionDegree
public import Vienna14.NestedErrorCoefficientDegree
@[expose] public section
noncomputable section
namespace Vienna14
open MvPolynomial Polynomial
open scoped BigOperators
set_option maxHeartbeats 600000

def nestedCoeffBound {σ R : Type*} [CommRing R] (P : Polynomial (MvPolynomial σ R)) (d : ℕ) : Prop :=
  ∀ u, (P.coeff u).totalDegree ≤ d

theorem nestedCoeffBound_zero {σ R : Type*} [CommRing R] (D : ℕ) :
    nestedCoeffBound (0 : Polynomial (MvPolynomial σ R)) D := by intro i; simp

theorem nestedCoeffBound_C {σ R : Type*} [CommRing R] (P : MvPolynomial σ R) (D : ℕ)
    (h : P.totalDegree ≤ D) : nestedCoeffBound (Polynomial.C P) D := by
  intro i
  rw [Polynomial.coeff_C]
  split <;> simp_all

theorem nestedCoeffBound_nat {σ R : Type*} [CommRing R] (n D : ℕ) :
    nestedCoeffBound (n : Polynomial (MvPolynomial σ R)) D := by
  rw [show (n : Polynomial (MvPolynomial σ R)) = Polynomial.C (MvPolynomial.C (n:R)) by simp]
  exact nestedCoeffBound_C _ _ (by rw [totalDegree_C]; omega)

theorem nestedCoeffBound_int {σ R : Type*} [CommRing R] (n : ℤ) (D : ℕ) :
    nestedCoeffBound (n : Polynomial (MvPolynomial σ R)) D := by
  rw [show (n : Polynomial (MvPolynomial σ R)) = Polynomial.C (MvPolynomial.C (n:R)) by simp]
  exact nestedCoeffBound_C _ _ (by rw [totalDegree_C]; omega)

theorem nestedCoeffBound_mul {σ R : Type*} [CommRing R]
    {P Q : Polynomial (MvPolynomial σ R)} {d e : ℕ}
    (hp : nestedCoeffBound P d) (hq : nestedCoeffBound Q e) :
    nestedCoeffBound (P*Q) (d+e) := by
  intro i
  rw [Polynomial.coeff_mul]
  exact totalDegree_finsetSum_le (fun j _ =>
    (totalDegree_mul _ _).trans (Nat.add_le_add (hp j.1) (hq j.2)))

theorem nestedCoeffBound_sum {σ R ι : Type*} [CommRing R] (s : Finset ι)
    (P : ι → Polynomial (MvPolynomial σ R)) (D : ℕ)
    (h : ∀ i ∈ s, nestedCoeffBound (P i) D) : nestedCoeffBound (∑ i ∈ s, P i) D := by
  intro j
  rw [Polynomial.finsetSum_coeff]
  exact totalDegree_finsetSum_le (fun i hi => h i hi j)

theorem nestedCoeffBound_prod {σ R ι : Type*} [CommRing R] (s : Finset ι)
    (P : ι → Polynomial (MvPolynomial σ R)) (D : ℕ)
    (h : ∀ i ∈ s, nestedCoeffBound (P i) D) : nestedCoeffBound (∏ i ∈ s, P i) (s.card*D) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (nestedCoeffBound_nat (σ := σ) (R := R) 1 0)
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.card_insert_of_notMem hi,Nat.add_mul,one_mul,Nat.add_comm]
    exact nestedCoeffBound_mul (h i (Finset.mem_insert_self _ _))
      (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))

/-- Degree of every coordinate grows by at most one per exponent-weight
decrease when all relation coefficients are affine in the exterior variable. -/
theorem reductionCoordinates_nestedCoeffBound {ι σ R : Type*} [Fintype ι] [CommRing R]
    (q : ℕ) (g : ι → MvPolynomial ι (Polynomial (MvPolynomial σ R)))
    (hg : ∀ i, (g i).totalDegree < q)
    (D : ℕ) (hD : ∀ i u, nestedCoeffBound ((g i).coeff u) D)
    (a : ι →₀ ℕ) (b : ι → Fin q) :
    nestedCoeffBound (reductionCoordinates q g hg a b) (exponentWeight a * D) := by
  classical
  apply (measure exponentWeight).wf.induction a
  intro a ih
  by_cases h : ∀ i, a i < q
  · rw [reductionCoordinates.eq_def q g hg a,dite_eq_left h]
    split
    · simpa only [Nat.cast_one] using (nestedCoeffBound_nat (σ := σ) (R := R) 1 (exponentWeight a * D))
    · exact nestedCoeffBound_zero _
  · let hb : ∃ i, q ≤ a i := by simpa only [not_forall,not_lt] using h
    let i := hb.choose
    let s := a - Finsupp.single i q
    have he := exponentSplit q a i hb.choose_spec
    rw [reductionCoordinates.eq_def q g hg a,dite_eq_right h]
    change nestedCoeffBound (∑ u ∈ (g i).support.attach,
      (g i).coeff u.1 * reductionCoordinates q g hg (s + u.1) b) (exponentWeight a * D)
    apply nestedCoeffBound_sum
    intro u hu
    have hs : exponentWeight s + q = exponentWeight a := he.2
    have hu' := (le_totalDegree u.2).trans_lt (hg i)
    rw [Finsupp.sum_fintype _ _ (by simp)] at hu'
    change exponentWeight u.1 < q at hu'
    have hl : exponentWeight (s + u.1) < exponentWeight a := by
      rw [exponentWeight_add]
      omega
    have hbound := nestedCoeffBound_mul (hD i u.1) (ih (s+u.1) hl)
    intro j
    apply (hbound j).trans
    rw [add_comm, ← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ hl

theorem reductionMatrix_nestedCoeffBound {ι σ R : Type*} [Fintype ι] [CommRing R]
    (q : ℕ) (g : ι → MvPolynomial ι (Polynomial (MvPolynomial σ R)))
    (hg : ∀ i, (g i).totalDegree < q)
    (D E : ℕ) (hD : ∀ i u, nestedCoeffBound ((g i).coeff u) D)
    (W : MvPolynomial ι (Polynomial (MvPolynomial σ R))) (hE : ∀ u, nestedCoeffBound (W.coeff u) E)
    (a b : ι → Fin q) :
    nestedCoeffBound (reductionMatrix q g hg W a b)
      (E + (Fintype.card ι * (q-1) + W.totalDegree) * D) := by
  classical
  apply nestedCoeffBound_sum
  intro u hu j
  have h := nestedCoeffBound_mul (hE u) (reductionCoordinates_nestedCoeffBound q g hg D hD (boundedMonomial q a+u) b)
  apply (h j).trans
  apply Nat.add_le_add_left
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

theorem determinant_nestedCoeffBound_le {ι σ R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] (M : Matrix ι ι (Polynomial (MvPolynomial σ R))) (D : ℕ)
    (hD : ∀ i j, nestedCoeffBound (M i j) D) :
    nestedCoeffBound M.det (Fintype.card ι * D) := by
  classical
  rw [Matrix.det_apply']
  apply nestedCoeffBound_sum
  intro π hπ j
  have h := nestedCoeffBound_mul (nestedCoeffBound_int (Equiv.Perm.sign π) 0)
    (nestedCoeffBound_prod Finset.univ (fun i => M (π i) i) D (fun i _ => hD _ _))
  simpa using h j

#print axioms determinant_nestedCoeffBound_le
end Vienna14
