module
public import Vienna14.ExecutableRatPolynomialOps
public import Vienna14.ReductionSpecialization
public import Vienna14.ReductionDet
public import Mathlib.Data.Finset.Max
@[expose] public section
namespace Vienna14
open MvPolynomial Polynomial

/-- Sum a finite set of rational polynomials by coefficient tables. -/
def ratPolyFinsetSum {ι : Type*} (s : Finset ι) (F : ι → ℚ[X]) : ℚ[X] :=
  rationalCoeffTrunc (s.sup (fun i => (F i).natDegree)+1) (fun j => ∑ i ∈ s, (F i).coeff j)

theorem ratPolyFinsetSum_eq {ι : Type*} (s : Finset ι) (F : ι → ℚ[X]) :
    ratPolyFinsetSum s F = ∑ i ∈ s, F i := by
  ext j
  rw [ratPolyFinsetSum,rationalCoeffTrunc_coeff,Polynomial.finsetSum_coeff]
  split
  · rfl
  · rename_i hj
    symm
    apply Finset.sum_eq_zero
    intro i hi
    exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (Finset.le_sup (f := fun i => (F i).natDegree) hi) (by omega))

def executableBoundedMonomial {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ℕ) (a : ι → Fin q) : ι →₀ ℕ :=
  ⟨Finset.univ.filter (fun i => (a i).val ≠ 0), fun i => (a i).val, fun i => by simp⟩

theorem executableBoundedMonomial_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ℕ) (a : ι → Fin q) : executableBoundedMonomial q a = boundedMonomial q a := by
  ext i
  rfl

theorem badCoordinate_nonempty {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ℕ) (a : ι →₀ ℕ) (h : ¬ ∀ i, a i < q) :
    ((Finset.univ : Finset ι).filter (fun i => q ≤ a i)).Nonempty := by
  rcases not_forall.mp h with ⟨i,hi⟩
  exact ⟨i,by simp [Nat.le_of_not_gt hi]⟩

def firstBadCoordinate {ι : Type*} [Fintype ι] [LinearOrder ι]
    (q : ℕ) (a : ι →₀ ℕ) (h : ¬ ∀ i, a i < q) : ι :=
  ((Finset.univ : Finset ι).filter (fun i => q ≤ a i)).min' (badCoordinate_nonempty q a h)

theorem firstBadCoordinate_spec {ι : Type*} [Fintype ι] [LinearOrder ι]
    (q : ℕ) (a : ι →₀ ℕ) (h : ¬ ∀ i, a i < q) : q ≤ a (firstBadCoordinate q a h) :=
  (Finset.mem_filter.mp (Finset.min'_mem ((Finset.univ : Finset ι).filter (fun i => q ≤ a i))
    (badCoordinate_nonempty q a h))).2

def executableExponent {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ℕ) : ι →₀ ℕ :=
  ⟨Finset.univ.filter (fun i => f i ≠ 0), f, fun i => by simp⟩

def executableExponentSub {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι →₀ ℕ) (i : ι) (q : ℕ) : ι →₀ ℕ :=
  executableExponent (fun j => a j - if i=j then q else 0)

def executableExponentAdd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι →₀ ℕ) : ι →₀ ℕ :=
  executableExponent (fun j => a j+b j)

theorem executableExponentSub_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ι →₀ ℕ) (i : ι) (q : ℕ) : executableExponentSub a i q = a - Finsupp.single i q := by
  ext j
  change a j - (if i=j then q else 0) = _
  rw [Finsupp.tsub_apply,Finsupp.single_apply]

theorem executableExponentAdd_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a b : ι →₀ ℕ) : executableExponentAdd a b = a+b := by
  ext j
  rfl

/-- Sparse exterior coefficient table. Runtime recursion does not depend
on the noncomputable generic polynomial semiring instance. -/
structure RatMvTable (ι : Type*) where
  support : Finset (ι →₀ ℕ)
  coeff : (ι →₀ ℕ) → ℚ[X]

def RatMvTable.Agrees {ι : Type*} (f : RatMvTable ι) (P : MvPolynomial ι ℚ[X]) : Prop :=
  f.support = P.support ∧ ∀ u ∈ f.support, f.coeff u = P.coeff u

def RatMvTable.Bounded {ι : Type*} [Fintype ι] (f : RatMvTable ι) (q : ℕ) : Prop :=
  ∀ u ∈ f.support, exponentWeight u < q

theorem RatMvTable.bounded_of_agrees {ι : Type*} [Fintype ι]
    {f : RatMvTable ι} {P : MvPolynomial ι ℚ[X]} (h : f.Agrees P)
    (hp : P.totalDegree < q) : f.Bounded q := by
  intro u hu
  have hu' := (le_totalDegree (h.1 ▸ hu)).trans_lt hp
  rw [Finsupp.sum_fintype _ _ (by simp)] at hu'
  exact hu'

/-- Actual executable monomial-reduction coordinate. The first bad
coordinate is determined by the supplied finite order; the exponent
weight proof is erased at evaluation. -/
def executableReductionCoordinate {ι : Type*} [Fintype ι] [LinearOrder ι]
    (q : ℕ) (g : ι → RatMvTable ι) (hg : ∀ i, (g i).Bounded q)
    (a : ι →₀ ℕ) (b : ι → Fin q) : ℚ[X] :=
  if h : ∀ i, a i < q then
    if a = executableBoundedMonomial q b then ratPolyConst 1 else ratPolyZero
  else
    let i := firstBadCoordinate q a h
    let s := executableExponentSub a i q
    ratPolyFinsetSum (g i).support.attach (fun u =>
      ratPolyMul ((g i).coeff u.1) (executableReductionCoordinate q g hg (executableExponentAdd s u.1) b))
termination_by exponentWeight a
decreasing_by
  change exponentWeight (executableExponentAdd s u.1) < exponentWeight a
  rw [executableExponentAdd_eq]
  have hs := (exponentSplit q a i (firstBadCoordinate_spec q a h)).2
  have hu := hg i u.1 u.2
  rw [exponentWeight_add]
  have hs' : exponentWeight s + q = exponentWeight a := by
    unfold s
    rw [executableExponentSub_eq]
    exact hs
  omega

theorem executableReductionCoordinate_eq {ι : Type*} [Fintype ι] [LinearOrder ι]
    (q : ℕ) (g : ι → RatMvTable ι) (hg : ∀ i, (g i).Bounded q)
    (G : ι → MvPolynomial ι ℚ[X]) (hG : ∀ i, (G i).totalDegree < q)
    (hgg : ∀ i, (g i).Agrees (G i))
    (a : ι →₀ ℕ) (b : ι → Fin q) :
    executableReductionCoordinate q g hg a b = reductionCoordinates q G hG a b := by
  classical
  apply (measure exponentWeight).wf.induction a
  intro a ih
  by_cases h : ∀ i, a i < q
  · rw [executableReductionCoordinate.eq_def,dite_eq_left h,executableBoundedMonomial_eq]
    rw [reductionCoordinates.eq_def q G hG a,dite_eq_left h]
    let f : ι → Fin q := fun i => ⟨a i,h i⟩
    have ht : a = boundedMonomial q f := by ext i; rfl
    have hh : a = boundedMonomial q b ↔ f = b := by
      rw [ht]
      constructor
      · intro H
        funext i
        apply Fin.ext
        exact congrArg (fun z : ι →₀ ℕ => z i) H
      · rintro rfl
        rfl
    have H : (if a = boundedMonomial q b then ratPolyConst 1 else ratPolyZero) =
        (if f = b then 1 else 0) := by
      by_cases he : f=b
      · simp [hh.mpr he,he]
      · simp [hh.not.mpr he,he]
    simpa only [eq_comm] using H
  · rw [executableReductionCoordinate.eq_def,dite_eq_right h]
    simp only [executableExponentAdd_eq,executableExponentSub_eq]
    let i := firstBadCoordinate q a h
    let s := a - Finsupp.single i q
    have hsp := exponentSplit q a i (firstBadCoordinate_spec q a h)
    have hcalc : a = Finsupp.single i q + s := hsp.1.symm
    have hs : exponentWeight s + q = exponentWeight a := hsp.2
    change ratPolyFinsetSum (g i).support.attach (fun u =>
      ratPolyMul ((g i).coeff u.1) (executableReductionCoordinate q g hg (s+u.1) b)) = _
    rw [ratPolyFinsetSum_eq,reductionCoordinates_replace q G hG a i s hcalc]
    rw [← (hgg i).1,← Finset.sum_attach (g i).support
      (fun u => (G i).coeff u * reductionCoordinates q G hG (s+u) b)]
    apply Finset.sum_congr rfl
    intro u _
    rw [ratPolyMul_eq,(hgg i).2 u.1 u.2,ih (s+u.1)]
    change exponentWeight (s+u.1) < exponentWeight a
    rw [exponentWeight_add]
    have hu := hg i u.1 u.2
    omega

def executableReductionMatrix {ι : Type*} [Fintype ι] [LinearOrder ι]
    (q : ℕ) (g : ι → RatMvTable ι) (hg : ∀ i, (g i).Bounded q)
    (W : RatMvTable ι) (a b : ι → Fin q) : ℚ[X] :=
  ratPolyFinsetSum W.support (fun u => ratPolyMul (W.coeff u)
    (executableReductionCoordinate q g hg (executableExponentAdd (executableBoundedMonomial q a) u) b))

theorem executableReductionMatrix_eq {ι : Type*} [Fintype ι] [LinearOrder ι]
    (q : ℕ) (g : ι → RatMvTable ι) (hg : ∀ i, (g i).Bounded q)
    (G : ι → MvPolynomial ι ℚ[X]) (hG : ∀ i, (G i).totalDegree < q)
    (hgg : ∀ i, (g i).Agrees (G i))
    (W : RatMvTable ι) (P : MvPolynomial ι ℚ[X]) (hW : W.Agrees P)
    (a b : ι → Fin q) :
    executableReductionMatrix q g hg W a b = reductionMatrix q G hG P a b := by
  unfold executableReductionMatrix reductionMatrix
  rw [ratPolyFinsetSum_eq]
  rw [← hW.1]
  apply Finset.sum_congr rfl
  intro u hu
  rw [ratPolyMul_eq,hW.2 u hu,executableExponentAdd_eq,executableBoundedMonomial_eq,executableReductionCoordinate_eq q g hg G hG hgg]

#print axioms executableReductionCoordinate_eq
#print axioms executableReductionMatrix_eq
end Vienna14
