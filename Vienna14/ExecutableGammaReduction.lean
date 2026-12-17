module
public import Vienna14.ExecutableGammaObjective
public import Mathlib.Data.Finsupp.Lex
public import Mathlib.Data.Finset.Sort
@[expose] public section
namespace Vienna14
open MvPolynomial Polynomial

/-- A finite sparse frame polynomial over a programmable coefficient
representation. Extra zero exponents are allowed. -/
structure GammaFrameTable (ι C : Type*) where
  support : Finset (ι →₀ ℕ)
  coeff : (ι →₀ ℕ) → C

structure GammaCoeffOps (C : Type*) where
  zero : C
  one : C
  mul : C → C → C
  add : C → C → C

def GammaCoeffOps.finSum {α C : Type*} [LinearOrder α] (O : GammaCoeffOps C)
    (s : Finset α) (f : α → C) : C := (s.sort.map f).foldr O.add O.zero

theorem GammaCoeffOps.finSum_eq {α C R : Type*} [LinearOrder α] [CommRing R] (O : GammaCoeffOps C)
    (val : C → R) (hz : val O.zero = 0)
    (ha : ∀ x y, val (O.add x y) = val x + val y)
    (s : Finset α) (f : α → C) :
    val (O.finSum s f) = ∑ a ∈ s, val (f a) := by
  have h (L : List α) : val ((L.map f).foldr O.add O.zero) = (L.map (val ∘ f)).sum := by
    induction L with
    | nil => exact hz
    | cons x L ih => simp [ha,ih]
  rw [GammaCoeffOps.finSum,h]
  change (Multiset.map (val ∘ f) (↑s.sort : Multiset α)).sum = ∑ a ∈ s, val (f a)
  rw [Finset.sort_eq]
  rfl

@[instance_reducible] def gammaExponentOrder {ι : Type*} [LinearOrder ι] :
    LinearOrder (ι →₀ ℕ) :=
  LinearOrder.lift' (toLex : (ι →₀ ℕ) → Lex (ι →₀ ℕ)) (fun _ _ h => h)

def GammaFrameTable.Agrees {ι C R : Type*} [CommRing R] (val : C → R)
    (g : GammaFrameTable ι C) (G : MvPolynomial ι R) : Prop :=
  G.support ⊆ g.support ∧ ∀ u ∈ g.support, val (g.coeff u) = G.coeff u

def GammaFrameTable.Bounded {ι C : Type*} [Fintype ι]
    (g : GammaFrameTable ι C) (q : ℕ) : Prop :=
  ∀ u ∈ g.support, exponentWeight u < q

def executableGammaReduce {ι C : Type*} [Fintype ι] [LinearOrder ι]
    (O : GammaCoeffOps C) (q : ℕ) (g : ι → GammaFrameTable ι C)
    (hg : ∀ i, (g i).Bounded q) (a : ι →₀ ℕ) (b : ι → Fin q) : C :=
  letI := gammaExponentOrder (ι := ι)
  if h : ∀ i, a i < q then
    if a = executableBoundedMonomial q b then O.one else O.zero
  else
    let i := firstBadCoordinate q a h
    let s := executableExponentSub a i q
    O.finSum (g i).support.attach (fun u =>
      O.mul ((g i).coeff u.1) (executableGammaReduce O q g hg (executableExponentAdd s u.1) b))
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

theorem executableGammaReduce_eq {ι C R : Type*} [Fintype ι] [LinearOrder ι] [CommRing R]
    (O : GammaCoeffOps C) (val : C → R) (hz : val O.zero = 0) (ho : val O.one = 1)
    (ha : ∀ x y, val (O.add x y) = val x + val y)
    (hm : ∀ x y, val (O.mul x y) = val x * val y)
    (q : ℕ) (g : ι → GammaFrameTable ι C) (hg : ∀ i, (g i).Bounded q)
    (G : ι → MvPolynomial ι R) (hG : ∀ i, (G i).totalDegree < q)
    (hgg : ∀ i, (g i).Agrees val (G i))
    (a : ι →₀ ℕ) (b : ι → Fin q) :
    val (executableGammaReduce O q g hg a b) = reductionCoordinates q G hG a b := by
  classical
  letI := gammaExponentOrder (ι := ι)
  apply (measure exponentWeight).wf.induction a
  intro a ih
  by_cases h : ∀ i, a i < q
  · rw [executableGammaReduce.eq_def,dite_eq_left h,executableBoundedMonomial_eq]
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
    change val (if a = boundedMonomial q b then O.one else O.zero) = if b = f then 1 else 0
    by_cases he : f=b
    · simp [hh.mpr he,he,ho]
    · simp [hh.not.mpr he,Ne.symm he,hz]
  · rw [executableGammaReduce.eq_def,dite_eq_right h]
    simp only [executableExponentAdd_eq,executableExponentSub_eq]
    let i := firstBadCoordinate q a h
    let s := a - Finsupp.single i q
    have hsp := exponentSplit q a i (firstBadCoordinate_spec q a h)
    have hcalc : a = Finsupp.single i q + s := hsp.1.symm
    have hs : exponentWeight s + q = exponentWeight a := hsp.2
    change val (O.finSum (g i).support.attach (fun u =>
      O.mul ((g i).coeff u.1) (executableGammaReduce O q g hg (s+u.1) b))) = _
    rw [O.finSum_eq val hz ha,reductionCoordinates_replace q G hG a i s hcalc]
    rw [Finset.sum_subset (hgg i).1 (fun u _ hu => by
      rw [MvPolynomial.notMem_support_iff.mp hu,zero_mul])]
    rw [← Finset.sum_attach (g i).support
      (fun u => (G i).coeff u * reductionCoordinates q G hG (s+u) b)]
    apply Finset.sum_congr rfl
    intro u _
    rw [hm,(hgg i).2 u.1 u.2,ih (s+u.1)]
    change exponentWeight (s+u.1) < exponentWeight a
    rw [exponentWeight_add]
    have hu := hg i u.1 u.2
    omega

#print axioms executableGammaReduce_eq
end Vienna14
