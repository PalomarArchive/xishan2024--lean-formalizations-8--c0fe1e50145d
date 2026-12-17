module
public import Vienna14.PurePowerSpan

@[expose] public section
noncomputable section
namespace Vienna14
open MvPolynomial
open scoped BigOperators

def exponentWeight {ι : Type*} [Fintype ι] (a : ι →₀ ℕ) : ℕ := ∑ i, a i

theorem exponentWeight_add {ι : Type*} [Fintype ι] (a b : ι →₀ ℕ) :
    exponentWeight (a + b) = exponentWeight a + exponentWeight b := by
  simp [exponentWeight, Finset.sum_add_distrib]

theorem exponentSplit {ι : Type*} [DecidableEq ι] [Fintype ι]
    (q : ℕ) (a : ι →₀ ℕ) (i : ι) (hi : q ≤ a i) :
    let s := a - Finsupp.single i q
    Finsupp.single i q + s = a ∧ exponentWeight s + q = exponentWeight a := by
  dsimp
  have he : Finsupp.single i q + (a - Finsupp.single i q) = a := by
    ext j
    by_cases hj : i = j
    · subst j
      simp [Nat.add_sub_of_le hi]
    · simp [Ne.symm hj]
  refine ⟨he, ?_⟩
  conv_rhs => rw [← he, exponentWeight_add]
  rw [show exponentWeight (Finsupp.single i q) = q by
    simp [exponentWeight,Finsupp.single_apply]]
  exact add_comm _ _

/-- The coordinates produced by deterministic degree-decreasing monomial reduction.
The coefficient ring can itself be a polynomial ring in the exterior parameters. -/
theorem largeExponent {ι : Type*} (q : ℕ) (a : ι →₀ ℕ)
    (h : ¬ ∀ i, a i < q) : ∃ i, q ≤ a i := by
  classical
  obtain ⟨i, hi⟩ := not_forall.mp h
  exact ⟨i, Nat.le_of_not_gt hi⟩

def reductionCoordinates {ι R : Type*} [Fintype ι] [CommRing R]
    (q : ℕ) (g : ι → MvPolynomial ι R)
    (hg : ∀ i, (g i).totalDegree < q) (a : ι →₀ ℕ) : (ι → Fin q) → R := by
  classical
  exact if h : ∀ i, a i < q then
    fun b => if b = (fun i => ⟨a i,h i⟩) then 1 else 0
  else
    let hbad := largeExponent q a h
    let i := hbad.choose
    let s := a - Finsupp.single i q
    fun b => ∑ u ∈ (g i).support.attach,
      (g i).coeff u.1 * reductionCoordinates q g hg (s + u.1) b
termination_by exponentWeight a
decreasing_by
  classical
  rw [exponentWeight_add]
  have hs := (exponentSplit q a i hbad.choose_spec).2
  have hu := (le_totalDegree u.2).trans_lt (hg i)
  rw [Finsupp.sum_fintype _ _ (by simp)] at hu
  change exponentWeight u.1 < q at hu
  change exponentWeight s + q = exponentWeight a at hs
  change exponentWeight s + exponentWeight u.1 < exponentWeight a
  omega

end Vienna14

