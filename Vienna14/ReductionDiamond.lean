module
public import Vienna14.ReductionAtZero

@[expose] public section
noncomputable section
namespace Vienna14
open MvPolynomial
open scoped BigOperators

private theorem single_weight {ι : Type*} [DecidableEq ι] [Fintype ι] (i : ι) (q : ℕ) :
    exponentWeight (Finsupp.single i q) = q := by
  simp [exponentWeight,Finsupp.single_apply]

private theorem exponentWeight_mem_support {ι R : Type*} [Fintype ι] [CommRing R]
    (P : MvPolynomial ι R) (u : ι →₀ ℕ) (h : u ∈ P.support) :
    exponentWeight u ≤ P.totalDegree := by
  have hl := le_totalDegree h
  rw [Finsupp.sum_fintype _ _ (by simp)] at hl
  exact hl

/-- The deterministic recursion gives the same normal form when the first
replacement is forced at any eligible coordinate. The only overlaps occur
at distinct pure powers, and the two degree-decreasing replacements commute. -/
theorem reductionCoordinates_replace {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (q : ℕ) (g : ι → MvPolynomial ι R) (hg : ∀ i, (g i).totalDegree < q)
    (a : ι →₀ ℕ) (i : ι) (m : ι →₀ ℕ) (hm : a = Finsupp.single i q + m)
    (b : ι → Fin q) :
    reductionCoordinates q g hg a b =
      ∑ u ∈ (g i).support, (g i).coeff u * reductionCoordinates q g hg (m+u) b := by
  classical
  revert i m
  apply (measure exponentWeight).wf.induction a
  intro a ih i m hm
  have hbad : ¬∀ j, a j < q := by
    intro h
    have hh := h i
    rw [hm,Finsupp.add_apply,Finsupp.single_eq_same] at hh
    omega
  let hb : ∃ j, q ≤ a j := by simpa only [not_forall,not_lt] using hbad
  let j := hb.choose
  let s := a - Finsupp.single j q
  have hs : a = Finsupp.single j q + s := (exponentSplit q a j hb.choose_spec).1.symm
  rw [reductionCoordinates.eq_def q g hg a,dite_eq_right hbad]
  change (∑ v ∈ (g j).support.attach, (g j).coeff v.1 *
    reductionCoordinates q g hg (s+v.1) b) = _
  rw [Finset.sum_attach _ (fun v => (g j).coeff v * reductionCoordinates q g hg (s+v) b)]
  by_cases hij : i = j
  · subst i
    have hms : m = s := add_left_cancel (hm.symm.trans hs)
    rw [hms]
  · have hjm : q ≤ m j := by
      have hh := hb.choose_spec
      change q ≤ a j at hh
      simpa [hm, Finsupp.single_apply,hij] using hh
    let r := m - Finsupp.single j q
    have hr : m = Finsupp.single j q + r := (exponentSplit q m j hjm).1.symm
    have hsr : s = Finsupp.single i q + r := by
      apply add_left_cancel (a := Finsupp.single j q)
      rw [← hs,hm,hr]
      ac_rfl
    have hmweight : exponentWeight m + q = exponentWeight a := by
      rw [hm,exponentWeight_add,single_weight,add_comm]
    have hsweight : exponentWeight s + q = exponentWeight a := by
      rw [hs,exponentWeight_add,single_weight,add_comm]
    have hsubm (u : ι →₀ ℕ) (hu : u ∈ (g i).support) :
        exponentWeight (m+u) < exponentWeight a := by
      have hx := (exponentWeight_mem_support (g i) u hu).trans_lt (hg i)
      rw [exponentWeight_add]
      omega
    have hsubs (v : ι →₀ ℕ) (hv : v ∈ (g j).support) :
        exponentWeight (s+v) < exponentWeight a := by
      have hx := (exponentWeight_mem_support (g j) v hv).trans_lt (hg j)
      rw [exponentWeight_add]
      omega
    have hm' (u : ι →₀ ℕ) (hu : u ∈ (g i).support) :
        reductionCoordinates q g hg (m+u) b = ∑ v ∈ (g j).support,
          (g j).coeff v * reductionCoordinates q g hg ((r+u)+v) b :=
      ih (m+u) (hsubm u hu) j (r+u) (by rw [hr,add_assoc])
    have hs' (v : ι →₀ ℕ) (hv : v ∈ (g j).support) :
        reductionCoordinates q g hg (s+v) b = ∑ u ∈ (g i).support,
          (g i).coeff u * reductionCoordinates q g hg ((r+v)+u) b :=
      ih (s+v) (hsubs v hv) i (r+v) (by rw [hsr,add_assoc])
    calc
      _ = ∑ v ∈ (g j).support, ∑ u ∈ (g i).support,
            (g j).coeff v * ((g i).coeff u * reductionCoordinates q g hg ((r+v)+u) b) := by
        refine Finset.sum_congr rfl (fun v hv => ?_)
        rw [hs' v hv,Finset.mul_sum]
      _ = ∑ u ∈ (g i).support, ∑ v ∈ (g j).support,
            (g i).coeff u * ((g j).coeff v * reductionCoordinates q g hg ((r+u)+v) b) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun u hu => Finset.sum_congr rfl (fun v hv => ?_))
        rw [mul_left_comm,show (r+v)+u = (r+u)+v by ac_rfl]
      _ = _ := by
        refine Finset.sum_congr rfl (fun u hu => ?_)
        rw [hm' u hu,Finset.mul_sum]

end Vienna14
#print axioms Vienna14.reductionCoordinates_replace

