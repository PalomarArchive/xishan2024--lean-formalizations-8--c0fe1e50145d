module
public import Vienna14.ReductionDiamond
@[expose] public section
noncomputable section
namespace Vienna14
open MvPolynomial
open scoped BigOperators
theorem reductionCoordinates_map {ι R S : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [CommRing S] (q : ℕ) (g : ι → MvPolynomial ι R)
    (hg : ∀ i, (g i).totalDegree < q) (f : R →+* S)
    (hgf : ∀ i, (map f (g i)).totalDegree < q) (a : ι →₀ ℕ) (b : ι → Fin q) :
    f (reductionCoordinates q g hg a b) =
      reductionCoordinates q (fun i => map f (g i)) hgf a b := by
  classical
  apply (measure exponentWeight).wf.induction a
  intro a ih
  by_cases ha : ∀ i, a i < q
  · let z : ι → Fin q := fun i => ⟨a i,ha i⟩
    have hz : a = boundedMonomial q z := by ext i; rfl
    rw [hz,reductionCoordinates_bounded,reductionCoordinates_bounded]
    split <;> simp
  · obtain ⟨i,hi⟩ : ∃ i, q ≤ a i := by simpa only [not_forall,not_lt] using ha
    let r := a - Finsupp.single i q
    have he := exponentSplit q a i hi
    have hre : a = Finsupp.single i q+r := he.1.symm
    have hrw : exponentWeight r + q = exponentWeight a := he.2
    rw [reductionCoordinates_replace q g hg _ i r hre,
      reductionCoordinates_replace q (fun i => map f (g i)) hgf _ i r hre, map_sum]
    calc
      _ = ∑ u ∈ (g i).support, (map f (g i)).coeff u *
          reductionCoordinates q (fun i => map f (g i)) hgf (r+u) b := by
        apply Finset.sum_congr rfl
        intro u hu
        have hu' := (le_totalDegree hu).trans_lt (hg i)
        rw [Finsupp.sum_fintype _ _ (by simp)] at hu'
        change exponentWeight u < q at hu'
        have hlt : exponentWeight (r+u) < exponentWeight a := by
          rw [exponentWeight_add]
          omega
        rw [map_mul,coeff_map,ih (r+u) hlt]
      _ = _ := by
        symm
        apply Finset.sum_subset (support_map_subset f (g i))
        intro u _ hu
        rw [notMem_support_iff.mp hu,zero_mul]

theorem reductionMatrix_map {ι R S : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [CommRing S] (q : ℕ) (g : ι → MvPolynomial ι R)
    (hg : ∀ i, (g i).totalDegree < q) (f : R →+* S)
    (hgf : ∀ i, (map f (g i)).totalDegree < q) (W : MvPolynomial ι R) :
    (reductionMatrix q g hg W).map f =
      reductionMatrix q (fun i => map f (g i)) hgf (map f W) := by
  classical
  ext a b
  change f (∑ u ∈ W.support, W.coeff u *
    reductionCoordinates q g hg (boundedMonomial q a + u) b) =
    ∑ u ∈ (map f W).support, (map f W).coeff u *
      reductionCoordinates q (fun i => map f (g i)) hgf (boundedMonomial q a + u) b
  rw [map_sum]
  simp_rw [map_mul,reductionCoordinates_map q g hg f hgf,← coeff_map]
  symm
  apply Finset.sum_subset (support_map_subset f W)
  intro u _ hu
  rw [notMem_support_iff.mp hu,zero_mul]

end Vienna14
#print axioms Vienna14.reductionMatrix_map

