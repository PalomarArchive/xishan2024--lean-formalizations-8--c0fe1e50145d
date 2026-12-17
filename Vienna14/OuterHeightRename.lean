module
public import Vienna14.ExecutableOuterHeightData
@[expose] public section
noncomputable section
namespace Vienna14
open Polynomial MvPolynomial
open scoped Matrix

def monomialLabelEquiv {ι κ : Type*} (E : ι ≃ κ) (q : ℕ) :
    (ι → Fin q) ≃ (κ → Fin q) :=
  ⟨fun b => b ∘ E.symm,fun c => c ∘ E, by intro b; funext i; simp,by intro c; funext i; simp⟩

theorem rename_boundedMonomial {ι κ : Type*} [Fintype ι] [Fintype κ] (E : ι ≃ κ) (q : ℕ) (b : ι → Fin q) :
    Finsupp.mapDomain E (boundedMonomial q b) = boundedMonomial q (monomialLabelEquiv E q b) := by
  ext i
  rw [Finsupp.mapDomain_equiv_apply]
  rfl

theorem reductionCoordinates_rename {ι κ R : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [CommRing R]
    (E : ι ≃ κ) (q : ℕ) (g : ι → MvPolynomial ι R) (hg : ∀ i, (g i).totalDegree < q)
    (hr : ∀ i, (rename E (g (E.symm i))).totalDegree < q)
    (a : ι →₀ ℕ) (b : ι → Fin q) :
    reductionCoordinates q (fun i => rename E (g (E.symm i))) hr
      (Finsupp.mapDomain E a) (monomialLabelEquiv E q b) = reductionCoordinates q g hg a b := by
  classical
  apply (measure exponentWeight).wf.induction a
  intro a ih
  by_cases h : ∀ j, a j < q
  · have h' (j : κ) : Finsupp.mapDomain E a j < q := by
      rw [Finsupp.mapDomain_equiv_apply]
      exact h _
    rw [reductionCoordinates.eq_def q _ hr,dite_eq_left h',reductionCoordinates.eq_def q g hg a,
      dite_eq_left h]
    have he : (fun j : κ => (⟨Finsupp.mapDomain E a j,h' j⟩ : Fin q)) =
        monomialLabelEquiv E q (fun j => ⟨a j,h j⟩) := by
      funext j
      apply Fin.ext
      change Finsupp.mapDomain E a j = a (E.symm j)
      exact Finsupp.mapDomain_equiv_apply a j
    rw [he]
    simp only [(monomialLabelEquiv E q).injective.eq_iff]
  · obtain ⟨i,hi⟩ : ∃ i, q ≤ a i := by simpa only [not_forall,not_lt] using h
    let m := a - Finsupp.single i q
    have hm : a = Finsupp.single i q + m := (exponentSplit q a i hi).1.symm
    have hm' : Finsupp.mapDomain E a = Finsupp.single (E i) q + Finsupp.mapDomain E m := by
      rw [hm,Finsupp.mapDomain_add,Finsupp.mapDomain_single]
    rw [reductionCoordinates_replace q _ hr _ (E i) _ hm',
      reductionCoordinates_replace q g hg a i m hm]
    simp only [Equiv.symm_apply_apply]
    rw [MvPolynomial.support_rename_of_injective E.injective,Finset.sum_image]
    · apply Finset.sum_congr rfl
      intro u hu
      rw [MvPolynomial.coeff_rename_mapDomain _ E.injective,← Finsupp.mapDomain_add]
      congr 1
      apply ih (m+u)
      change exponentWeight (m+u) < exponentWeight a
      have htot := le_totalDegree hu
      rw [Finsupp.sum_fintype _ _ (by simp)] at htot
      have hx := (exponentSplit q a i hi).2
      rw [exponentWeight_add]
      change exponentWeight m + q = exponentWeight a at hx
      exact (Nat.add_lt_add_left (htot.trans_lt (hg i)) _).trans_eq hx
    · intro u _ v _ huv
      exact Finsupp.mapDomain_injective E.injective huv

theorem reductionMatrix_rename {ι κ R : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] [CommRing R]
    (E : ι ≃ κ) (q : ℕ) (g : ι → MvPolynomial ι R) (hg : ∀ i, (g i).totalDegree < q)
    (hr : ∀ i, (rename E (g (E.symm i))).totalDegree < q)
    (W : MvPolynomial ι R) :
    reductionMatrix q (fun i => rename E (g (E.symm i))) hr (rename E W) =
      Matrix.reindex (monomialLabelEquiv E q) (monomialLabelEquiv E q)
        (reductionMatrix q g hg W) := by
  classical
  apply Matrix.ext
  intro a b
  let F := monomialLabelEquiv E q
  rw [← F.apply_symm_apply a,← F.apply_symm_apply b]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, F, Equiv.symm_apply_apply]
  change reductionMatrix q (fun i => rename E (g (E.symm i))) hr
    (rename E W) (F (F.symm a)) (F (F.symm b)) =
      reductionMatrix q g hg W (F.symm a) (F.symm b)
  unfold reductionMatrix
  rw [MvPolynomial.support_rename_of_injective E.injective,Finset.sum_image]
  · apply Finset.sum_congr rfl
    intro u _
    rw [MvPolynomial.coeff_rename_mapDomain _ E.injective,← rename_boundedMonomial,
      ← Finsupp.mapDomain_add,reductionCoordinates_rename E q g hg hr]
  · intro u _ v _ huv
    exact Finsupp.mapDomain_injective E.injective huv

theorem outerHeightPolynomial_rename {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (E : ι ≃ κ)
    (H : MvPolynomial ι ℝ) (d : ℕ) (hd : H.totalDegree < d-1)
    (hr : (rename E H).totalDegree < d-1) :
    outerHeightPolynomial (rename E H) d hr = outerHeightPolynomial H d hd := by
  unfold outerHeightPolynomial
  congr 1
  have hh (i : κ) : outerRelations (rename E H) d i = rename E (outerRelations H d (E.symm i)) := by
    unfold outerRelations
    simp only [map_add,map_one,map_mul,rename_C]
    have hi := pderiv_rename E.injective (E.symm i) H
    rw [Equiv.apply_symm_apply] at hi
    rw [hi,map_rename]
  have hr' (i : κ) : (rename E (outerRelations H d (E.symm i))).totalDegree < d-1 := by
    rw [← hh]
    exact outerRelations_degree _ d hr i
  have he (G J : κ → MvPolynomial κ ℝ[X]) (he : G = J)
      (hG : ∀ i, (G i).totalDegree < d-1) (hJ : ∀ i, (J i).totalDegree < d-1)
      (P : MvPolynomial κ ℝ[X]) : reductionMatrix (d-1) G hG P =
        reductionMatrix (d-1) J hJ P := by subst J; rfl
  rw [map_rename,he _ _ (funext hh) _ hr',
    reductionMatrix_rename E _ (outerRelations H d) (outerRelations_degree H d hd) hr',
    Matrix.charpoly_reindex]

#print axioms outerHeightPolynomial_rename
end Vienna14
end
