module
public import Vienna14.ReductionDet

@[expose] public section
noncomputable section
namespace Vienna14
open MvPolynomial
open scoped BigOperators

theorem reductionCoordinates_bounded {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] (q : ℕ) (g : ι → MvPolynomial ι R)
    (hg : ∀ i, (g i).totalDegree < q) (a b : ι → Fin q) :
    reductionCoordinates q g hg (boundedMonomial q a) b =
      if a = b then 1 else 0 := by
  classical
  have ha : ∀ i, boundedMonomial q a i < q := fun i => (a i).isLt
  rw [reductionCoordinates.eq_def q g hg (boundedMonomial q a), dite_eq_left ha]
  have he : (fun i => (⟨boundedMonomial q a i,ha i⟩ : Fin q)) = a := by
    funext i
    apply Fin.ext
    rfl
  rw [he]
  simp [eq_comm]

theorem reductionMatrix_map_of_constant {ι R S : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [CommRing S] (q : ℕ)
    (g : ι → MvPolynomial ι R) (hg : ∀ i, (g i).totalDegree < q)
    (f : R →+* S) (W : MvPolynomial ι R) (C0 : S) (hW : map f W = C C0) :
    (reductionMatrix q g hg W).map f = Matrix.diagonal (fun _ => C0) := by
  classical
  ext a b
  change f (∑ u ∈ W.support, W.coeff u *
    reductionCoordinates q g hg (boundedMonomial q a + u) b) = _
  have hc (u : ι →₀ ℕ) : f (W.coeff u) = if u = 0 then C0 else 0 := by
    rw [← coeff_map, hW, coeff_C]
    simp [eq_comm]
  rw [map_sum]
  simp_rw [map_mul, hc, ite_mul, zero_mul]
  by_cases h0 : (0 : ι →₀ ℕ) ∈ W.support
  · rw [Finset.sum_ite_eq', ite_eq_left h0, add_zero, reductionCoordinates_bounded]
    simp [Matrix.diagonal, apply_ite f]
  · have hz : C0 = 0 := by
      simpa [notMem_support_iff.mp h0] using (hc 0).symm
    simp [hz,Matrix.diagonal]

theorem reductionCoordinates_map_unbounded_zero {ι R S : Type*} [Fintype ι]
    [CommRing R] [CommRing S] (q : ℕ) (g : ι → MvPolynomial ι R)
    (hg : ∀ i, (g i).totalDegree < q) (f : R →+* S)
    (hgz : ∀ i, map f (g i) = 0) (a : ι →₀ ℕ)
    (h : ¬∀ i, a i < q) (b : ι → Fin q) :
    f (reductionCoordinates q g hg a b) = 0 := by
  classical
  rw [reductionCoordinates.eq_def q g hg a, dite_eq_right h, map_sum]
  apply Finset.sum_eq_zero
  intro u hu
  rw [map_mul, ← coeff_map, hgz]
  simp

theorem reductionMatrix_map_diagonal_of_no_low_terms {ι R S : Type*} [Fintype ι]
    [DecidableEq ι] [CommRing R] [CommRing S] (q : ℕ) (g : ι → MvPolynomial ι R)
    (hg : ∀ i, (g i).totalDegree < q)
    (f : R →+* S) (hgz : ∀ i, map f (g i) = 0)
    (W : MvPolynomial ι R) (C0 : S) (hc0 : f (W.coeff 0) = C0)
    (hlow : ∀ u : ι →₀ ℕ, u ≠ 0 → (∀ i, u i < q) → f (W.coeff u) = 0) :
    (reductionMatrix q g hg W).map f = Matrix.diagonal (fun _ => C0) := by
  classical
  ext a b
  change f (∑ u ∈ W.support, W.coeff u *
    reductionCoordinates q g hg (boundedMonomial q a + u) b) = _
  rw [map_sum]
  have he (u : ι →₀ ℕ) : f (W.coeff u *
    reductionCoordinates q g hg (boundedMonomial q a + u) b) =
      if u = 0 then C0 * f (reductionCoordinates q g hg (boundedMonomial q a) b) else 0 := by
    by_cases hz : u = 0
    · simp [hz,hc0]
    rw [ite_eq_right hz, map_mul]
    by_cases hu : ∀ i, u i < q
    · rw [hlow u hz hu,zero_mul]
    · rw [reductionCoordinates_map_unbounded_zero q g hg f hgz _ (by
          intro hn
          apply hu
          intro i
          exact (Nat.le_add_left (u i) (boundedMonomial q a i)).trans_lt (hn i)),
        mul_zero]
  simp_rw [he]
  by_cases h0 : (0 : ι →₀ ℕ) ∈ W.support
  · rw [Finset.sum_ite_eq', ite_eq_left h0, reductionCoordinates_bounded]
    simp [Matrix.diagonal, apply_ite f]
  · have hz : C0 = 0 := by
      simpa [notMem_support_iff.mp h0] using hc0.symm
    simp [hz,Matrix.diagonal]

end Vienna14
#print axioms Vienna14.reductionMatrix_map_diagonal_of_no_low_terms

