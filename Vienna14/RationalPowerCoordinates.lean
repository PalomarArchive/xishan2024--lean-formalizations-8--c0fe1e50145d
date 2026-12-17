module
public import Vienna14.ManuscriptRationalInputs
public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
@[expose] public section
namespace Vienna14
open MvPolynomial Polynomial Matrix
open scoped Matrix
noncomputable section

theorem reductionCoordinateLinear_map {ι R S : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [CommRing S] (q : ℕ) (g : ι → MvPolynomial ι R)
    (hg : ∀ i, (g i).totalDegree < q) (f : R →+* S)
    (hgf : ∀ i, (MvPolynomial.map f (g i)).totalDegree < q)
    (W : MvPolynomial ι R) (b : ι → Fin q) :
    f (reductionCoordinateLinear q g hg b W) =
      reductionCoordinateLinear q (fun i => MvPolynomial.map f (g i)) hgf b (MvPolynomial.map f W) := by
  classical
  conv_lhs => rw [W.as_sum,map_sum,map_sum]
  conv_rhs => rw [W.as_sum,map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro u hu
  rw [reductionCoordinateLinear_monomial,MvPolynomial.map_monomial,
    reductionCoordinateLinear_monomial,map_mul,reductionCoordinates_map]

/-- Exact rational linear-system solution for a real system whose
entries and right-hand side have rational presentations. -/
theorem rational_matrix_solution {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℚ) (b : ι → ℚ) (x : ι → ℝ)
    (hunit : IsUnit (A.map (Rat.castHom ℝ))) (hx : (A.map (Rat.castHom ℝ)) *ᵥ x = fun i => (b i:ℝ)) :
    ∃ y : ι → ℚ, (fun i => (y i:ℝ)) = x := by
  let f := Rat.castHom ℝ
  have hdet : A.det ≠ 0 := by
    intro h
    have hn := ((Matrix.isUnit_iff_isUnit_det _).mp hunit).ne_zero
    change (f.mapMatrix A).det ≠ 0 at hn
    rw [← RingHom.map_det, h,map_zero] at hn
    exact hn rfl
  have hu : IsUnit A := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
  obtain ⟨y,hy⟩ := Matrix.mulVec_surjective_iff_isUnit.mpr hu b
  refine ⟨y, (Matrix.mulVec_injective_iff_isUnit.mpr hunit) ?_⟩
  rw [hx]
  ext i
  have he := congrArg (fun g : ι → ℚ => f (g i)) hy
  change ((A.map f) *ᵥ (fun j => f (y j))) i = f (b i)
  simpa only [Matrix.mulVec,Matrix.map_apply,dotProduct,map_sum,map_mul] using he

theorem outerCoordinatePolynomial_rational_lift {M : ℕ} (Hq : MvPolynomial (Fin M) ℚ)
    (d : ℕ) (hd : (MvPolynomial.map (Rat.castHom ℝ) Hq).totalDegree < d-1) (U : ℕ)
    (hsep : ((outerWeightedCharpoly (MvPolynomial.map (Rat.castHom ℝ) Hq) d hd).map
      (Polynomial.evalRingHom (U:ℝ))).Separable) (j : Fin M) :
    ∃ p : Polynomial ℚ, p.map (Rat.castHom ℝ) =
      outerCoordinatePolynomial (MvPolynomial.map (Rat.castHom ℝ) Hq) d hd (U:ℝ) hsep j := by
  classical
  let H := MvPolynomial.map (Rat.castHom ℝ) Hq
  let f := Rat.castHom ℝ
  let g := outerCriticalRealRelations H d (U:ℝ)
  let hg := outerCriticalRealRelations_degree H d hd (U:ℝ)
  let gq (i : Fin M) := 1 + MvPolynomial.C ((U:ℚ)/(d:ℚ))*pderiv i Hq
  have hq (i : Fin M) : (gq i).totalDegree < d-1 := by
    unfold gq
    apply (totalDegree_add _ _).trans_lt
    rw [max_lt_iff,totalDegree_one]
    refine ⟨by omega,(totalDegree_mul _ _).trans_lt ?_⟩
    rw [totalDegree_C,zero_add]
    exact (totalDegree_pderiv_le_ring Hq i).trans_lt (by rwa [← totalDegree_rat_cast Hq])
  have hcast (i : Fin M) : MvPolynomial.map f (gq i) = g i := by
    simp [gq,g,H,f,outerCriticalRealRelations,pderiv_map]
  let W := weightedVariablePolynomial (M := M) (4*((d-1:ℕ):ℝ)+1)
  let Wq := ratWeightedVariable (M := M) (4*((d-1:ℕ):ℚ)+1)
  have hW : MvPolynomial.map f Wq = W := by unfold W Wq; rw [ratWeightedVariable_cast]; push_cast; rfl
  let s := d-1
  let B := s^M
  let B₀ := purePowerBasis s g hg
  let E : (Fin M → Fin s) ≃ Fin B := (Fintype.equivFin (Fin M → Fin s)).trans
    (finCongr (by simp [B]))
  let B₁ := B₀.reindex E
  let Q := Ideal.Quotient.mk (purePowerIdeal s g)
  let PB := outerPowerBasis H d hd (U:ℝ) hsep
  have hdim : PB.dim = B := rfl
  let eP : Fin PB.dim ≃ Fin B := finCongr hdim
  let P₁ := PB.basis.reindex eP
  have hgen : PB.gen = Q W := rfl
  have hpowers (j : Fin B) : P₁ j = (Q W) ^ j.val := by
    rw [Module.Basis.reindex_apply,PB.basis_eq_pow,hgen]
    rfl
  let Aq : Matrix (Fin B) (Fin B) ℚ := fun i l =>
    reductionCoordinateLinear s gq hq (E.symm i) (Wq ^ l.val)
  let bq : Fin B → ℚ := fun i => reductionCoordinateLinear s gq hq (E.symm i) (MvPolynomial.X j)
  have hreduce (Vq : MvPolynomial (Fin M) ℚ) (i : Fin B) :
      f (reductionCoordinateLinear s gq hq (E.symm i) Vq) =
        B₁.repr (Q (MvPolynomial.map f Vq)) i := by
    have h' := reductionCoordinateLinear_map s gq hq f
      (fun i => (totalDegree_map_le_generic f _).trans_lt (hq i)) Vq (E.symm i)
    have he : (fun i => MvPolynomial.map f (gq i)) = g := funext hcast
    have HH (r t : Fin M → MvPolynomial (Fin M) ℝ) (ht : r = t)
        (hr : ∀ i, (r i).totalDegree < s) (htt : ∀ i, (t i).totalDegree < s) :
        reductionCoordinateLinear s r hr (E.symm i) (MvPolynomial.map f Vq) =
          reductionCoordinateLinear s t htt (E.symm i) (MvPolynomial.map f Vq) := by
      subst t
      rfl
    rw [h',HH _ _ he _ hg,reductionCoordinateLinear_eq_repr]
    rfl
  have hA : Aq.map f = B₁.toMatrix P₁ := by
    ext i l
    change f (reductionCoordinateLinear s gq hq (E.symm i) (Wq ^ l.val)) = B₁.repr (P₁ l) i
    rw [hreduce,map_pow,hW,hpowers, map_pow]
  have hu : IsUnit (Aq.map f) := by
    rw [hA, isUnit_iff_exists_inv]
    exact ⟨P₁.toMatrix B₁,by rw [Module.Basis.toMatrix_mul_toMatrix,Module.Basis.toMatrix_self]⟩
  let v := Q (MvPolynomial.X j)
  have hb : (fun i => (bq i:ℝ)) = fun i => B₁.repr v i := by
    funext i
    change f (reductionCoordinateLinear s gq hq (E.symm i) (MvPolynomial.X j)) = _
    rw [hreduce,MvPolynomial.map_X]
  have hx : (Aq.map f) *ᵥ (fun i => P₁.repr v i) = fun i => (bq i:ℝ) := by
    rw [hA,hb,← LinearMap.toMatrix_id_eq_basis_toMatrix,LinearMap.toMatrix_mulVec_repr]
    rfl
  obtain ⟨y,hy⟩ := rational_matrix_solution Aq bq (fun i => P₁.repr v i) hu hx
  refine ⟨∑ i : Fin PB.dim, Polynomial.monomial i.val (y (eP i)),?_⟩
  unfold outerCoordinatePolynomial powerBasisCoordinatePolynomial
  change (∑ i : Fin PB.dim, Polynomial.monomial i.val (y (eP i))).map f =
    ∑ i : Fin PB.dim, Polynomial.monomial i.val (PB.basis.repr v i)
  rw [Polynomial.map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Polynomial.map_monomial]
  congr 1
  exact (congrFun hy (eP i)).trans (by simp [P₁])

#print axioms outerCoordinatePolynomial_rational_lift
end
end Vienna14
