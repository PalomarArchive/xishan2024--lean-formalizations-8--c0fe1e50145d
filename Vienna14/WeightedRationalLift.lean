module
public import Vienna14.OuterPowerBasis

@[expose] public section
noncomputable section
namespace Vienna14
open MvPolynomial
open scoped BigOperators Matrix Polynomial

/-- The specialized weighted characteristic polynomial has a rational lift whenever
the objective has one. This lift is algebraic and does not approximate coefficients. -/
theorem outerWeightedCharpoly_specialize_rat_lift {M : ℕ}
    (H : MvPolynomial (Fin M) ℚ) (d U : ℕ)
    (hd : (MvPolynomial.map (Rat.castHom ℝ) H).totalDegree < d-1) :
    ∃ p : ℚ[X], p.Monic ∧
      p.map (Rat.castHom ℝ) = (outerWeightedCharpoly
        (MvPolynomial.map (Rat.castHom ℝ) H) d hd).map (Polynomial.evalRingHom (U:ℝ)) := by
  classical
  let f := Rat.castHom ℝ
  let Hreal := MvPolynomial.map f H
  let ev := Polynomial.evalRingHom (U:ℝ)
  have hdQ : H.totalDegree < d-1 := by
    have ht : Hreal.totalDegree = H.totalDegree := by
      unfold Hreal
      rw [MvPolynomial.totalDegree, MvPolynomial.totalDegree,
        MvPolynomial.support_map_of_injective _ f.injective]
    exact ht ▸ hd
  let gQ (i : Fin M) := 1 + MvPolynomial.C ((U:ℚ)/(d:ℚ)) * pderiv i H
  let WQ := ∑ i : Fin M, MvPolynomial.C ((4*((d-1 : ℕ):ℚ)+1)^i.val) * MvPolynomial.X i
  have dgQ (i : Fin M) : (gQ i).totalDegree < d-1 := by
    unfold gQ
    apply (totalDegree_add _ _).trans_lt
    rw [max_lt_iff,totalDegree_one]
    refine ⟨by omega, (totalDegree_mul _ _).trans_lt ?_⟩
    rw [totalDegree_C,zero_add]
    have hh : (pderiv i H).totalDegree ≤ H.totalDegree := totalDegree_pderiv_le_ring H i
    exact hh.trans_lt hdQ
  have hs (i : Fin M) : MvPolynomial.map ev (outerRelations Hreal d i) =
      MvPolynomial.map f (gQ i) := by
    rw [outerRelations_specialize]
    simp [outerCriticalRealRelations, gQ, Hreal, pderiv_map, f]
  have hw : MvPolynomial.map ev (MvPolynomial.map Polynomial.C
      (weightedVariablePolynomial (M := M) (4*((d-1 : ℕ):ℝ)+1))) =
      MvPolynomial.map f WQ := by
    have he : ev.comp (Polynomial.C : ℝ →+* Polynomial ℝ) = RingHom.id ℝ := by
      ext r
      simp [ev,Polynomial.evalRingHom,Polynomial.eval₂RingHom]
    rw [MvPolynomial.map_map,he,MvPolynomial.map_id]
    simp [WQ, weightedVariablePolynomial, f]
  have dgf (i : Fin M) : (MvPolynomial.map f (gQ i)).totalDegree < d-1 :=
    (totalDegree_map_le_generic f _).trans_lt (dgQ i)
  have dgev (i : Fin M) : (MvPolynomial.map ev (outerRelations Hreal d i)).totalDegree < d-1 :=
    (hs i).symm ▸ dgf i
  refine ⟨(reductionMatrix (d-1) gQ dgQ WQ).charpoly,Matrix.charpoly_monic _,?_⟩
  change _ = (outerWeightedCharpoly Hreal d hd).map ev
  unfold outerWeightedCharpoly
  rw [← Matrix.charpoly_map, ← Matrix.charpoly_map, reductionMatrix_map _ _ _ _ dgf,
    reductionMatrix_map _ _ _ _ dgev, hw]
  have he : (fun i => MvPolynomial.map ev (outerRelations Hreal d i)) =
      fun i => MvPolynomial.map f (gQ i) := funext hs
  have hsame (F G : Fin M → MvPolynomial (Fin M) ℝ) (h : F = G)
      (hF : ∀ i, (F i).totalDegree < d-1) (hG : ∀ i, (G i).totalDegree < d-1) :
      reductionMatrix (d-1) F hF (MvPolynomial.map f WQ) =
        reductionMatrix (d-1) G hG (MvPolynomial.map f WQ) := by
    subst G
    rfl
  rw [hsame _ _ he dgev dgf]

#print axioms outerWeightedCharpoly_specialize_rat_lift
end Vienna14
