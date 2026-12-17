module
public import Vienna14.OuterSamplingTail
public import Vienna14.OuterRootParameterization
public import Vienna14.OuterExactParameterWindow
public section
noncomputable section
namespace Vienna14
open MvPolynomial

def reindexedDecisionCellPolynomial (n k e : ℕ) (g : MvPolynomial (ErrorCoord n e) ℝ) :
    MvPolynomial (Fin (Fintype.card (ErrorCoord n e))) ℝ :=
  rename (Fintype.equivFin (ErrorCoord n e)) (decisionCellPolynomial n k e g)

theorem reindexedDecisionCellPolynomial_degree (n k e : ℕ)
    (g : MvPolynomial (ErrorCoord n e) ℝ) :
    (reindexedDecisionCellPolynomial n k e g).totalDegree < decisionOuterDegree n k e g - 1 :=
  (totalDegree_rename_le _ _).trans_lt (decisionCellPolynomial_lt_outerDegree n k e g)

theorem reindexed_outer_relation_eval {κ : Type*} [Fintype κ] (H : MvPolynomial κ ℝ)
    (d : ℕ) (U : ℝ) (x : κ → ℝ) (i : κ) :
    eval (x ∘ (Fintype.equivFin κ).symm)
      (outerCriticalRealRelations (rename (Fintype.equivFin κ) H) d U
        (Fintype.equivFin κ i)) = eval x (outerCriticalRealRelations H d U i) := by
  rw [outerCriticalRealRelations,outerCriticalRealRelations,
    pderiv_rename (Fintype.equivFin κ).injective]
  simp only [map_add,map_one,map_mul,eval_C,eval_rename]
  rw [show (x ∘ (Fintype.equivFin κ).symm) ∘ (Fintype.equivFin κ) = x by
    funext j; simp]

/-- A single integer parameter gives a separable weighted characteristic
polynomial whose real-root coordinates hit every positive decision cell. -/
theorem decision_cells_sampled_by_weighted_real_roots (n k e : ℕ)
    (g : MvPolynomial (ErrorCoord n e) ℝ) :
    let H := reindexedDecisionCellPolynomial n k e g
    let d := decisionOuterDegree n k e g
    let hd := reindexedDecisionCellPolynomial_degree n k e g
    ∃ U : ℕ, ∃ hsep : ((outerWeightedCharpoly H d hd).map (Polynomial.evalRingHom (U:ℝ))).Separable,
      ∀ a ∈ decisionPositiveSet n k e g, ∃ α : ℝ,
        ((outerWeightedCharpoly H d hd).map (Polynomial.evalRingHom (U:ℝ))).eval α = 0 ∧
        JoinedIn (decisionPositiveSet n k e g) a
          (fun i => (outerCoordinatePolynomial H d hd (U:ℝ) hsep
             (Fintype.equivFin (ErrorCoord n e) i)).eval α) := by
  intro H d hd
  obtain ⟨U₀,hU₀,hcovers⟩ := outer_critical_hits_cells_for_all_large_U n k e g
  obtain ⟨K,hK⟩ := exists_nat_gt U₀
  obtain ⟨U,hU,_,hsep⟩ := outerWeightedCharpoly_in_exact_window H d hd K
  have hUK : (K:ℝ) ≤ U := by exact_mod_cast hU
  refine ⟨U,hsep,fun a ha => ?_⟩
  obtain ⟨x,hx,hcritical⟩ := hcovers U (hK.le.trans hUK) a ha
  let E := Fintype.equivFin (ErrorCoord n e)
  let y : Fin (Fintype.card (ErrorCoord n e)) → ℝ := x ∘ E.symm
  have hy (i : Fin (Fintype.card (ErrorCoord n e))) :
      y i^(d-1) = eval y (outerCriticalRealRelations H d (U:ℝ) i) := by
    obtain ⟨j,rfl⟩ := E.surjective i
    change (x (E.symm (E j))) ^ (d-1) = _
    rw [Equiv.symm_apply_apply]
    rw [show eval y (outerCriticalRealRelations H d (U:ℝ) (E j)) =
      eval x (outerCriticalRealRelations (decisionCellPolynomial n k e g) d (U:ℝ) j)
      from reindexed_outer_relation_eval _ _ _ _ _]
    exact hcritical j
  obtain ⟨α,hα,hcoords⟩ := (outer_critical_points_iff_weighted_roots H d hd U hsep y).mp hy
  refine ⟨α,hα,?_⟩
  convert hx using 1
  ext j
  have hj := hcoords (E j)
  simpa [y,E,Function.comp_apply] using hj.symm

#print axioms decision_cells_sampled_by_weighted_real_roots
end Vienna14

