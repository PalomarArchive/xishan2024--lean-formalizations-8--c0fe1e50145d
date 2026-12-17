module
public import Vienna14.WeightedRationalLift
public import Vienna14.WeightedIsolationCoverage

@[expose] public section
open Polynomial
namespace Vienna14

/-- A rational objective gives a single executable root-isolation input covering the
positive components, at a parameter supplied by the weighted sampling theorem. -/
theorem rational_objective_cells_sampled_by_executable_brackets (n k e : ℕ)
    (g : MvPolynomial (ErrorCoord n e) ℝ) (ε : ℚ) (hε : 0 < ε)
    (Hq : MvPolynomial (Fin (Fintype.card (ErrorCoord n e))) ℚ)
    (hH : MvPolynomial.map (Rat.castHom ℝ) Hq = reindexedDecisionCellPolynomial n k e g) :
    let H := reindexedDecisionCellPolynomial n k e g
    let d := decisionOuterDegree n k e g
    let hd := reindexedDecisionCellPolynomial_degree n k e g
    ∃ U : ℕ, ∃ hsep : ((outerWeightedCharpoly H d hd).map
        (Polynomial.evalRingHom (U:ℝ))).Separable,
    ∃ (p : ℚ[X]) (hp : p.Separable), p.Monic ∧
      p.map (Rat.castHom ℝ) = ((outerWeightedCharpoly H d hd).map
        (Polynomial.evalRingHom (U:ℝ))) ∧
      ∀ a ∈ decisionPositiveSet n k e g, ∃ α : ℝ,
        (p.map (Rat.castHom ℝ)).eval α = 0 ∧
        JoinedIn (decisionPositiveSet n k e g) a
          (fun i => (outerCoordinatePolynomial H d hd (U:ℝ) hsep
             (Fintype.equivFin (ErrorCoord n e) i)).eval α) ∧
        ∃ q ∈ executableRationalRootIsolation p hp ε, α ∈ Set.Icc (q.1:ℝ) (q.2:ℝ) ∧
          q.2-q.1 ≤ ε ∧ ∀ y ∈ Set.Icc (q.1:ℝ) (q.2:ℝ),
            (p.map (Rat.castHom ℝ)).eval y = 0 → y = α := by
  intro H d hd
  obtain ⟨U,hsep,hcov⟩ := decision_cells_sampled_by_isolated_weighted_roots n k e g ε hε
  have hdq : (MvPolynomial.map (Rat.castHom ℝ) Hq).totalDegree < d-1 := by
    rw [hH]; exact hd
  obtain ⟨p,hm,hmap⟩ := outerWeightedCharpoly_specialize_rat_lift Hq d U hdq
  have hmapeq : p.map (Rat.castHom ℝ) =
      ((outerWeightedCharpoly H d hd).map (Polynomial.evalRingHom (U:ℝ))) := by
    have he :
        outerWeightedCharpoly (MvPolynomial.map (Rat.castHom ℝ) Hq) d hdq =
        outerWeightedCharpoly H d hd := by
      generalize MvPolynomial.map (Rat.castHom ℝ) Hq = G at hH hdq ⊢
      change G = H at hH
      subst G
      rfl
    rw [hmap,he]
  have hp : p.Separable := (Polynomial.separable_map (Rat.castHom ℝ)).mp
    (hmapeq.symm ▸ hsep)
  exact ⟨U,hsep,p,hp,hm,hmapeq,hcov p hp hm hmapeq⟩

#print axioms rational_objective_cells_sampled_by_executable_brackets
end Vienna14
