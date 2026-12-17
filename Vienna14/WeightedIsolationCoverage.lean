module
public import Vienna14.WeightedSamplingCover
public import Vienna14.ExecutableRationalRootIsolation

@[expose] public section
open Polynomial
namespace Vienna14

/-- For an exactly rational lift at the chosen parameter, positive components are represented
at uniquely isolated roots of the weighted characteristic polynomial. -/
theorem decision_cells_sampled_by_isolated_weighted_roots (n k e : ℕ)
    (g : MvPolynomial (ErrorCoord n e) ℝ) (ε : ℚ) (hε : 0 < ε) :
    let H := reindexedDecisionCellPolynomial n k e g
    let d := decisionOuterDegree n k e g
    let hd := reindexedDecisionCellPolynomial_degree n k e g
    ∃ U : ℕ, ∃ hsep : ((outerWeightedCharpoly H d hd).map
        (Polynomial.evalRingHom (U:ℝ))).Separable,
    ∀ (p : ℚ[X]) (hp : p.Separable), p.Monic →
      p.map (Rat.castHom ℝ) = ((outerWeightedCharpoly H d hd).map
        (Polynomial.evalRingHom (U:ℝ))) →
      ∀ a ∈ decisionPositiveSet n k e g, ∃ α : ℝ,
        (p.map (Rat.castHom ℝ)).eval α = 0 ∧
        JoinedIn (decisionPositiveSet n k e g) a
          (fun i => (outerCoordinatePolynomial H d hd (U:ℝ) hsep
             (Fintype.equivFin (ErrorCoord n e) i)).eval α) ∧
        ∃ q ∈ executableRationalRootIsolation p hp ε, α ∈ Set.Icc (q.1:ℝ) (q.2:ℝ) ∧
          q.2-q.1 ≤ ε ∧ ∀ y ∈ Set.Icc (q.1:ℝ) (q.2:ℝ),
            (p.map (Rat.castHom ℝ)).eval y = 0 → y = α := by
  intro H d hd
  obtain ⟨U,hsep,hU⟩ := decision_cells_sampled_by_weighted_real_roots n k e g
  refine ⟨U,hsep,?_⟩
  intro p hp hm hmap a ha
  obtain ⟨α,hα,hjoin⟩ := hU a ha
  have hroot : (p.map (Rat.castHom ℝ)).eval α = 0 := by rw [hmap]; exact hα
  exact ⟨α,hroot,hjoin,executableRationalRootIsolation_covers p hp hm ε hε α hroot⟩

#print axioms decision_cells_sampled_by_isolated_weighted_roots
end Vienna14
