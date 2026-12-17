module
public import Vienna35.GeneralOddGraphSelection
public import Vienna35.GeneralOddFactorFields
public import Vienna35.GeneralOddBudget
public import Vienna35.GeneralOddPhysicalCoupling

@[expose] public section
namespace Vienna35
open scoped BigOperators Classical

theorem odd_manuscript_ensemble (k d : ℕ) (hk : 0 < k) :
    ∃ R ≤ oddManuscriptJstar k + 1,
      ∃ (u : Fin R → Config (2*k+1) (oddLocalRemainder k d) → ℂ) (w : Fin R → ℂ),
        CouplingEnsemble u w := by
  let I := OddFactorIndex k d
  let F : I → Type := OddFactorField
  obtain ⟨G,hG,hbound⟩ :=
    select_graphs_with_actual_budget (F := F) (n := 2*k+1) hk rfl
  obtain ⟨R,hR,u,w,hu⟩ := graphCompressedCoupling (oddLocalRemainder_pos k d)
    (oddFactorAlphabet k d) oddFactorPhase G hG
  let J : ℕ := ∑ S : GraphBalancedCut (2*k+1),
    ((∏ i, Fintype.card (CutKer (graphBalancedMatrix G S i)))-1)
  have hv : (J : ℝ) ≤ (Nat.choose (2*k+1) k : ℝ) *
      ((∏ p ∈ oddSmallFactors k d, (1 + ((p^d.factorization p : ℕ) : ℝ)⁻¹)) - 1) := by
    have hp : (∏ i : I, (1 + (Fintype.card (F i) : ℝ)⁻¹)) =
        ∏ p ∈ oddSmallFactors k d, (1 + ((p^d.factorization p : ℕ) : ℝ)⁻¹) := by
      simp_rw [show ∀ i : I, Fintype.card (F i) = i.val^d.factorization i.val from oddFactorField_card]
      exact Finset.prod_coe_sort (oddSmallFactors k d)
        (fun p : ℕ => (1 + ((p^d.factorization p : ℕ) : ℝ)⁻¹))
    rw [hp] at hbound
    exact hbound
  refine ⟨R, hR.trans (Nat.add_le_add_right (odd_round_graph_budget k d J hv) 1),u,w,hu⟩

/-- Only the genuine long even mother construction remains as a distinct
mathematical dependency; the source's exact graph/coupling bound is closed. -/
theorem odd_manuscript_cutoff_from_long_mothers (hdeep : OddMotherDeep)
    {k d : ℕ} (hk : 0 < k) (hd : 1 + oddManuscriptM k * oddManuscriptJstar k ≤ d) :
    ∃ v : Config (2*k+1) d → ℂ, AME v :=
  odd_manuscript_cutoff_of_mother_and_ensemble hdeep hk hd (odd_manuscript_ensemble k d hk)

#print axioms odd_manuscript_ensemble
#print axioms odd_manuscript_cutoff_from_long_mothers
end Vienna35
