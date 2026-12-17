module
public import Vienna35.ThirteenSingleMixtures
public import Vienna35.ThirteenRangeCoupling

@[expose] public section
namespace Vienna35.Thirteen
noncomputable section
open scoped BigOperators Classical

theorem compress_to_exact_rank_row
    {J L : Type} [Fintype J] [DecidableEq L] {a n r : ℕ}
    (lab : J → L) (w : J → ℝ) (hw : ∀ j, 0 ≤ w j)
    (u : L → Config n a → ℂ)
    (hu : CouplingEnsemble (u ∘ lab) (fun j => sqrtMass (w j)))
    (hr : (branchSupport lab).card = r) :
    ∃ (v : Fin r → Config n a → ℂ) (p : Fin r → ℂ), CouplingEnsemble v p := by
  let e : Fin r ≃ ↥(branchSupport lab) :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe,hr])).symm
  let U (l : ↥(branchSupport lab)) := u l
  let W (l : ↥(branchSupport lab)) := sqrtMass (branchMass lab w l)
  have hU : CouplingEnsemble U W := compress_repeated_coupling_branches lab w hw u hu
  refine ⟨U ∘ e,W ∘ e,?_⟩
  intro S hs x y
  exact (Equiv.sum_comp e (fun j => W j * star (W j) * cutCross (U j) (U j) S x y)).trans
    (hU S hs x y)

theorem actual_rankRow_ensembles (hc : AllCutCertificates) :
    ∀ a R, (a,R) ∈ rankRows →
      ∃ (u : Fin R → Config 13 a → ℂ) (w : Fin R → ℂ), CouplingEnsemble u w := by
  intro a R h
  simp only [rankRows,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with h|h|h|h|h|h <;> obtain ⟨rfl,rfl⟩ := h
  · exact ⟨_,_,unitDimensionEnsemble 13⟩
  · exact compress_to_exact_rank_row _ _ (by norm_num) _ (binaryPhysical_uniform hc) binary_branch_support
  · exact compress_to_exact_rank_row _ _ (by norm_num) _ (ternaryPhysical_uniform hc) ternary_branch_support
  · exact compress_to_exact_rank_row _ _ (by norm_num) _ (doublePhysical_uniform hc) paired_branch_support
  · exact compress_to_exact_rank_row _ _ (by norm_num) _ (physical_mixture6_uniform hc) manuscript_label6_support
  · exact compress_to_exact_rank_row _ _ (by norm_num) _ (physical_mixture12_uniform hc) manuscript_label12_support

#print axioms actual_rankRow_ensembles
end
end Vienna35.Thirteen
