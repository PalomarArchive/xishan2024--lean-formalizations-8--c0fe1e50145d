module
public import Vienna35.ThirteenWeightedChart

@[expose] public section
namespace Vienna35.Thirteen
noncomputable section
open scoped BigOperators Classical
open Matrix
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000

abbrev AllCutCertificates :=
  ∀ A ∈ cutLists, ∃ w : CutTriple, checkTriple (A,w) = true

theorem physical_mixture6_uniform (hc : AllCutCertificates) :
    CouplingEnsemble (physicalBranch6 ∘ label6) (fun _ => sqrtMass ((144 : ℝ)⁻¹)) := by
  intro S h x y
  have hs : S.card = 6 := h
  obtain ⟨w,hw⟩ := hc (cutList S) (cutList_in S hs)
  have hwgt : (∑ _ : Fin 144, Complex.ofReal ((144:ℝ)⁻¹)) = 1 := by
    norm_num [Finset.sum_const]
  have hg := graphTensor_uniform_decEq (mixture6B (cutList S)) (mixture6T (cutList S))
    (fun _ => Complex.ofReal ((144:ℝ)⁻¹)) hwgt (mixture6_cancel_of_check _ _ hw)
    (retainedChart6 S hs x) (retainedChart6 S hs y)
  rw [binary_ternary_cut_scalar] at hg
  refine chart_weighted_cut S (retainedChart6 S hs) (physicalBranch6 ∘ label6) _
    (fun _ => (144:ℝ)⁻¹) (by norm_num) x y (fun j => mixture6_physical_cut S hs j x y) _ ?_
  by_cases hxy : retainedChart6 S hs x = retainedChart6 S hs y <;>
    simpa only [hxy,ite_true,ite_false] using hg


theorem physical_mixture12_uniform (hc : AllCutCertificates) :
    CouplingEnsemble (physicalBranch12 ∘ label12) (fun _ => sqrtMass ((36 : ℝ)⁻¹)) := by
  intro S h x y
  have hs : S.card = 6 := h
  obtain ⟨w,hw⟩ := hc (cutList S) (cutList_in S hs)
  have hwgt : (∑ _ : Fin 36, Complex.ofReal ((36:ℝ)⁻¹)) = 1 := by
    norm_num [Finset.sum_const]
  have hg := graphTensor_uniform_decEq (mixture12B (cutList S)) (mixture12T (cutList S))
    (fun _ => Complex.ofReal ((36:ℝ)⁻¹)) hwgt (mixture12_cancel_of_check _ _ hw)
    (retainedChart12 S hs x) (retainedChart12 S hs y)
  rw [paired_ternary_cut_scalar] at hg
  refine chart_weighted_cut S (retainedChart12 S hs) (physicalBranch12 ∘ label12) _
    (fun _ => (36:ℝ)⁻¹) (by norm_num) x y (fun j => mixture12_physical_cut S hs j x y) _ ?_
  by_cases hxy : retainedChart12 S hs x = retainedChart12 S hs y <;>
    simpa only [hxy,ite_true,ite_false] using hg


theorem physical_mixture6_rank :
    (branchDensity label6 (fun _ => (144:ℝ)⁻¹) physicalBranch6).rank ≤ 24 :=
  (branchDensity_rank _ _ _).trans (le_of_eq manuscript_label6_support)

theorem physical_mixture12_rank :
    (branchDensity label12 (fun _ => (36:ℝ)⁻¹) physicalBranch12).rank ≤ 12 :=
  (branchDensity_rank _ _ _).trans (le_of_eq manuscript_label12_support)

theorem ame13_mul6_of_mother (hc : AllCutCertificates) {q : ℕ} (hq : 24 ≤ q)
    (mother : ∃ v : Config 14 q → ℂ, AME v) : ∃ v : Config 13 (6*q) → ℂ, AME v :=
  exists_ame_from_label6 hq physicalBranch6 (physical_mixture6_uniform hc) mother

theorem ame13_mul12_of_mother (hc : AllCutCertificates) {q : ℕ} (hq : 12 ≤ q)
    (mother : ∃ v : Config 14 q → ℂ, AME v) : ∃ v : Config 13 (12*q) → ℂ, AME v :=
  exists_ame_from_label12 hq physicalBranch12 (physical_mixture12_uniform hc) mother

#print axioms physical_mixture6_uniform
#print axioms physical_mixture12_uniform
#print axioms physical_mixture6_rank
#print axioms physical_mixture12_rank
#print axioms ame13_mul6_of_mother
#print axioms ame13_mul12_of_mother
end
end Vienna35.Thirteen
