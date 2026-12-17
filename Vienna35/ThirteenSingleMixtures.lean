module
public import Vienna35.ThirteenSingleCharts
public import Vienna35.ThirteenMixtures

@[expose] public section
namespace Vienna35.Thirteen
noncomputable section
open scoped BigOperators Classical
open Matrix
set_option maxHeartbeats 2000000

theorem singleCut_uniform_abstract
    {F A B J : Type} [Field F] [Fintype F] [Fintype A] [Fintype B] [Fintype J]
    (D : GraphCutState F A B J) (w : J → ℂ) (hw : ∑ j, w j = 1)
    (hcancel : ∀ d : A → F, d ≠ 0 → D.cut *ᵥ d = 0 →
      (∑ j, w j * D.phase.χ (dotProduct (D.za j) d)) = 0)
    (a b : A → F) :
    (∑ j, w j * crossReduction (D.state j) (D.state j) a b) =
      if a = b then D.norm * star D.norm * (Fintype.card (B → F) : ℂ) else 0 := by
  simp_rw [GraphCutState.cross]
  by_cases h : a = b
  · subst b
    simp only [sub_self,mulVec_zero,ite_true,dotProduct_zero,D.phase.zero,mul_one,GraphCutState.base]
    rw [← Finset.sum_mul,hw,one_mul]
  · rw [ite_eq_right h]
    by_cases hK : D.cut *ᵥ (a-b) = 0
    · simp only [hK,ite_true]
      calc
        _ = D.base a b * ∑ j, w j * D.phase.χ (dotProduct (D.za j) (a-b)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j _
          ring
        _ = 0 := by rw [hcancel _ (sub_ne_zero.mpr h) hK,mul_zero]
    · simp [hK]

theorem singleCut_uniform_decEq
    {F A B J : Type} [Field F] [Fintype F] [Fintype A] [Fintype B] [Fintype J] [DecidableEq B]
    (D : GraphCutState F A B J) (w : J → ℂ) (hw : ∑ j, w j = 1)
    (hcancel : ∀ d : A → F, d ≠ 0 → D.cut *ᵥ d = 0 →
      (∑ j, w j * D.phase.χ (dotProduct (D.za j) d)) = 0)
    (a b : A → F) :
    (∑ j, w j * crossReduction (D.state j) (D.state j) a b) =
      if a = b then D.norm * star D.norm * (Fintype.card (B → F) : ℂ) else 0 := by
  have hh := singleCut_uniform_abstract D w hw hcancel a b
  have he : (@Pi.instFintype B (fun _ => F) (Classical.decEq B) _ _) =
    (inferInstance : Fintype (B → F)) := Subsingleton.elim _ _
  rw [he] at hh
  exact hh

theorem singlePhysical_uniform (q : ℕ) [Fact q.Prime] {r : ℕ} {J : Type} [Fintype J]
    (G : Fin 13 → Fin 13 → ZMod q) (L : Fin r → Fin 13 → ZMod q)
    (hG : ∀ i j, G i j = G j i) (lab : J → ℕ) (c : ℝ)
    (hc : 0 ≤ c) (hw : ∑ _ : J, Complex.ofReal c = 1)
    (hcert : ∀ A ∈ cutLists, ∃ w, check (singleCut A G) (singleLabels A L) w = true)
    (hcancel : ∀ b : Fin r → ZMod q, b ≠ 0 → ∀ x : ZMod q, x ≠ 0 →
      (∑ j, Complex.ofReal c * (primePhase q).χ (x * dotProduct b (digits q r (lab j)))) = 0) :
    CouplingEnsemble (singlePhysicalGraph q G L ∘ lab) (fun _ => sqrtMass c) := by
  intro S h x y
  have hs : S.card = 6 := h
  obtain ⟨w,hh⟩ := hcert (cutList S) (cutList_in S hs)
  let D := singleCutState q (cutList S) G L lab
  have hd : ∀ d : Fin 6 → ZMod q, d ≠ 0 → D.cut *ᵥ d = 0 →
      (∑ j, Complex.ofReal c * D.phase.χ (dotProduct (D.za j) d)) = 0 := by
    intro d hn hz
    obtain ⟨hd,_,u,hu,hz⟩ := checked_null_response hh hz hn
    have ht (j : J) : dotProduct (D.za j) d =
        u * dotProduct (digits q r w.response) (digits q r (lab j)) := hz _
    simp_rw [ht]
    exact hcancel _ hd _ hu
  have hhG := singleCut_uniform_decEq D (fun _ => Complex.ofReal c) hw hd (graphXChart q S hs x) (graphXChart q S hs y)
  change (∑ j, Complex.ofReal c * crossReduction (D.state j) (D.state j)
      (graphXChart q S hs x) (graphXChart q S hs y)) = _ at hhG
  have hnorm : D.norm * star D.norm * ↑(Fintype.card (Fin 7 → ZMod q)) =
      (↑(q^6 : ℕ) : ℂ)⁻¹ := by
    simp only [D,singleCutState,Fintype.card_pi_const,ZMod.card]
    exact graphNormal_cut_value q 13 6 7 (Fact.out : q.Prime).ne_zero rfl
  rw [hnorm] at hhG
  refine chart_weighted_cut S (graphXChart q S hs) (singlePhysicalGraph q G L ∘ lab) _
    (fun _ => c) (fun _ => hc) x y
    (fun j => singleGraph_branch_cut q G L hG lab S hs j x y) _ ?_
  by_cases hxy : graphXChart q S hs x = graphXChart q S hs y <;>
    simpa only [hxy,ite_true,ite_false,D] using hhG


theorem doublePhysical_uniform (hc : AllCutCertificates) :
    CouplingEnsemble (doublePhysicalGraph ∘ (fun j : Fin 36 => (label12 j).1))
      (fun _ => sqrtMass ((36:ℝ)⁻¹)) := by
  intro S h x y
  have hs : S.card = 6 := h
  obtain ⟨w,hh⟩ := hc (cutList S) (cutList_in S hs)
  have hB : check (pairCut (cutList S)) (pairLabels (cutList S)) w.pair = true := by
    simp only [checkTriple,Bool.and_eq_true] at hh
    exact hh.1.1.2
  let D := mixture12B (cutList S)
  have hd : ∀ d : Fin 12 → ZMod 2, d ≠ 0 → D.cut *ᵥ d = 0 →
      (∑ j, Complex.ofReal ((36:ℝ)⁻¹) * D.phase.χ (dotProduct (D.za j) d)) = 0 := by
    intro d hn hz
    obtain ⟨hd,_,u,hu,hz⟩ := checked_null_response hB hz hn
    have ht (j : Fin 36) : dotProduct (D.za j) d =
        u * dotProduct (digits 2 2 w.pair.response) (digits 2 2 (label12 j).1) := hz _
    simp_rw [ht]
    exact cancel_label12_pair _ _ hd _ hu
  have hw : (∑ _ : Fin 36, Complex.ofReal ((36 : ℝ)⁻¹)) = 1 := by norm_num [Finset.sum_const]
  have hhG := singleCut_uniform_decEq D (fun _ => Complex.ofReal ((36:ℝ)⁻¹)) hw hd
    (graphPairXChart S hs x) (graphPairXChart S hs y)
  change (∑ j, Complex.ofReal ((36:ℝ)⁻¹) * crossReduction (D.state j) (D.state j)
      (graphPairXChart S hs x) (graphPairXChart S hs y)) = _ at hhG
  have hnorm : D.norm * star D.norm * ↑(Fintype.card (Fin 14 → ZMod 2)) =
      (↑(4^6 : ℕ) : ℂ)⁻¹ := by
    simp only [D,mixture12B,pairCutState,Fintype.card_pi_const,ZMod.card]
    exact graphNormal_cut_value 2 26 12 14 (by decide) rfl
  rw [hnorm] at hhG
  refine chart_weighted_cut S (graphPairXChart S hs)
    (doublePhysicalGraph ∘ (fun j : Fin 36 => (label12 j).1)) _
    (fun _ => (36:ℝ)⁻¹) (by norm_num) x y
    (fun j => pairGraph_branch_cut (fun j : Fin 36 => (label12 j).1) S hs j x y) _ ?_
  by_cases hxy : graphPairXChart S hs x = graphPairXChart S hs y <;>
    simpa only [hxy,ite_true,ite_false,D,mixture12B] using hhG


theorem binaryPhysical_uniform (hc : AllCutCertificates) :
    CouplingEnsemble (singlePhysicalGraph 2 binaryGraph binaryLabels ∘ (fun j : Fin 144 => (label6 j).1))
      (fun _ => sqrtMass ((144:ℝ)⁻¹)) :=
  singlePhysical_uniform 2 binaryGraph binaryLabels binaryGraph_symmetric
    (fun j : Fin 144 => (label6 j).1) _ (by norm_num) (by norm_num [Finset.sum_const])
    (fun A ha => by
      obtain ⟨w,hw⟩ := hc A ha
      simp only [checkTriple,Bool.and_eq_true] at hw
      exact ⟨w.binary,hw.1.1.1.1⟩)
    (cancel_label6_binary _)

theorem ternaryPhysical_uniform (hc : AllCutCertificates) :
    CouplingEnsemble (singlePhysicalGraph 3 ternaryGraph ternaryLabels ∘ (fun j : Fin 144 => (label6 j).2))
      (fun _ => sqrtMass ((144:ℝ)⁻¹)) :=
  singlePhysical_uniform 3 ternaryGraph ternaryLabels ternaryGraph_symmetric
    (fun j : Fin 144 => (label6 j).2) _ (by norm_num) (by norm_num [Finset.sum_const])
    (fun A ha => by
      obtain ⟨w,hw⟩ := hc A ha
      simp only [checkTriple,Bool.and_eq_true] at hw
      exact ⟨w.ternary,hw.1.1.1.2⟩)
    (cancel_label6_ternary _)

theorem binary_branch_support : (branchSupport fun j : Fin 144 => (label6 j).1).card = 16 := by
  decide +kernel

theorem ternary_branch_support : (branchSupport fun j : Fin 144 => (label6 j).2).card = 9 := by
  decide +kernel

theorem paired_branch_support : (branchSupport fun j : Fin 36 => (label12 j).1).card = 4 := by
  decide +kernel

theorem ame13_mul2_of_mother (hc : AllCutCertificates) {q : ℕ} (hq : 16 ≤ q)
    (mother : ∃ v : Config 14 q → ℂ, AME v) : ∃ v : Config 13 (2*q) → ℂ, AME v :=
  exists_ame_from_repeated_branches (by decide) (by decide) (by omega)
    (fun j : Fin 144 => (label6 j).1) (fun _ => (144:ℝ)⁻¹) (by norm_num)
    (singlePhysicalGraph 2 binaryGraph binaryLabels) (binaryPhysical_uniform hc)
    (by rw [binary_branch_support]; exact hq) mother

theorem ame13_mul3_of_mother (hc : AllCutCertificates) {q : ℕ} (hq : 9 ≤ q)
    (mother : ∃ v : Config 14 q → ℂ, AME v) : ∃ v : Config 13 (3*q) → ℂ, AME v :=
  exists_ame_from_repeated_branches (by decide) (by decide) (by omega)
    (fun j : Fin 144 => (label6 j).2) (fun _ => (144:ℝ)⁻¹) (by norm_num)
    (singlePhysicalGraph 3 ternaryGraph ternaryLabels) (ternaryPhysical_uniform hc)
    (by rw [ternary_branch_support]; exact hq) mother

theorem ame13_mul4_of_mother (hc : AllCutCertificates) {q : ℕ} (hq : 4 ≤ q)
    (mother : ∃ v : Config 14 q → ℂ, AME v) : ∃ v : Config 13 (4*q) → ℂ, AME v :=
  exists_ame_from_repeated_branches (by decide) (by decide) (by omega)
    (fun j : Fin 36 => (label12 j).1) (fun _ => (36:ℝ)⁻¹) (by norm_num)
    doublePhysicalGraph (doublePhysical_uniform hc)
    (by rw [paired_branch_support]; exact hq) mother

#print axioms ame13_mul2_of_mother
#print axioms ame13_mul3_of_mother
#print axioms ame13_mul4_of_mother
end
end Vienna35.Thirteen
