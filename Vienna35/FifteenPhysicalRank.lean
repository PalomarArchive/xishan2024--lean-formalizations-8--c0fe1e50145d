module
public import Vienna35.FifteenCutTransport
public import Vienna35.FifteenGraphRankCheck

@[expose] public section
namespace Vienna35.Fifteen
open Matrix
open scoped Matrix BigOperators Classical

def graphLabelCoeff (g : GraphInput) (i : Fin g.labels.length) (j : Fin 15) : Nat :=
  ((g.labels[i.val]?.getD [])[j.val]?.getD 0)

def physicalLabels {F : Type*} (g : GraphInput) (decode : Nat → F) (S : Finset (Fin 15)) :
    Matrix (Fin g.labels.length) ↥S F :=
  Matrix.of fun i j => decode (graphLabelCoeff g i j.val)

def KernelResponse {F : Type*} [Field F] (g : GraphInput) (decode : Nat → F)
    (S : Finset (Fin 15)) : Prop :=
  ∀ d : ↥S → F, d ≠ 0 → physicalCut g decode S *ᵥ d = 0 →
    physicalLabels g decode S *ᵥ d ≠ 0

theorem kernelResponse_of_injective {F : Type*} [Field F] {g : GraphInput} {decode : Nat → F}
    {S : Finset (Fin 15)} (h : Function.Injective (physicalCut g decode S).mulVec) :
    KernelResponse g decode S := by
  intro d hd hm _
  exact hd (h (hm.trans (Matrix.mulVec_zero _).symm))

theorem checked_deficient_kernelResponse {F : Type*} [Field F] [DecidableEq F]
    {g : GraphInput} {decode : Nat → F} {S : Finset (Fin 15)} {c : GraphCutCert}
    (hS : S.card = 7) (hc : c.anchor < 7)
    (h : checkGraphRank g decode (cutMask S) c = true) :
    KernelResponse g decode S := by
  obtain ⟨w,_,hwL,hlin⟩ := (checkGraphRank_sound h).2 hc
  let eA : Fin 7 ≃ ↥S := PureCuts.idxCut S hS
  have hB : Sᶜ.card = 8 := by rw [Finset.card_compl]; simp [hS]
  let eB : Fin 8 ≃ {i : Fin 15 // i ∉ S} :=
    (PureCuts.idxCut Sᶜ hB).trans (Equiv.subtypeEquivRight fun _ => Finset.mem_compl)
  have heA (j : Fin 7) : (eA j).val = kept (maskCut (cutMask S)) j := by
    rw [maskCut_eq_cutWord]
    exact PureCuts.idxCut_val S hS j
  have heB (i : Fin 8) : (eB i).val = traced (maskCut (cutMask S)) i := by
    rw [maskCut_eq_cutWord]
    change (PureCuts.idxCut _ hB i).val = PureCuts.codeIndex (PureCuts.complementWord (PureCuts.cutWord S)) i
    rw [PureCuts.complementWord_cutWord]
    exact PureCuts.idxCut_val _ hB i
  have hm (x : ↥S → F) (i : Fin 8) :
      (graphCut g decode (maskCut (cutMask S)) *ᵥ (x ∘ eA)) i =
        (physicalCut g decode S *ᵥ x) (eB i) := by
    simp only [Matrix.mulVec,dotProduct,physicalCut,graphCutMatrix]
    rw [← Equiv.sum_comp eA]
    apply Finset.sum_congr rfl
    intro j _
    simp [graphCut,heA,heB, Function.comp_apply]
  have hL (x : ↥S → F) (i : Fin g.labels.length) :
      (labelCut g decode (maskCut (cutMask S)) *ᵥ (x ∘ eA)) i =
        (physicalLabels g decode S *ᵥ x) i := by
    simp only [Matrix.mulVec,dotProduct,physicalLabels]
    rw [← Equiv.sum_comp eA]
    apply Finset.sum_congr rfl
    intro j _
    simp [labelCut,graphLabelCoeff,heA, Function.comp_apply]
  intro d hd hk hl
  have hn : graphCut g decode (maskCut (cutMask S)) *ᵥ (d ∘ eA) = 0 := by
    funext i
    rw [hm,hk]
    rfl
  have hz : labelCut g decode (maskCut (cutMask S)) *ᵥ (d ∘ eA) = 0 := by
    funext i
    rw [hL,hl]
  obtain ⟨v,hv⟩ := hlin _ hn
  rw [hv,Matrix.mulVec_smul] at hz
  rcases smul_eq_zero.mp hz with hv0|hw0
  · apply hd
    funext i
    simpa [Function.comp_apply,hv0] using congrFun hv (eA.symm i)
  · exact hwL hw0

#print axioms Vienna35.Fifteen.checked_deficient_kernelResponse
end Vienna35.Fifteen
