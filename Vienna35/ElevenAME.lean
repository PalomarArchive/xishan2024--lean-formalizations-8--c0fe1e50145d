module
public import Vienna35.ElevenPhysicalState
public import Vienna35.ElevenPackedSound
public import Vienna35.OddCoupling

@[expose] public section
namespace Vienna35.Eleven
noncomputable section
open scoped BigOperators Classical Matrix
open Matrix
set_option maxHeartbeats 1500000
local instance finalFin6DecEq : DecidableEq (Fin 6) := Classical.decEq _
local instance finalFin5DecEq : DecidableEq (Fin 5) := Classical.decEq _

def retainedAlphabet (S : Finset (Fin 11)) (h : S.card = 5) :
    LocalConfig 12 S ≃ (Fin 5 → F3) × (Fin 5 → F4) :=
  (Equiv.arrowCongr (indexCut S h).symm toFin12.symm).trans
    (Equiv.arrowProdEquivProdArrow _ _ _)

def tracedAlphabet (S : Finset (Fin 11)) (h : S.card = 5) :
    ComplementConfig 12 S ≃ (Fin 6 → F3) × (Fin 6 → F4) :=
  let ex : Fin 6 ≃ {i : Fin 11 // i ∉ S} :=
    (indexCut Sᶜ (by simp [Finset.card_compl,h])).trans
      (Equiv.subtypeEquivRight fun _ => Finset.mem_compl)
  (Equiv.arrowCongr ex.symm toFin12.symm).trans (Equiv.arrowProdEquivProdArrow _ _ _)

theorem physical_A_M_E_cut (S : Finset (Fin 11)) (h : S.card = 5) :
    cutDensity ameVector S = ((((12^S.card : Nat) : ℂ))⁻¹) • 1 := by
  let L := retainedAlphabet S h
  let R := tracedAlphabet S h
  have hf (a : LocalConfig 12 S) (b : ComplementConfig 12 S) :
      ameVector ((cutEquiv S).symm (a,b)) =
        localState manuscriptPhase (cutList S) (L a, R b) := by
    unfold ameVector
    rw [physicalState_split S h]
    congr 1
    apply Prod.ext <;> apply Prod.ext
    · funext i
      simp [exposeCut,L,retainedAlphabet,Equiv.arrowCongr,
        ← indexCut_retained S h i, cutEquiv, Equiv.piEquivPiSubtypeProd_symm_apply]
    · funext i
      simp [exposeCut,L,retainedAlphabet,Equiv.arrowCongr,
        ← indexCut_retained S h i, cutEquiv, Equiv.piEquivPiSubtypeProd_symm_apply]
    · funext i
      have hh : Sᶜ.card = 6 := by simp [Finset.card_compl,h]
      have hn : ((indexCut Sᶜ hh i).val) ∉ S := Finset.mem_compl.mp (indexCut Sᶜ hh i).property
      simp [exposeCut,R,tracedAlphabet,Equiv.arrowCongr, hn, Equiv.subtypeEquivRight,
        ← indexCut_traced S h i, cutEquiv, Equiv.piEquivPiSubtypeProd_symm_apply]
      rfl
    · funext i
      have hh : Sᶜ.card = 6 := by simp [Finset.card_compl,h]
      have hn : ((indexCut Sᶜ hh i).val) ∉ S := Finset.mem_compl.mp (indexCut Sᶜ hh i).property
      simp [exposeCut,R,tracedAlphabet,Equiv.arrowCongr, hn, Equiv.subtypeEquivRight,
        ← indexCut_traced S h i, cutEquiv, Equiv.piEquivPiSubtypeProd_symm_apply]
      rfl
  ext a a'
  simp only [cutDensity,reduction,Function.comp_apply,hf]
  rw [Equiv.sum_comp R (fun b => localState manuscriptPhase (cutList S) (L a,b) *
    star (localState manuscriptPhase (cutList S) (L a',b)))]
  change crossReduction (localState manuscriptPhase (cutList S))
    (localState manuscriptPhase (cutList S)) (L a) (L a') = _
  rw [localState_uniform_all manuscriptPhase (cutList_in S h)]
  by_cases ha : a = a' <;> norm_num [ha,L.injective.eq_iff,h]

theorem ame11_12 : AME ameVector := by
  have hcards : 0 < (Finset.univ.powersetCard 5 : Finset (Finset (Fin 11))).card := by
    rw [Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]
    decide
  obtain ⟨S,hS⟩ := Finset.card_pos.mp hcards
  exact ⟨unit_of_cutDensity (by decide) ameVector S
    (physical_A_M_E_cut S (Finset.mem_powersetCard.mp hS).2), physical_A_M_E_cut⟩

#print axioms Vienna35.Eleven.ame11_12
end
end Vienna35.Eleven
