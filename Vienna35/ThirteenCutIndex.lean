module
public import Vienna35.ThirteenCutData
public import Mathlib.Data.List.NodupEquivFin

@[expose] public section
namespace Vienna35.Thirteen

def cutList (S : Finset (Fin 13)) : List (Fin 13) :=
  (List.finRange 13).filter (fun x => decide (x ∈ S))

theorem cutList_nodup (S : Finset (Fin 13)) : (cutList S).Nodup :=
  (List.nodup_finRange 13).filter _

@[simp] theorem cutList_mem {S : Finset (Fin 13)} {i : Fin 13} :
    i ∈ cutList S ↔ i ∈ S := by
  simp [cutList]

theorem cutList_length (S : Finset (Fin 13)) : (cutList S).length = S.card := by
  rw [← List.toFinset_card_of_nodup (cutList_nodup S)]
  congr 1
  ext j
  simp

theorem cutList_in (S : Finset (Fin 13)) (hs : S.card = 6) : cutList S ∈ cutLists := by
  apply List.mem_sublistsLen.mpr
  exact ⟨List.filter_sublist, (cutList_length S).trans hs⟩

theorem complement_list (S : Finset (Fin 13)) :
    (List.finRange 13).filter (fun b => ! (cutList S).contains b) = cutList Sᶜ := by
  apply List.filter_congr
  intro i hi
  simp

def indexCut (S : Finset (Fin 13)) {k : Nat} (h : S.card = k) : Fin k ≃ ↥S :=
  (finCongr ((cutList_length S).trans h).symm).trans
    ((List.Nodup.getEquiv (cutList S) (cutList_nodup S)).trans
      (Equiv.subtypeEquivRight fun _ => cutList_mem))

theorem indexCut_retained (S : Finset (Fin 13)) (h : S.card = 6) (i : Fin 6) :
    (indexCut S h i).val = retained (cutList S) i := by
  have hlt : i.val < (cutList S).length := by simp [cutList_length,h]
  simp [indexCut, retained, List.Nodup.getEquiv, hlt]

theorem indexCut_traced (S : Finset (Fin 13)) (h : S.card = 6) (i : Fin 7) :
    (indexCut Sᶜ (k:=7) (by simp [Finset.card_compl,h]) i).val = traced (cutList S) i := by
  rw [traced, complement_list S]
  have hk : Sᶜ.card = 7 := by simp [Finset.card_compl,h]
  have hlt : i.val < (cutList Sᶜ).length := by simp [cutList_length,hk]
  simp [indexCut, List.Nodup.getEquiv, hlt]

end Vienna35.Thirteen
