module
public import Vienna35.FifteenBinaryDensity
public import Vienna35.FifteenBinarySeparationCert

@[expose] public section
namespace Vienna35.Fifteen

def cutMaskOfList (l : List (Fin 15)) : Nat :=
  l.foldr (fun i p => (2^i.val) ||| p) 0

noncomputable def cutMask (S : Finset (Fin 15)) : Nat := cutMaskOfList S.toList

theorem cutMaskOfList_bit (l : List (Fin 15)) (i : Fin 15) :
    (cutMaskOfList l).testBit i.val = true ↔ i ∈ l := by
  induction l with
  | nil => simp [cutMaskOfList]
  | cons j l h =>
    change ((2^j.val) ||| cutMaskOfList l).testBit i.val = true ↔ _
    rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,h,List.mem_cons]
    simp [Fin.val_inj,eq_comm]

theorem cutMask_bit (S : Finset (Fin 15)) (i : Fin 15) :
    (cutMask S).testBit i.val = true ↔ i ∈ S := by
  rw [cutMask,cutMaskOfList_bit,Finset.mem_toList]

theorem cutMaskOfList_bound (l : List (Fin 15)) : cutMaskOfList l < 32768 := by
  induction l with
  | nil => decide
  | cons j l h =>
    change 2^j.val ||| cutMaskOfList l < 2^15
    apply Nat.or_lt_two_pow
    · exact Nat.pow_lt_pow_right (by decide) j.isLt
    · exact h

theorem cutMask_bound (S : Finset (Fin 15)) : cutMask S < 32768 := cutMaskOfList_bound _

theorem cutMask_eq_iff {S T : Finset (Fin 15)} : cutMask S = cutMask T ↔ S = T := by
  constructor
  · intro h
    ext i
    rw [← cutMask_bit,← cutMask_bit,h]
  · aesop

theorem maskCut_cutMask_mem {S : Finset (Fin 15)} {i : Fin 15} :
    i ∈ maskCut (cutMask S) ↔ i ∈ S := by
  rw [maskCut,List.mem_filter]
  simp [cutMask_bit]

theorem maskCut_cutMask_card (S : Finset (Fin 15)) : (maskCut (cutMask S)).length = S.card := by
  have h : (maskCut (cutMask S)).toFinset = S := by
    ext i
    simp [maskCut_cutMask_mem]
  calc
    _ = (maskCut (cutMask S)).toFinset.card :=
      (List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _)).symm
    _ = _ := congrArg Finset.card h

theorem highBit_cutMask_false (S : Finset (Fin 15)) {i : Nat} (hi : 15 ≤ i) :
    (cutMask S).testBit i = false := by
  exact Nat.testBit_lt_two_pow (lt_of_lt_of_le (cutMask_bound S)
    (Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) hi))

theorem popMask_cutMask (S : Finset (Fin 15)) : popMask (cutMask S) = S.card := by
  let L := (List.range 15).filter (cutMask S).testBit
  have hL : L.toFinset = S.map ⟨Fin.val, Fin.val_injective⟩ := by
    ext i
    rw [List.mem_toFinset, List.mem_filter, Finset.mem_map]
    constructor
    · rintro ⟨hi,hb⟩
      exact ⟨⟨i,List.mem_range.mp hi⟩,(cutMask_bit S _).mp hb,rfl⟩
    · rintro ⟨j,hj,rfl⟩
      exact ⟨List.mem_range.mpr j.isLt,(cutMask_bit S j).mpr hj⟩
  have hn : L.Nodup := List.nodup_range.filter _
  change L.length = S.card
  rw [← List.toFinset_card_of_nodup hn,hL,Finset.card_map]

theorem indexedCosetSupports_bound :
    indexedCosetSupports.all (fun v => v < 32768) = true := by
  rw [indexedCosetSupports_eq]
  decide +kernel

theorem outsideEveryLogicalSupport_of_cutMask {S : Finset (Fin 15)} (hS : S.card = 7)
    (hn : cutMask S ∉ indexedCosetSupports) : outsideEveryLogicalSupport S := by
  intro v hv
  by_contra! h
  have hb : v < 32768 := of_decide_eq_true (List.all_eq_true.mp indexedCosetSupports_bound v hv)
  have hV : popMask v = 7 := by
    simpa using List.all_eq_true.mp indexedCosetSupports_seven.2.2 v hv
  have hsub : v &&& cutMask S = v := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    by_cases hi : i < 15
    · by_cases hS' : (⟨i,hi⟩ : Fin 15) ∈ S
      · simp [(cutMask_bit S ⟨i,hi⟩).mpr hS']
      · have hh := h ⟨i,hi⟩ hS'
        have he : v.testBit i = false := by simpa using hh
        simp [he]
    · have he := Nat.testBit_lt_two_pow (lt_of_lt_of_le hb
          (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega) : 2^15 ≤ 2^i))
      simp [he]
  have he := eq_of_submask_popMask hsub (cutMask_bound S)
    (hV.trans ((popMask_cutMask S).trans hS).symm)
  exact hn (he ▸ hv)

#print axioms Vienna35.Fifteen.outsideEveryLogicalSupport_of_cutMask
end Vienna35.Fifteen
