module
public import Vienna35.FifteenClassQ4
public import Vienna35.FifteenClassQ3
public import Vienna35.FifteenClassQ5
public import Vienna35.FifteenClassQ3B
public import Vienna35.FifteenClassQ5B

@[expose] public section
namespace Vienna35.Fifteen

set_option maxRecDepth 10000
set_option maxHeartbeats 15000000

theorem q4_q3_masks_disjoint_check :
    Q4BadMasks.all (fun m => !(Q3BadBits.testBit m)) = true := by decide +kernel

theorem q4_q5_masks_disjoint_check :
    Q4BadMasks.all (fun m => !(Q5BadBits.testBit m)) = true := by decide +kernel

theorem q3_q5_masks_disjoint_check :
    Q3BadMasks.all (fun m => !(Q5BadBits.testBit m)) = true := by decide +kernel

theorem q3b_q5b_masks_disjoint_check :
    Q3BBadMasks.all (fun m => !(Q5BBadBits.testBit m)) = true := by decide +kernel

theorem binary_q3b_masks_disjoint_check :
    indexedCosetSupports.all (fun m => !(Q3BBadBits.testBit m)) = true := by
  rw [indexedCosetSupports_eq]
  decide +kernel

theorem binary_q5b_masks_disjoint_check :
    indexedCosetSupports.all (fun m => !(Q5BBadBits.testBit m)) = true := by
  rw [indexedCosetSupports_eq]
  decide +kernel

theorem maskLists_disjoint_of_checks {A B : List Nat} {code : Nat}
    (hb : code = encodeOrbitRepresentatives B)
    (ht : A.all (fun m => !(code.testBit m)) = true) {m : Nat}
    (hm : m ∈ A) (hn : m ∈ B) : False := by
  have he := List.all_eq_true.mp ht m hm
  have hz : code.testBit m = true := by rw [hb,encodeOrbitRepresentatives_bit]; exact hn
  simp [hz] at he

theorem main_exception_masks_disjoint (m : Nat) :
    ¬(m∈Q4BadMasks ∧ m∈Q3BadMasks) ∧ ¬(m∈Q4BadMasks ∧ m∈Q5BadMasks) ∧
    ¬(m∈Q3BadMasks ∧ m∈Q5BadMasks) :=
  ⟨fun h => maskLists_disjoint_of_checks Q3BadBits_eq q4_q3_masks_disjoint_check h.1 h.2,
   fun h => maskLists_disjoint_of_checks Q5BadBits_eq q4_q5_masks_disjoint_check h.1 h.2,
   fun h => maskLists_disjoint_of_checks Q5BadBits_eq q3_q5_masks_disjoint_check h.1 h.2⟩

theorem binary_exception_masks_disjoint (m : Nat) :
    ¬(m∈indexedCosetSupports ∧ m∈Q3BBadMasks) ∧ ¬(m∈indexedCosetSupports ∧ m∈Q5BBadMasks) ∧
    ¬(m∈Q3BBadMasks ∧ m∈Q5BBadMasks) :=
  ⟨fun h => maskLists_disjoint_of_checks Q3BBadBits_eq binary_q3b_masks_disjoint_check h.1 h.2,
   fun h => maskLists_disjoint_of_checks Q5BBadBits_eq binary_q5b_masks_disjoint_check h.1 h.2,
   fun h => maskLists_disjoint_of_checks Q5BBadBits_eq q3b_q5b_masks_disjoint_check h.1 h.2⟩

#print axioms Vienna35.Fifteen.main_exception_masks_disjoint
#print axioms Vienna35.Fifteen.binary_exception_masks_disjoint
end Vienna35.Fifteen
