module
public import Vienna35.FifteenCutTransport

@[expose] public section
namespace Vienna35.Fifteen

theorem rotMask_bit (m i k : Nat) (hm : m < 32768) (hi : i < 15) (hk : k < 15) :
    (rotMask k m).testBit i = m.testBit ((i+15-k)%15) := by
  simp only [rotMask,Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_shiftRight]
  have hmask : (32767 : Nat).testBit i = true := by
    change (2^15-1 : Nat).testBit i = true
    rw [Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hi
  rw [hmask,Bool.and_true]
  by_cases h : k ≤ i
  · have he : (i+15-k)%15 = i-k := by omega
    have hp : 2^15 ≤ (2 : Nat)^(15-k+i) := Nat.pow_le_pow_right (by decide) (by omega)
    have hz := Nat.testBit_lt_two_pow (lt_of_lt_of_le hm hp)
    simp [h,he,hz]
  · have he : (i+15-k)%15 = 15-k+i := by omega
    simp [h,he]

theorem cutMask_rotated (a : Fin 15) (S : Finset (Fin 15)) :
    cutMask (rotatedCut a S) = rotMask a.val (cutMask S) := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 15
  · let j : Fin 15 := ⟨i,hi⟩
    let z := (rotation a).symm j
    have hrot : rotation a z = j := (rotation a).apply_symm_apply _
    have hval : (z.val+a.val)%15 = i := by
      simpa [j,rotation,Fin.val_add] using congrArg Fin.val hrot
    have he : (i+15-a.val)%15 = z.val := by
      have := z.isLt
      have := a.isLt
      omega
    rw [rotMask_bit _ _ _ (cutMask_bound S) hi a.isLt,he]
    apply Bool.eq_iff_iff.mpr
    change ((cutMask (rotatedCut a S)).testBit j.val = true) ↔ _
    rw [cutMask_bit,cutMask_bit,←hrot,mem_rotatedCut]
  · rw [highBit_cutMask_false _ (by omega)]
    simp only [rotMask,Nat.testBit_and]
    have hmask : (32767 : Nat).testBit i = false := by
      change (2^15-1 : Nat).testBit i = false
      rw [Nat.testBit_two_pow_sub_one]
      exact decide_eq_false hi
    simp [hmask]

#print axioms Vienna35.Fifteen.cutMask_rotated
end Vienna35.Fifteen
