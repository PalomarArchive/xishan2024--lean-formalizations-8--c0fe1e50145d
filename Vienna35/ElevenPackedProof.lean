module
public import Vienna35.ElevenPackedData

@[expose] public section
namespace Vienna35.Eleven

def zipCuts := cutLists.zip packedCuts

def verifyPackPair (q : List (Fin 11) × PackedCut) : Bool := checkPacked q.1 q.2

theorem all_take_drop {α : Type*} {L : List α} {p : α → Bool} {c : Nat}
    (h₁ : (L.take c).all p = true) (h₂ : (L.drop c).all p = true) : L.all p = true := by
  have h := congrArg (fun s => s.all p) (List.take_append_drop c L)
  rw [List.all_append,h₁,h₂] at h
  exact h.symm

set_option maxRecDepth 20000
set_option maxHeartbeats 12000000
set_option Elab.async false

private theorem verify_0 : ((zipCuts.drop 0).take 14).all verifyPackPair = true := by
  decide +kernel

private theorem verify_1 : ((zipCuts.drop 14).take 14).all verifyPackPair = true := by
  decide +kernel

private theorem verify_2 : ((zipCuts.drop 28).take 14).all verifyPackPair = true := by
  decide +kernel

private theorem verify_3 : ((zipCuts.drop 42).take 14).all verifyPackPair = true := by
  decide +kernel

private theorem verify_4 : ((zipCuts.drop 56).take 14).all verifyPackPair = true := by
  decide +kernel

private theorem verify_5 : ((zipCuts.drop 70).take 14).all verifyPackPair = true := by
  decide +kernel

private theorem verify_6 : ((zipCuts.drop 84).take 14).all verifyPackPair = true := by
  decide +kernel

private theorem verify_7 : ((zipCuts.drop 98).take 14).all verifyPackPair = true := by
  decide +kernel

private theorem verify_8 : ((zipCuts.drop 112).take 14).all verifyPackPair = true := by
  decide +kernel

private theorem verify_9 : ((zipCuts.drop 126).take 14).all verifyPackPair = true := by
  decide +kernel

private theorem verify_10 : ((zipCuts.drop 140).take 14).all verifyPackPair = true := by
  decide +kernel

private theorem verify_11 : ((zipCuts.drop 154).take 14).all verifyPackPair = true := by
  decide +kernel

private theorem verify_12 : ((zipCuts.drop 168).take 14).all verifyPackPair = true := by
  decide +kernel

private theorem verify_13 : ((zipCuts.drop 182).take 14).all verifyPackPair = true := by
  decide +kernel

private theorem verify_14 : ((zipCuts.drop 196).take 14).all verifyPackPair = true := by
  decide +kernel

private theorem verify_15 : ((zipCuts.drop 210).take 14).all verifyPackPair = true := by
  decide +kernel

private theorem verify_16 : ((zipCuts.drop 224).take 14).all verifyPackPair = true := by
  decide +kernel

private theorem verify_17 : ((zipCuts.drop 238).take 14).all verifyPackPair = true := by
  decide +kernel

private theorem verify_18 : ((zipCuts.drop 252).take 14).all verifyPackPair = true := by
  decide +kernel

private theorem verify_19 : ((zipCuts.drop 266).take 14).all verifyPackPair = true := by
  decide +kernel

private theorem verify_20 : ((zipCuts.drop 280).take 14).all verifyPackPair = true := by
  decide +kernel

private theorem verify_21 : ((zipCuts.drop 294).take 14).all verifyPackPair = true := by
  decide +kernel

private theorem verify_22 : ((zipCuts.drop 308).take 14).all verifyPackPair = true := by
  decide +kernel

private theorem verify_23 : ((zipCuts.drop 322).take 14).all verifyPackPair = true := by
  decide +kernel

private theorem verify_24 : ((zipCuts.drop 336).take 14).all verifyPackPair = true := by
  decide +kernel

private theorem verify_25 : ((zipCuts.drop 350).take 14).all verifyPackPair = true := by
  decide +kernel

private theorem verify_26 : ((zipCuts.drop 364).take 14).all verifyPackPair = true := by
  decide +kernel

private theorem verify_27 : ((zipCuts.drop 378).take 14).all verifyPackPair = true := by
  decide +kernel

private theorem verify_28 : ((zipCuts.drop 392).take 14).all verifyPackPair = true := by
  decide +kernel

private theorem verify_29 : ((zipCuts.drop 406).take 14).all verifyPackPair = true := by
  decide +kernel

private theorem verify_30 : ((zipCuts.drop 420).take 14).all verifyPackPair = true := by
  decide +kernel

private theorem verify_31 : ((zipCuts.drop 434).take 14).all verifyPackPair = true := by
  decide +kernel

private theorem verify_32 : ((zipCuts.drop 448).take 14).all verifyPackPair = true := by
  decide +kernel

private theorem verify_boundary : (zipCuts.drop 462).all verifyPackPair = true := by
  decide +kernel

private theorem tail_32 : (zipCuts.drop 448).all verifyPackPair = true :=
  all_take_drop verify_32 (by simpa only [List.drop_drop] using verify_boundary)

private theorem tail_31 : (zipCuts.drop 434).all verifyPackPair = true :=
  all_take_drop verify_31 (by simpa only [List.drop_drop] using tail_32)

private theorem tail_30 : (zipCuts.drop 420).all verifyPackPair = true :=
  all_take_drop verify_30 (by simpa only [List.drop_drop] using tail_31)

private theorem tail_29 : (zipCuts.drop 406).all verifyPackPair = true :=
  all_take_drop verify_29 (by simpa only [List.drop_drop] using tail_30)

private theorem tail_28 : (zipCuts.drop 392).all verifyPackPair = true :=
  all_take_drop verify_28 (by simpa only [List.drop_drop] using tail_29)

private theorem tail_27 : (zipCuts.drop 378).all verifyPackPair = true :=
  all_take_drop verify_27 (by simpa only [List.drop_drop] using tail_28)

private theorem tail_26 : (zipCuts.drop 364).all verifyPackPair = true :=
  all_take_drop verify_26 (by simpa only [List.drop_drop] using tail_27)

private theorem tail_25 : (zipCuts.drop 350).all verifyPackPair = true :=
  all_take_drop verify_25 (by simpa only [List.drop_drop] using tail_26)

private theorem tail_24 : (zipCuts.drop 336).all verifyPackPair = true :=
  all_take_drop verify_24 (by simpa only [List.drop_drop] using tail_25)

private theorem tail_23 : (zipCuts.drop 322).all verifyPackPair = true :=
  all_take_drop verify_23 (by simpa only [List.drop_drop] using tail_24)

private theorem tail_22 : (zipCuts.drop 308).all verifyPackPair = true :=
  all_take_drop verify_22 (by simpa only [List.drop_drop] using tail_23)

private theorem tail_21 : (zipCuts.drop 294).all verifyPackPair = true :=
  all_take_drop verify_21 (by simpa only [List.drop_drop] using tail_22)

private theorem tail_20 : (zipCuts.drop 280).all verifyPackPair = true :=
  all_take_drop verify_20 (by simpa only [List.drop_drop] using tail_21)

private theorem tail_19 : (zipCuts.drop 266).all verifyPackPair = true :=
  all_take_drop verify_19 (by simpa only [List.drop_drop] using tail_20)

private theorem tail_18 : (zipCuts.drop 252).all verifyPackPair = true :=
  all_take_drop verify_18 (by simpa only [List.drop_drop] using tail_19)

private theorem tail_17 : (zipCuts.drop 238).all verifyPackPair = true :=
  all_take_drop verify_17 (by simpa only [List.drop_drop] using tail_18)

private theorem tail_16 : (zipCuts.drop 224).all verifyPackPair = true :=
  all_take_drop verify_16 (by simpa only [List.drop_drop] using tail_17)

private theorem tail_15 : (zipCuts.drop 210).all verifyPackPair = true :=
  all_take_drop verify_15 (by simpa only [List.drop_drop] using tail_16)

private theorem tail_14 : (zipCuts.drop 196).all verifyPackPair = true :=
  all_take_drop verify_14 (by simpa only [List.drop_drop] using tail_15)

private theorem tail_13 : (zipCuts.drop 182).all verifyPackPair = true :=
  all_take_drop verify_13 (by simpa only [List.drop_drop] using tail_14)

private theorem tail_12 : (zipCuts.drop 168).all verifyPackPair = true :=
  all_take_drop verify_12 (by simpa only [List.drop_drop] using tail_13)

private theorem tail_11 : (zipCuts.drop 154).all verifyPackPair = true :=
  all_take_drop verify_11 (by simpa only [List.drop_drop] using tail_12)

private theorem tail_10 : (zipCuts.drop 140).all verifyPackPair = true :=
  all_take_drop verify_10 (by simpa only [List.drop_drop] using tail_11)

private theorem tail_9 : (zipCuts.drop 126).all verifyPackPair = true :=
  all_take_drop verify_9 (by simpa only [List.drop_drop] using tail_10)

private theorem tail_8 : (zipCuts.drop 112).all verifyPackPair = true :=
  all_take_drop verify_8 (by simpa only [List.drop_drop] using tail_9)

private theorem tail_7 : (zipCuts.drop 98).all verifyPackPair = true :=
  all_take_drop verify_7 (by simpa only [List.drop_drop] using tail_8)

private theorem tail_6 : (zipCuts.drop 84).all verifyPackPair = true :=
  all_take_drop verify_6 (by simpa only [List.drop_drop] using tail_7)

private theorem tail_5 : (zipCuts.drop 70).all verifyPackPair = true :=
  all_take_drop verify_5 (by simpa only [List.drop_drop] using tail_6)

private theorem tail_4 : (zipCuts.drop 56).all verifyPackPair = true :=
  all_take_drop verify_4 (by simpa only [List.drop_drop] using tail_5)

private theorem tail_3 : (zipCuts.drop 42).all verifyPackPair = true :=
  all_take_drop verify_3 (by simpa only [List.drop_drop] using tail_4)

private theorem tail_2 : (zipCuts.drop 28).all verifyPackPair = true :=
  all_take_drop verify_2 (by simpa only [List.drop_drop] using tail_3)

private theorem tail_1 : (zipCuts.drop 14).all verifyPackPair = true :=
  all_take_drop verify_1 (by simpa only [List.drop_drop] using tail_2)

private theorem tail_0 : (zipCuts.drop 0).all verifyPackPair = true :=
  all_take_drop verify_0 (by simpa only [List.drop_drop] using tail_1)

theorem all_packedCut_checks : zipCuts.all verifyPackPair = true := by
  simpa only [List.drop_zero] using tail_0

#print axioms Vienna35.Eleven.all_packedCut_checks

end Vienna35.Eleven
