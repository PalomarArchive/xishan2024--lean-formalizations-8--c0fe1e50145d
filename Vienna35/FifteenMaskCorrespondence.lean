module
public import Vienna35.FifteenStabilizerMasks
public import Vienna35.FifteenPauliEnumeration

@[expose] public section
namespace Vienna35.Fifteen

def maskHi := (genMasks.drop 6).reverse
def maskLo := (genMasks.take 6).reverse

def labelGroupChunk (j : Nat) : List PauliMask :=
  (maskWords maskLo).map (mulMask ((maskWords maskHi)[j]?.getD (0,0)))

def indexedGroupChunk (j : Nat) : List PauliMask :=
  (List.range 64).map fun i => wordAt (j*64+i)

def checkLabelGroupChunk (j : Nat) : Bool :=
  decide (labelGroupChunk j = indexedGroupChunk j)

theorem labelGroup_chunks :
    maskWords genMasks.reverse = (List.range 64).flatMap labelGroupChunk := by
  rw [show genMasks.reverse = maskHi ++ maskLo by decide +kernel, maskWords_append]
  nth_rw 1 [show maskWords maskHi = (List.range 64).map
    (fun j => (maskWords maskHi)[j]?.getD (0,0)) by decide +kernel]
  rw [List.flatMap_map]
  rfl

set_option maxRecDepth 6000
set_option maxHeartbeats 7000000

theorem groupMaskChunk_00 : ([0, 1, 2, 3] : List Nat).all checkLabelGroupChunk = true := by decide +kernel

theorem groupMaskChunk_01 : ([4, 5, 6, 7] : List Nat).all checkLabelGroupChunk = true := by decide +kernel

theorem groupMaskChunk_02 : ([8, 9, 10, 11] : List Nat).all checkLabelGroupChunk = true := by decide +kernel

theorem groupMaskChunk_03 : ([12, 13, 14, 15] : List Nat).all checkLabelGroupChunk = true := by decide +kernel

theorem groupMaskChunk_04 : ([16, 17, 18, 19] : List Nat).all checkLabelGroupChunk = true := by decide +kernel

theorem groupMaskChunk_05 : ([20, 21, 22, 23] : List Nat).all checkLabelGroupChunk = true := by decide +kernel

theorem groupMaskChunk_06 : ([24, 25, 26, 27] : List Nat).all checkLabelGroupChunk = true := by decide +kernel

theorem groupMaskChunk_07 : ([28, 29, 30, 31] : List Nat).all checkLabelGroupChunk = true := by decide +kernel

theorem groupMaskChunk_08 : ([32, 33, 34, 35] : List Nat).all checkLabelGroupChunk = true := by decide +kernel

theorem groupMaskChunk_09 : ([36, 37, 38, 39] : List Nat).all checkLabelGroupChunk = true := by decide +kernel

theorem groupMaskChunk_10 : ([40, 41, 42, 43] : List Nat).all checkLabelGroupChunk = true := by decide +kernel

theorem groupMaskChunk_11 : ([44, 45, 46, 47] : List Nat).all checkLabelGroupChunk = true := by decide +kernel

theorem groupMaskChunk_12 : ([48, 49, 50, 51] : List Nat).all checkLabelGroupChunk = true := by decide +kernel

theorem groupMaskChunk_13 : ([52, 53, 54, 55] : List Nat).all checkLabelGroupChunk = true := by decide +kernel

theorem groupMaskChunk_14 : ([56, 57, 58, 59] : List Nat).all checkLabelGroupChunk = true := by decide +kernel

theorem groupMaskChunk_15 : ([60, 61, 62, 63] : List Nat).all checkLabelGroupChunk = true := by decide +kernel

theorem labelGroupChunk_eq {j : Nat} (hj : j < 64) :
    labelGroupChunk j = indexedGroupChunk j := by
  have hs : (List.range 64).all checkLabelGroupChunk = true := by
    rw [show List.range 64 = [0, 1, 2, 3] ++ [4, 5, 6, 7] ++ [8, 9, 10, 11] ++ [12, 13, 14, 15] ++ [16, 17, 18, 19] ++ [20, 21, 22, 23] ++ [24, 25, 26, 27] ++ [28, 29, 30, 31] ++ [32, 33, 34, 35] ++ [36, 37, 38, 39] ++ [40, 41, 42, 43] ++ [44, 45, 46, 47] ++ [48, 49, 50, 51] ++ [52, 53, 54, 55] ++ [56, 57, 58, 59] ++ [60, 61, 62, 63] by rfl]
    simp only [List.all_append, groupMaskChunk_00, groupMaskChunk_01, groupMaskChunk_02, groupMaskChunk_03, groupMaskChunk_04, groupMaskChunk_05, groupMaskChunk_06, groupMaskChunk_07, groupMaskChunk_08, groupMaskChunk_09, groupMaskChunk_10, groupMaskChunk_11, groupMaskChunk_12, groupMaskChunk_13, groupMaskChunk_14, groupMaskChunk_15,Bool.and_self]
  exact of_decide_eq_true (List.all_eq_true.mp hs j (List.mem_range.mpr hj))

theorem maskWords_indexed :
    maskWords genMasks.reverse = (List.range 64).flatMap indexedGroupChunk := by
  rw [labelGroup_chunks]
  apply List.flatMap_congr
  intro j hj
  exact labelGroupChunk_eq (List.mem_range.mp hj)

#print axioms Vienna35.Fifteen.maskWords_indexed
end Vienna35.Fifteen
