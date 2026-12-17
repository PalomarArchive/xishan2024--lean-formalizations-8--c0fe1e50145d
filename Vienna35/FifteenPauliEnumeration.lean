module
public import Vienna35.FifteenPauliChunk00
public import Vienna35.FifteenPauliChunk01
public import Vienna35.FifteenPauliChunk02
public import Vienna35.FifteenPauliChunk03
public import Vienna35.FifteenPauliChunk04
public import Vienna35.FifteenPauliChunk05
public import Vienna35.FifteenPauliChunk06
public import Vienna35.FifteenPauliChunk07
public import Vienna35.FifteenPauliChunk08
public import Vienna35.FifteenPauliChunk09
public import Vienna35.FifteenPauliChunk10
public import Vienna35.FifteenPauliChunk11
public import Vienna35.FifteenPauliChunk12
public import Vienna35.FifteenPauliChunk13
public import Vienna35.FifteenPauliChunk14
public import Vienna35.FifteenPauliChunk15

@[expose] public section
namespace Vienna35.Fifteen

set_option maxRecDepth 6000
set_option maxHeartbeats 10000000

def indexedCosetSupports : List Nat := (List.range 64).flatMap chunkSmallSupports

def indexedWeightCount (w : Nat) : Nat :=
  ((List.range 64).map fun j => ((chunkWeights j).filter fun x => x == w).length).sum

theorem indexedCosetSupports_eq : indexedCosetSupports = [1893, 1522, 847, 761, 1835, 1694, 1135, 3786, 3044, 2419, 7693, 3475, 4949, 4838, 5179, 15386, 3749, 2270, 3670, 3388, 6088, 7572, 3553, 6361, 7498, 6825, 5937, 8665, 5511, 9429, 29195, 6950, 4191, 10358, 9898, 9676, 30772, 6295, 9501, 5237, 7106, 12935, 12722, 10829, 4891, 4540, 6776, 7340, 12176, 15144, 11022, 18973, 18858, 18121, 14729, 14996, 13650, 11874, 16807, 17330, 12899, 16951, 17301, 12590, 10549, 22851, 19002, 10899, 18829, 13900, 8382, 20716, 19352, 19796, 9129, 18479, 15937, 21658, 27809, 11321, 15395, 10474, 14212, 25870, 25444, 12517, 24787, 10567, 9782, 9080, 13552, 14680, 24352, 30288, 10115, 29458, 25953, 21441, 22044, 25798, 29992, 27300, 23748, 24859, 22833, 21798, 25180, 21098, 19531, 18258, 27800, 16764, 17593, 28777, 22642, 30790, 24081, 31874, 21667, 25034, 25623, 20948, 28424, 21833, 27217, 21134, 30981, 19139, 26149, 20230, 28813, 18160, 19564, 27104, 29360] := by
  rw [show indexedCosetSupports = ([chunkSmallSupports 0, chunkSmallSupports 1, chunkSmallSupports 2, chunkSmallSupports 3, chunkSmallSupports 4, chunkSmallSupports 5, chunkSmallSupports 6, chunkSmallSupports 7, chunkSmallSupports 8, chunkSmallSupports 9, chunkSmallSupports 10, chunkSmallSupports 11, chunkSmallSupports 12, chunkSmallSupports 13, chunkSmallSupports 14, chunkSmallSupports 15, chunkSmallSupports 16, chunkSmallSupports 17, chunkSmallSupports 18, chunkSmallSupports 19, chunkSmallSupports 20, chunkSmallSupports 21, chunkSmallSupports 22, chunkSmallSupports 23, chunkSmallSupports 24, chunkSmallSupports 25, chunkSmallSupports 26, chunkSmallSupports 27, chunkSmallSupports 28, chunkSmallSupports 29, chunkSmallSupports 30, chunkSmallSupports 31, chunkSmallSupports 32, chunkSmallSupports 33, chunkSmallSupports 34, chunkSmallSupports 35, chunkSmallSupports 36, chunkSmallSupports 37, chunkSmallSupports 38, chunkSmallSupports 39, chunkSmallSupports 40, chunkSmallSupports 41, chunkSmallSupports 42, chunkSmallSupports 43, chunkSmallSupports 44, chunkSmallSupports 45, chunkSmallSupports 46, chunkSmallSupports 47, chunkSmallSupports 48, chunkSmallSupports 49, chunkSmallSupports 50, chunkSmallSupports 51, chunkSmallSupports 52, chunkSmallSupports 53, chunkSmallSupports 54, chunkSmallSupports 55, chunkSmallSupports 56, chunkSmallSupports 57, chunkSmallSupports 58, chunkSmallSupports 59, chunkSmallSupports 60, chunkSmallSupports 61, chunkSmallSupports 62, chunkSmallSupports 63] : List (List Nat)).flatten by rfl]
  rw [chunk_0.2, chunk_1.2, chunk_2.2, chunk_3.2, chunk_4.2, chunk_5.2, chunk_6.2, chunk_7.2, chunk_8.2, chunk_9.2, chunk_10.2, chunk_11.2, chunk_12.2, chunk_13.2, chunk_14.2, chunk_15.2, chunk_16.2, chunk_17.2, chunk_18.2, chunk_19.2, chunk_20.2, chunk_21.2, chunk_22.2, chunk_23.2, chunk_24.2, chunk_25.2, chunk_26.2, chunk_27.2, chunk_28.2, chunk_29.2, chunk_30.2, chunk_31.2, chunk_32.2, chunk_33.2, chunk_34.2, chunk_35.2, chunk_36.2, chunk_37.2, chunk_38.2, chunk_39.2, chunk_40.2, chunk_41.2, chunk_42.2, chunk_43.2, chunk_44.2, chunk_45.2, chunk_46.2, chunk_47.2, chunk_48.2, chunk_49.2, chunk_50.2, chunk_51.2, chunk_52.2, chunk_53.2, chunk_54.2, chunk_55.2, chunk_56.2, chunk_57.2, chunk_58.2, chunk_59.2, chunk_60.2, chunk_61.2, chunk_62.2, chunk_63.2]
  rfl

theorem indexedCosetSupports_seven :
    indexedCosetSupports.length = 135 ∧ indexedCosetSupports.Nodup ∧
    indexedCosetSupports.all (fun s => popMask s == 7) = true := by
  rw [indexedCosetSupports_eq]
  decide +kernel

theorem indexedWeightCount_eq :
    [indexedWeightCount 0, indexedWeightCount 8, indexedWeightCount 10,
     indexedWeightCount 12, indexedWeightCount 14] = [1,405,1260,1890,540] := by
  have h (w : Nat) : indexedWeightCount w =
    (([chunkWeights 0, chunkWeights 1, chunkWeights 2, chunkWeights 3, chunkWeights 4, chunkWeights 5, chunkWeights 6, chunkWeights 7, chunkWeights 8, chunkWeights 9, chunkWeights 10, chunkWeights 11, chunkWeights 12, chunkWeights 13, chunkWeights 14, chunkWeights 15, chunkWeights 16, chunkWeights 17, chunkWeights 18, chunkWeights 19, chunkWeights 20, chunkWeights 21, chunkWeights 22, chunkWeights 23, chunkWeights 24, chunkWeights 25, chunkWeights 26, chunkWeights 27, chunkWeights 28, chunkWeights 29, chunkWeights 30, chunkWeights 31, chunkWeights 32, chunkWeights 33, chunkWeights 34, chunkWeights 35, chunkWeights 36, chunkWeights 37, chunkWeights 38, chunkWeights 39, chunkWeights 40, chunkWeights 41, chunkWeights 42, chunkWeights 43, chunkWeights 44, chunkWeights 45, chunkWeights 46, chunkWeights 47, chunkWeights 48, chunkWeights 49, chunkWeights 50, chunkWeights 51, chunkWeights 52, chunkWeights 53, chunkWeights 54, chunkWeights 55, chunkWeights 56, chunkWeights 57, chunkWeights 58, chunkWeights 59, chunkWeights 60, chunkWeights 61, chunkWeights 62, chunkWeights 63] : List (List Nat)).map
      fun v => (v.filter fun x => x == w).length).sum := by rfl
  simp only [h, chunk_0.1, chunk_1.1, chunk_2.1, chunk_3.1, chunk_4.1, chunk_5.1, chunk_6.1, chunk_7.1, chunk_8.1, chunk_9.1, chunk_10.1, chunk_11.1, chunk_12.1, chunk_13.1, chunk_14.1, chunk_15.1, chunk_16.1, chunk_17.1, chunk_18.1, chunk_19.1, chunk_20.1, chunk_21.1, chunk_22.1, chunk_23.1, chunk_24.1, chunk_25.1, chunk_26.1, chunk_27.1, chunk_28.1, chunk_29.1, chunk_30.1, chunk_31.1, chunk_32.1, chunk_33.1, chunk_34.1, chunk_35.1, chunk_36.1, chunk_37.1, chunk_38.1, chunk_39.1, chunk_40.1, chunk_41.1, chunk_42.1, chunk_43.1, chunk_44.1, chunk_45.1, chunk_46.1, chunk_47.1, chunk_48.1, chunk_49.1, chunk_50.1, chunk_51.1, chunk_52.1, chunk_53.1, chunk_54.1, chunk_55.1, chunk_56.1, chunk_57.1, chunk_58.1, chunk_59.1, chunk_60.1, chunk_61.1, chunk_62.1, chunk_63.1]
  rfl

/-- Every nonidentity subset word acts nontrivially on more than seven
sites, checked on the actual generators (rather than assumed from a code). -/
theorem indexed_weights_safe :
   ((List.range 64).all fun j =>
    ((chunkWeights j).drop (if j = 0 then 1 else 0)).all (fun w => 7 < w)) = true := by
  rw [show (List.range 64) = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60, 61, 62, 63] by rfl]
  simp only [List.all_cons,List.all_nil, chunk_0.1, chunk_1.1, chunk_2.1, chunk_3.1, chunk_4.1, chunk_5.1, chunk_6.1, chunk_7.1, chunk_8.1, chunk_9.1, chunk_10.1, chunk_11.1, chunk_12.1, chunk_13.1, chunk_14.1, chunk_15.1, chunk_16.1, chunk_17.1, chunk_18.1, chunk_19.1, chunk_20.1, chunk_21.1, chunk_22.1, chunk_23.1, chunk_24.1, chunk_25.1, chunk_26.1, chunk_27.1, chunk_28.1, chunk_29.1, chunk_30.1, chunk_31.1, chunk_32.1, chunk_33.1, chunk_34.1, chunk_35.1, chunk_36.1, chunk_37.1, chunk_38.1, chunk_39.1, chunk_40.1, chunk_41.1, chunk_42.1, chunk_43.1, chunk_44.1, chunk_45.1, chunk_46.1, chunk_47.1, chunk_48.1, chunk_49.1, chunk_50.1, chunk_51.1, chunk_52.1, chunk_53.1, chunk_54.1, chunk_55.1, chunk_56.1, chunk_57.1, chunk_58.1, chunk_59.1, chunk_60.1, chunk_61.1, chunk_62.1, chunk_63.1]
  rfl

theorem indexed_weight_gt_seven {k : Nat} (hk : k < 4096) (hk0 : k ≠ 0) :
    7 < popMask (suppMask (wordAt k)) := by
  let j := k/64
  let i := k%64
  have hj : j < 64 := by dsimp [j]; omega
  have hi : i < 64 := Nat.mod_lt _ (by decide)
  have hidx : j*64+i = k := by dsimp [i,j]; omega
  have hcut : (if j = 0 then 1 else 0) ≤ i := by
    split <;> rename_i hv
    · omega
    · omega
  have hh := List.all_eq_true.mp indexed_weights_safe j (List.mem_range.mpr hj)
  have hh' : popMask (suppMask (wordAt k)) ∈ (chunkWeights j).drop (if j = 0 then 1 else 0) := by
    rw [chunkWeights]
    rw [← List.map_drop]
    apply List.mem_map.mpr
    refine ⟨i,?_,by rw [hidx]⟩
    let c : Nat := if j = 0 then 1 else 0
    have hc : c ≤ i := hcut
    have he : c + (i-c) = i := by omega
    exact List.mem_drop_iff_getElem.mpr ⟨i-c,by rw [List.length_range]; omega,
      by rw [List.getElem_range]; exact he⟩
  exact of_decide_eq_true (List.all_eq_true.mp hh _ hh')

#print axioms Vienna35.Fifteen.indexed_weight_gt_seven
#print axioms Vienna35.Fifteen.indexedCosetSupports_seven
#print axioms Vienna35.Fifteen.indexedWeightCount_eq
end Vienna35.Fifteen
