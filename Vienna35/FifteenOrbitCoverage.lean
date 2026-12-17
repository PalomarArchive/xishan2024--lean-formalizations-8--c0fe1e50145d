module
public import Vienna35.FifteenRotationBits
public import Mathlib.Data.List.Chain

@[expose] public section
namespace Vienna35.Fifteen

def orbitRepresentatives : List Nat := [127, 191, 223, 239, 247, 251, 253, 319, 351, 367, 375, 379, 381, 415, 431, 439, 443, 445, 463, 471, 475, 477, 487, 491, 493, 499, 501, 505, 575, 607, 623, 631, 635, 637, 671, 687, 695, 699, 701, 719, 727, 731, 733, 743, 747, 749, 755, 757, 761, 799, 815, 823, 827, 829, 847, 855, 859, 861, 871, 875, 877, 883, 885, 889, 911, 919, 923, 925, 935, 939, 941, 947, 949, 953, 967, 971, 973, 979, 981, 985, 995, 997, 1001, 1009, 1087, 1119, 1135, 1143, 1147, 1149, 1183, 1199, 1207, 1211, 1213, 1231, 1239, 1243, 1245, 1255, 1259, 1261, 1267, 1269, 1273, 1311, 1327, 1335, 1339, 1341, 1359, 1367, 1371, 1373, 1383, 1387, 1389, 1395, 1397, 1401, 1423, 1431, 1435, 1437, 1447, 1451, 1453, 1459, 1461, 1465, 1479, 1483, 1485, 1491, 1493, 1497, 1507, 1509, 1513, 1521, 1567, 1583, 1591, 1595, 1597, 1615, 1623, 1627, 1629, 1639, 1643, 1645, 1651, 1653, 1657, 1679, 1687, 1691, 1693, 1703, 1707, 1709, 1715, 1717, 1721, 1735, 1739, 1741, 1747, 1749, 1753, 1763, 1765, 1769, 1777, 1807, 1815, 1819, 1821, 1831, 1835, 1837, 1843, 1845, 1849, 1863, 1867, 1869, 1875, 1877, 1881, 1891, 1893, 1897, 1905, 1931, 1933, 1939, 1941, 1945, 1955, 1957, 1961, 1969, 1989, 1993, 2001, 2207, 2223, 2231, 2235, 2237, 2255, 2263, 2267, 2269, 2279, 2283, 2285, 2291, 2293, 2297, 2335, 2351, 2359, 2363, 2365, 2383, 2391, 2395, 2397, 2407, 2411, 2413, 2419, 2421, 2425, 2447, 2455, 2459, 2461, 2471, 2475, 2477, 2483, 2485, 2489, 2503, 2507, 2509, 2515, 2517, 2521, 2531, 2533, 2537, 2607, 2615, 2619, 2621, 2639, 2647, 2651, 2653, 2663, 2667, 2669, 2675, 2677, 2681, 2703, 2711, 2715, 2717, 2727, 2731, 2733, 2739, 2741, 2745, 2759, 2763, 2765, 2771, 2773, 2777, 2787, 2789, 2793, 2839, 2843, 2845, 2855, 2859, 2861, 2867, 2869, 2873, 2887, 2891, 2893, 2899, 2901, 2905, 2915, 2917, 2921, 2957, 2963, 2965, 2969, 2979, 2981, 2985, 3017, 3175, 3179, 3181, 3187, 3189, 3193, 3215, 3223, 3227, 3229, 3239, 3243, 3245, 3251, 3253, 3257, 3271, 3275, 3277, 3283, 3285, 3289, 3301, 3305, 3355, 3357, 3367, 3371, 3373, 3379, 3381, 3385, 3399, 3403, 3405, 3411, 3413, 3417, 3429, 3433, 3475, 3477, 3481, 3493, 3497, 3529, 3641, 3659, 3661, 3667, 3669, 3673, 3685, 3689, 3731, 3733, 3737, 3749, 3753, 3785, 3877, 3881, 3913, 4687, 4695, 4699, 4701, 4711, 4715, 4717, 4723, 4725, 4759, 4763, 4765, 4775, 4779, 4781, 4787, 4789, 4811, 4813, 4819, 4821, 4837, 4903, 4907, 4909, 4915, 4917, 4939, 4941, 4947, 4949, 4965, 5013, 5029, 5287, 5291, 5293, 5299, 5301, 5323, 5325, 5331, 5333, 5419, 5421, 5427, 5429, 5451, 5453, 5459, 5461]
def orbitRepBits : Nat := 0x2828000028280000000000000000000028280000282880000000000000000000000000000000000000000000000000000000000000002000200000000000200028280000282880000000000000002000282800002828802880000000282880288080000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002000000022000000000000000000000020000000220022800000000022002282800020000000000000000000000000002000000022002280000000002200228288002282880280000000000022002282880022828802880800002282880000000000000000000000000000000000000020000000228022820000000022802282880022828802880000000000228022828800228288028808000022828802880800028808000000000000000022802282880022828802880800002282880288080002880800080000000022828802880800028808000800000000000000000000000000000000000000000000000000202200002022802282800000202280228288002282880288080000002022802282880022828802880800002282880288080002880800080000000000202280228288002282880288080000228288028808000288080008000000002282880288080002880800080000000288080008000000080000000000000000002022802282880022828802880800002282880288080002880800080000000022828802880800028808000800000002880800080000000800000000000000002282880288080002880800080000000288080008000000080000000000000002880800080000000800000000000000080000000000000000000000000000000

def encodeOrbitRepresentatives (l : List Nat) : Nat :=
  l.foldr (fun r b => (1 <<< r) ||| b) 0

theorem encodeOrbitRepresentatives_bit (l : List Nat) (m : Nat) :
    (encodeOrbitRepresentatives l).testBit m = true ↔ m ∈ l := by
  induction l with
  | nil => simp [encodeOrbitRepresentatives]
  | cons r l ih =>
    change ((1 <<< r) ||| encodeOrbitRepresentatives l).testBit m = true ↔ _
    rw [Nat.shiftLeft_eq,one_mul]
    rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_two_pow,ih,List.mem_cons]
    simp [eq_comm]

theorem orbitRepBits_eq : orbitRepBits = encodeOrbitRepresentatives orbitRepresentatives := by
  decide +kernel


def canonicalFree (m : Nat) : Bool :=
  decide (m < 32768) && (popMask m == 7) &&
  (List.range 15).all (fun k => decide (m ≤ rotMask k m) && (k == 0 || m != rotMask k m))

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000
theorem canonicalBlock_00 : ((orbitRepresentatives.drop 0).take 24).all canonicalFree = true := by decide +kernel
theorem canonicalBlock_01 : ((orbitRepresentatives.drop 24).take 24).all canonicalFree = true := by decide +kernel
theorem canonicalBlock_02 : ((orbitRepresentatives.drop 48).take 24).all canonicalFree = true := by decide +kernel
theorem canonicalBlock_03 : ((orbitRepresentatives.drop 72).take 24).all canonicalFree = true := by decide +kernel
theorem canonicalBlock_04 : ((orbitRepresentatives.drop 96).take 24).all canonicalFree = true := by decide +kernel
theorem canonicalBlock_05 : ((orbitRepresentatives.drop 120).take 24).all canonicalFree = true := by decide +kernel
theorem canonicalBlock_06 : ((orbitRepresentatives.drop 144).take 24).all canonicalFree = true := by decide +kernel
theorem canonicalBlock_07 : ((orbitRepresentatives.drop 168).take 24).all canonicalFree = true := by decide +kernel
theorem canonicalBlock_08 : ((orbitRepresentatives.drop 192).take 24).all canonicalFree = true := by decide +kernel
theorem canonicalBlock_09 : ((orbitRepresentatives.drop 216).take 24).all canonicalFree = true := by decide +kernel
theorem canonicalBlock_10 : ((orbitRepresentatives.drop 240).take 24).all canonicalFree = true := by decide +kernel
theorem canonicalBlock_11 : ((orbitRepresentatives.drop 264).take 24).all canonicalFree = true := by decide +kernel
theorem canonicalBlock_12 : ((orbitRepresentatives.drop 288).take 24).all canonicalFree = true := by decide +kernel
theorem canonicalBlock_13 : ((orbitRepresentatives.drop 312).take 24).all canonicalFree = true := by decide +kernel
theorem canonicalBlock_14 : ((orbitRepresentatives.drop 336).take 24).all canonicalFree = true := by decide +kernel
theorem canonicalBlock_15 : ((orbitRepresentatives.drop 360).take 24).all canonicalFree = true := by decide +kernel
theorem canonicalBlock_16 : ((orbitRepresentatives.drop 384).take 24).all canonicalFree = true := by decide +kernel
theorem canonicalBlock_17 : ((orbitRepresentatives.drop 408).take 24).all canonicalFree = true := by decide +kernel

theorem canonicalFree_checked : orbitRepresentatives.all canonicalFree = true := by
  have he : orbitRepresentatives = (orbitRepresentatives.drop 0).take 24 ++ (orbitRepresentatives.drop 24).take 24 ++ (orbitRepresentatives.drop 48).take 24 ++ (orbitRepresentatives.drop 72).take 24 ++ (orbitRepresentatives.drop 96).take 24 ++ (orbitRepresentatives.drop 120).take 24 ++ (orbitRepresentatives.drop 144).take 24 ++ (orbitRepresentatives.drop 168).take 24 ++ (orbitRepresentatives.drop 192).take 24 ++ (orbitRepresentatives.drop 216).take 24 ++ (orbitRepresentatives.drop 240).take 24 ++ (orbitRepresentatives.drop 264).take 24 ++ (orbitRepresentatives.drop 288).take 24 ++ (orbitRepresentatives.drop 312).take 24 ++ (orbitRepresentatives.drop 336).take 24 ++ (orbitRepresentatives.drop 360).take 24 ++ (orbitRepresentatives.drop 384).take 24 ++ (orbitRepresentatives.drop 408).take 24 := by rfl
  nth_rw 1 [he]
  simp only [List.all_append, canonicalBlock_00, canonicalBlock_01, canonicalBlock_02, canonicalBlock_03, canonicalBlock_04, canonicalBlock_05, canonicalBlock_06, canonicalBlock_07, canonicalBlock_08, canonicalBlock_09, canonicalBlock_10, canonicalBlock_11, canonicalBlock_12, canonicalBlock_13, canonicalBlock_14, canonicalBlock_15, canonicalBlock_16, canonicalBlock_17,Bool.and_self]

theorem orbitRepresentative_length : orbitRepresentatives.length = 429 := by decide +kernel

theorem orbitRepresentative_nodup : orbitRepresentatives.Nodup := by
  have h : List.IsChain (· < ·) orbitRepresentatives := by decide +kernel
  exact (List.isChain_iff_pairwise.mp h).imp (fun h => Nat.ne_of_lt h)

theorem representative_canonical {m : Nat} (hm : m ∈ orbitRepresentatives) :
    m < 32768 ∧ popMask m = 7 ∧
      ∀ k < 15, m ≤ rotMask k m ∧ (m = rotMask k m → k = 0) := by
  have h := List.all_eq_true.mp canonicalFree_checked m hm
  simp only [canonicalFree,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  refine ⟨h.1.1,h.1.2,?_⟩
  intro k hk
  have hh := List.all_eq_true.mp h.2 k (List.mem_range.mpr hk)
  simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,beq_iff_eq,bne_iff_ne] at hh
  exact ⟨hh.1,fun he => hh.2.resolve_right (not_not_intro he)⟩

def unmask15 (m : Nat) : Finset (Fin 15) :=
  Finset.univ.filter (fun i => m.testBit i.val)

theorem cutMask_unmask15 {m : Nat} (hm : m < 32768) : cutMask (unmask15 m) = m := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < 15
  · apply Bool.eq_iff_iff.mpr
    change ((cutMask (unmask15 m)).testBit (⟨i,hi⟩ : Fin 15).val = true) ↔ _
    rw [cutMask_bit]
    simp [unmask15]
  · rw [highBit_cutMask_false _ (by omega)]
    symm
    exact Nat.testBit_lt_two_pow (lt_of_lt_of_le hm
      (Nat.pow_le_pow_right (by decide : 0 < (2:Nat)) (by omega) : 2^15 ≤ 2^i))

theorem unmask15_card {m : Nat} (hm : m < 32768) : (unmask15 m).card = popMask m := by
  rw [← popMask_cutMask (unmask15 m),cutMask_unmask15 hm]

theorem rotatedCut_add (a b : Fin 15) (S : Finset (Fin 15)) :
    rotatedCut (a+b) S = rotatedCut b (rotatedCut a S) := by
  unfold rotatedCut
  rw [Finset.map_map]
  congr 1
  ext i
  exact congrArg Fin.val (add_assoc i a b).symm

theorem rotatedCut_zero (S : Finset (Fin 15)) : rotatedCut 0 S = S := by
  unfold rotatedCut
  rw [show (rotation 0).toEmbedding = Function.Embedding.refl _ by
    ext i
    simp [rotation],Finset.map_refl]

theorem orbitMap_injective :
    Function.Injective (fun p : ↥orbitRepresentatives.toFinset × Fin 15 =>
      rotatedCut p.2 (unmask15 p.1.val)) := by
  intro p q h
  have hp := representative_canonical (List.mem_toFinset.mp p.1.property)
  have hq := representative_canonical (List.mem_toFinset.mp q.1.property)
  have h₁ := congrArg (rotatedCut (-p.2)) h
  have h₂ := congrArg (rotatedCut (-q.2)) h
  rw [← rotatedCut_add,← rotatedCut_add,add_neg_cancel,rotatedCut_zero] at h₁
  rw [← rotatedCut_add,← rotatedCut_add,add_neg_cancel,rotatedCut_zero] at h₂
  have hv₁ := congrArg cutMask h₁
  have hv₂ := congrArg cutMask h₂
  rw [cutMask_rotated,cutMask_unmask15 hp.1,cutMask_unmask15 hq.1] at hv₁ hv₂
  have hle₁ := (hq.2.2 (q.2 + -p.2).val (q.2 + -p.2).isLt).1
  have hle₂ := (hp.2.2 (p.2 + -q.2).val (p.2 + -q.2).isLt).1
  have hr : p.1.val = q.1.val := Nat.le_antisymm (by rwa [hv₂] at hle₂) (by rwa [← hv₁] at hle₁)
  have hk : (q.2 + -p.2).val = 0 :=
    (hq.2.2 _ (q.2 + -p.2).isLt).2 (hr ▸ hv₁)
  refine Prod.ext (Subtype.ext hr) ?_
  have hk' : q.2 + -p.2 = 0 := Fin.ext hk
  exact (eq_of_sub_eq_zero (show q.2 - p.2 = 0 by simpa [sub_eq_add_neg] using hk')).symm

theorem has_orbit_representative_set (S : Finset (Fin 15)) (hS : S.card = 7) :
    ∃ a : Fin 15, cutMask (rotatedCut a S) ∈ orbitRepresentatives := by
  let B := ↥((Finset.univ : Finset (Fin 15)).powersetCard 7)
  let f (p : ↥orbitRepresentatives.toFinset × Fin 15) : B :=
    ⟨rotatedCut p.2 (unmask15 p.1.val),Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,by
      have h := representative_canonical (List.mem_toFinset.mp p.1.property)
      simpa [rotatedCut,unmask15_card h.1] using h.2.1⟩⟩
  have hinj : Function.Injective f :=
    fun p q h => orbitMap_injective (congrArg Subtype.val h)
  have hcard : Fintype.card (↥orbitRepresentatives.toFinset × Fin 15) = Fintype.card B := by
    rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin,
      List.toFinset_card_of_nodup orbitRepresentative_nodup,orbitRepresentative_length]
    change 429*15 = Fintype.card ↥((Finset.univ : Finset (Fin 15)).powersetCard 7)
    rw [Fintype.card_coe,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]
    decide
  have hsurj := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj,hcard⟩).surjective
  obtain ⟨p,hp⟩ := hsurj ⟨S,Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,hS⟩⟩
  have hv : rotatedCut p.2 (unmask15 p.1.val) = S := congrArg Subtype.val hp
  have he := congrArg (rotatedCut (-p.2)) hv
  rw [← rotatedCut_add,add_neg_cancel,rotatedCut_zero] at he
  refine ⟨-p.2,?_⟩
  rw [← he,cutMask_unmask15 (representative_canonical (List.mem_toFinset.mp p.1.property)).1]
  exact List.mem_toFinset.mp p.1.property

theorem has_orbit_representative (m : Nat) (hm : m < 32768) (hpop : popMask m = 7) :
    ∃ k < 15, rotMask k m ∈ orbitRepresentatives := by
  obtain ⟨a,ha⟩ := has_orbit_representative_set (unmask15 m) ((unmask15_card hm).trans hpop)
  rw [cutMask_rotated,cutMask_unmask15 hm] at ha
  exact ⟨a.val,a.isLt,ha⟩

#print axioms Vienna35.Fifteen.has_orbit_representative
end Vienna35.Fifteen
