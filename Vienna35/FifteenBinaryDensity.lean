module
public import Vienna35.FifteenStabilizerMarginal
public import Vienna35.FifteenProjectionEnsemble

@[expose] public section
namespace Vienna35.Fifteen
noncomputable section
open Matrix
open scoped Matrix BigOperators

theorem logical_word_low_support {p : PauliMask} (hp : p ∈ maskWords genMasks.reverse)
    (h : popMask (suppMask (mulMask logicalMask p)) ≤ 7) :
    suppMask (mulMask logicalMask p) ∈ indexedCosetSupports := by
  obtain ⟨k,hk,rfl⟩ := maskWords_valid_word hp
  rw [indexedCosetSupports,List.mem_flatMap]
  refine ⟨k/64,List.mem_range.mpr (by omega),?_⟩
  rw [chunkSmallSupports,List.mem_filter,List.mem_map]
  refine ⟨⟨k%64,List.mem_range.mpr (by omega),?_⟩,decide_eq_true h⟩
  rw [show k/64*64+k%64 = k by omega]

def outsideEveryLogicalSupport (S : Finset (Fin 15)) : Prop :=
  ∀ s ∈ indexedCosetSupports, ∃ i : Fin 15, i ∉ S ∧ s.testBit i.val = true

theorem logical_discarded {S : Finset (Fin 15)} (hS : S.card = 7)
    (hout : outsideEveryLogicalSupport S) {p : PauliMask} (hp : p ∈ maskWords genMasks.reverse) :
    ∃ i : Fin 15, i ∉ S ∧
      (maskVec (mulMask logicalMask p).1 i ≠ 0 ∨ maskVec (mulMask logicalMask p).2 i ≠ 0) := by
  by_cases h : popMask (suppMask (mulMask logicalMask p)) ≤ 7
  · obtain ⟨i,hi,hbit⟩ := hout _ (logical_word_low_support hp h)
    refine ⟨i,hi,?_⟩
    simp only [suppMask,Nat.testBit_or,Bool.or_eq_true] at hbit
    rcases hbit with hbit|hbit
    · exact Or.inl (by simp [maskVec,hbit,show (1 : ZMod 2) ≠ 0 by decide])
    · exact Or.inr (by simp [maskVec,hbit,show (1 : ZMod 2) ≠ 0 by decide])
  · apply exists_discarded_of_weight_gt
    omega

theorem logical15_partial_trace_zero (S : Finset (Fin 15)) (hS : S.card = 7)
    (hout : outsideEveryLogicalSupport S) (x y : BinaryLocal S) :
    binaryPartialTrace S x y (stabilizer15 * logical15) = 0 := by
  rw [show stabilizer15 * logical15 = logical15 * stabilizer15 from stabilizer15_comm_logical.symm.eq]
  unfold stabilizer15
  rw [stabilizerProjector_expand, Matrix.mul_smul,map_smul]
  suffices h : binaryPartialTrace S x y (logical15 * (stabilizerWords
      (genMasks.reverse.map manuscriptGenPauli)).sum) = 0 by rw [h,smul_zero]
  let W := stabilizerWords (genMasks.reverse.map manuscriptGenPauli)
  have hs (l : List (Matrix (BinaryConfig 15) (BinaryConfig 15) ℂ)) :
      logical15*l.sum = (l.map (logical15 * ·)).sum := by
    induction l with
    | nil => simp
    | cons a l ih => simp [mul_add,ih]
  change binaryPartialTrace S x y (logical15*W.sum) = 0
  rw [hs]
  apply binaryPartialTrace_sum_zero_of_discarded S x y
    (L := (maskWords genMasks.reverse).map (mulMask logicalMask))
  · refine List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr ?_)
    exact List.Forall₂.imp (fun _ _ h => LabelRep_mul logical15_labelRep h)
      (stabilizerWords_labelRep _)
  · intro m hm
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hm
    exact logical_discarded hS hout hp

def sigma15 := (1/8 : ℂ) • stabilizer15
def sigmaPlus15 := (1/4 : ℂ) • (stabilizer15 * plusProjection logical15)
def sigmaMinus15 := (1/4 : ℂ) • (stabilizer15 * minusProjection logical15)

theorem sigma15_mean : ((1/2 : ℂ)) • (sigmaPlus15+sigmaMinus15) = sigma15 := by
  have he := (projection_splitting _ _ stabilizer15_comm_logical.symm.eq
    stabilizer15_is_projection.2 (maskPauli_sq _) stabilizer15_is_projection.1
    (maskPauli_hermitian _)).2.2.2.2
  unfold sigmaPlus15 sigmaMinus15 sigma15 logical15
  rw [← smul_add,he,smul_smul]
  norm_num

theorem sigma15_uniform (S : Finset (Fin 15)) (hS : S.card = 7) (x y : BinaryLocal S) :
    binaryPartialTrace S x y sigma15 = if x=y then (1/128 : ℂ) else 0 := by
  rw [sigma15,map_smul,stabilizer15_partial_trace S hS]
  split_ifs <;> norm_num

theorem sigma15_split_uniform (S : Finset (Fin 15)) (hS : S.card = 7)
    (hout : outsideEveryLogicalSupport S) (x y : BinaryLocal S) :
    binaryPartialTrace S x y sigmaPlus15 = binaryPartialTrace S x y sigma15 ∧
    binaryPartialTrace S x y sigmaMinus15 = binaryPartialTrace S x y sigma15 := by
  have he := logical15_partial_trace_zero S hS hout x y
  constructor
  · rw [sigmaPlus15,plusProjection,Matrix.mul_smul,mul_add,mul_one,map_smul,map_smul,map_add,
      he, add_zero,sigma15,map_smul,smul_smul]
    norm_num
  · rw [sigmaMinus15,minusProjection,Matrix.mul_smul,mul_sub,mul_one,map_smul,map_smul,map_sub,
      he, sub_zero,sigma15,map_smul,smul_smul]
    norm_num

theorem sigma15_rank_four_outerProducts :
    ∃ u v : Fin 4 → BinaryConfig 15 → ℂ,
      (∀ x y, sigmaPlus15 x y = (1/4 : ℂ) * ∑ i, u i x * star (u i y)) ∧
      (∀ x y, sigmaMinus15 x y = (1/4 : ℂ) * ∑ i, v i x * star (v i y)) := by
  obtain ⟨hi,hj,hh,hk,_⟩ := projection_splitting _ _ stabilizer15_comm_logical.symm.eq
    stabilizer15_is_projection.2 (maskPauli_sq _) stabilizer15_is_projection.1
    (maskPauli_hermitian _)
  obtain ⟨u,hu⟩ := projection_outerProducts hh hi stabilizer15_logical_split_rank.1
  obtain ⟨v,hv⟩ := projection_outerProducts hk hj stabilizer15_logical_split_rank.2
  exact ⟨u,v,fun x y => by simp [sigmaPlus15,logical15,hu,smul_eq_mul],
    fun x y => by simp [sigmaMinus15,logical15,hv,smul_eq_mul]⟩

#print axioms Vienna35.Fifteen.sigma15_uniform
#print axioms Vienna35.Fifteen.sigma15_split_uniform
#print axioms Vienna35.Fifteen.sigma15_rank_four_outerProducts
end
end Vienna35.Fifteen
