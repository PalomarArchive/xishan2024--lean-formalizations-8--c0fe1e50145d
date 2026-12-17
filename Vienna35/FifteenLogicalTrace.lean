module
public import Vienna35.FifteenStabilizerTrace

@[expose] public section
namespace Vienna35.Fifteen
noncomputable section
open Matrix
open scoped Matrix BigOperators

def logical15 := maskPauli logicalMask

theorem logical15_labelRep : LabelRep logicalMask logical15 := by
  unfold logical15 maskPauli pauliInvolution
  exact ⟨_,rfl⟩

theorem maskWords_valid_word {p : PauliMask} (hp : p ∈ maskWords genMasks.reverse) :
    ∃ k < 4096, p = wordAt k := by
  rw [maskWords_indexed,List.mem_flatMap] at hp
  obtain ⟨j,hj,hp⟩ := hp
  obtain ⟨i,hi,he⟩ := List.mem_map.mp hp
  have hi' := List.mem_range.mp hi
  have hj' := List.mem_range.mp hj
  exact ⟨j*64+i,by omega,he.symm⟩

theorem logical_word_weight_positive {p : PauliMask} (hp : p ∈ maskWords genMasks.reverse) :
    0 < popMask (suppMask (mulMask logicalMask p)) := by
  obtain ⟨k,hk,rfl⟩ := maskWords_valid_word hp
  let u := suppMask (mulMask logicalMask (wordAt k))
  by_contra! hz
  change popMask u ≤ 0 at hz
  have hu : u ∈ indexedCosetSupports := by
    rw [indexedCosetSupports,List.mem_flatMap]
    refine ⟨k/64,List.mem_range.mpr (by omega),?_⟩
    rw [chunkSmallSupports,List.mem_filter,List.mem_map]
    refine ⟨⟨k%64,List.mem_range.mpr (by omega),?_⟩,?_⟩
    · have hidx : k/64*64+k%64 = k := by omega
      rw [hidx]
    · change decide (popMask u ≤ 7) = true
      exact decide_eq_true (by omega)
  have hn := List.all_eq_true.mp indexedCosetSupports_seven.2.2 u hu
  have he : popMask u = 7 := by simpa using hn
  omega

theorem logical15_trace_mul : Matrix.trace (logical15 * stabilizer15) = 0 := by
  unfold stabilizer15
  rw [stabilizerProjector_expand, Matrix.mul_smul, Matrix.trace_smul]
  suffices h : Matrix.trace (logical15 * (stabilizerWords
      (genMasks.reverse.map manuscriptGenPauli)).sum) = 0 by rw [h,smul_zero]
  let W := stabilizerWords (genMasks.reverse.map manuscriptGenPauli)
  have hsum (l : List (Matrix (BinaryConfig 15) (BinaryConfig 15) ℂ)) :
      logical15*l.sum = (l.map (logical15 * ·)).sum := by
    induction l with
    | nil => simp
    | cons a l ih => simp [mul_add,ih]
  change Matrix.trace (logical15*W.sum) = 0
  rw [hsum]
  apply trace_sum_zero_of_labels (L := (maskWords genMasks.reverse).map (mulMask logicalMask))
  · refine List.forall₂_map_left_iff.mpr (List.forall₂_map_right_iff.mpr ?_)
    exact List.Forall₂.imp (fun _ _ h => LabelRep_mul logical15_labelRep h)
      (stabilizerWords_labelRep _)
  · intro m hm
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hm
    exact logical_word_weight_positive hp

theorem stabilizer15_rank_eight : stabilizer15.rank = 8 := by
  have he := trace_eq_rank_of_idem _ stabilizer15_is_projection.2
  rw [stabilizer15_trace] at he
  exact_mod_cast he.symm

theorem stabilizer15_logical_split_rank :
    (stabilizer15 * plusProjection logical15).rank = 4 ∧
    (stabilizer15 * minusProjection logical15).rank = 4 := by
  apply projection_splitting_rank _ _ stabilizer15_comm_logical.symm.eq
    stabilizer15_is_projection.2 (maskPauli_sq _) stabilizer15_is_projection.1 (maskPauli_hermitian _)
    stabilizer15_trace
  rw [stabilizer15_comm_logical.symm.eq]
  exact logical15_trace_mul

#print axioms Vienna35.Fifteen.stabilizer15_rank_eight
#print axioms Vienna35.Fifteen.stabilizer15_logical_split_rank
end
end Vienna35.Fifteen
