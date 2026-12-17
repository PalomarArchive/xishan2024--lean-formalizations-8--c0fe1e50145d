module
public import Vienna35.FifteenMaskCorrespondence
public import Vienna35.FifteenPauliPartialTrace

@[expose] public section
namespace Vienna35.Fifteen
noncomputable section
open Matrix
open scoped Matrix BigOperators

def wordTail : List PauliMask :=
  ((List.range' 1 63).map wordAt) ++ ((List.range' 1 63).flatMap indexedGroupChunk)

theorem maskWords_cons :
    maskWords genMasks.reverse = (0,0) :: wordTail := by
  rw [maskWords_indexed]
  rfl

theorem wordTail_weight_gt {m : PauliMask} (hm : m ∈ wordTail) :
    7 < popMask (suppMask m) := by
  rw [wordTail,List.mem_append] at hm
  rcases hm with hm|hm
  · obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hm
    have hk' := List.mem_range'.mp hk
    exact indexed_weight_gt_seven (by omega) (by omega)
  · obtain ⟨j,hj,hm⟩ := List.mem_flatMap.mp hm
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hm
    have hi' := List.mem_range.mp hi
    have hj' := List.mem_range'.mp hj
    exact indexed_weight_gt_seven (by omega) (by omega)

theorem stabilizerWords_cons (G : List (Matrix (BinaryConfig 15) (BinaryConfig 15) ℂ)) :
    ∃ l, stabilizerWords G = 1::l := by
  induction G with
  | nil => exact ⟨[],rfl⟩
  | cons g G ih =>
    obtain ⟨l,hl⟩ := ih
    refine ⟨l ++ (1::l).map (g*·),?_⟩
    simp [stabilizerWords,hl]

theorem labelRep_trace_zero {m : PauliMask} {A : Matrix (BinaryConfig 15) (BinaryConfig 15) ℂ}
    (hA : LabelRep m A) (hm : 0 < popMask (suppMask m)) : A.trace = 0 := by
  obtain ⟨z,rfl⟩ := hA
  rw [Matrix.trace_smul, pauliOp_trace_of_nonzero, smul_zero]
  by_contra! h
  have hbits (i : Nat) (hi : i < 15) : (suppMask m).testBit i = false := by
    have hx := congrFun h.1 ⟨i,hi⟩
    have hy := congrFun h.2 ⟨i,hi⟩
    change (if m.1.testBit i then (1 : ZMod 2) else 0) = 0 at hx
    change (if m.2.testBit i then (1 : ZMod 2) else 0) = 0 at hy
    simpa [suppMask,Nat.testBit_or] using
      And.intro (show m.1.testBit i = false from by simpa [show (1 : ZMod 2) ≠ 0 by decide] using hx)
        (show m.2.testBit i = false from by simpa [show (1 : ZMod 2) ≠ 0 by decide] using hy)
  have hz : (List.range 15).filter (suppMask m).testBit = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro i hi
    obtain ⟨hi',ht⟩ := List.mem_filter.mp hi
    rw [hbits i (List.mem_range.mp hi')] at ht
    contradiction
  simpa [popMask,hz] using hm

theorem trace_sum_zero_of_labels
    {L : List PauliMask} {W : List (Matrix (BinaryConfig 15) (BinaryConfig 15) ℂ)}
    (h : List.Forall₂ LabelRep L W) (hL : ∀ m ∈ L, 0 < popMask (suppMask m)) :
    W.sum.trace = 0 := by
  induction h with
  | nil => simp
  | @cons p A L W hp hrel ih =>
    rw [List.sum_cons,Matrix.trace_add, labelRep_trace_zero hp (hL p (by simp)),
      ih (fun m hm => hL m (by simp [hm])),add_zero]

theorem stabilizer15_trace : Matrix.trace stabilizer15 = 8 := by
  unfold stabilizer15
  rw [stabilizerProjector_expand]
  have hl := stabilizerWords_labelRep genMasks.reverse
  obtain ⟨L,hL⟩ := stabilizerWords_cons (genMasks.reverse.map manuscriptGenPauli)
  rw [maskWords_cons, hL] at hl
  rw [hL, List.sum_cons, Matrix.trace_smul, Matrix.trace_add,
    trace_sum_zero_of_labels (List.forall₂_cons.mp hl).2
      (fun m hm => Nat.zero_lt_of_lt (wordTail_weight_gt hm)), add_zero, Matrix.trace_one]
  rw [List.length_map,List.length_reverse,show genMasks.length = 12 by decide +kernel]
  simp [Fintype.card_fun,ZMod.card]
  norm_num

#print axioms Vienna35.Fifteen.stabilizer15_trace
end
end Vienna35.Fifteen
