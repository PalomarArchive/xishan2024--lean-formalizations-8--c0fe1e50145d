module
public import Vienna35.FifteenLogicalTrace

@[expose] public section
namespace Vienna35.Fifteen
noncomputable section
open Matrix
open scoped Matrix BigOperators

abbrev BinaryLocal {n : Nat} (S : Finset (Fin n)) := ↥S → ZMod 2

def binaryPartialTrace {n : Nat} (S : Finset (Fin n))
    (x y : BinaryLocal S) : Matrix (BinaryConfig n) (BinaryConfig n) ℂ →ₗ[ℂ] ℂ where
  toFun A :=
    let C := (Equiv.piEquivPiSubtypeProd (fun i => i ∈ S) (fun _ => ZMod 2)).symm
    ∑ t : {i : Fin n // i ∉ S} → ZMod 2, A (C (x,t)) (C (y,t))
  map_add' A B := by simp [Matrix.add_apply, Finset.sum_add_distrib]
  map_smul' c A := by simp [Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]

theorem binaryPartialTrace_zero_of_discarded {n : Nat} {a b : BinaryConfig n}
    (S : Finset (Fin n)) (x y : BinaryLocal S) (i : Fin n) (hi : i ∉ S)
    (h : a i ≠ 0 ∨ b i ≠ 0) :
    binaryPartialTrace S x y (pauliOp a b) = 0 :=
  pauliCutTrace_zero a b S x y i hi h

theorem binaryPartialTrace_one {n : Nat} (S : Finset (Fin n)) (x y : BinaryLocal S) :
    binaryPartialTrace S x y 1 = if x=y then ((2 : ℂ)^(n-S.card)) else 0 := by
  classical
  let C := (Equiv.piEquivPiSubtypeProd (fun i => i ∈ S) (fun _ => ZMod 2)).symm
  have he (t : {i : Fin n // i ∉ S} → ZMod 2) : C (x,t)=C (y,t) ↔ x=y := by simp [C]
  change (∑ t : {i : Fin n // i ∉ S} → ZMod 2, (1 : Matrix _ _ ℂ) (C (x,t)) (C (y,t))) = _
  by_cases h : x=y
  · simp [Matrix.one_apply,he,h,Fintype.card_fun,ZMod.card,Fintype.card_subtype_compl,
      Fintype.card_fin]
  · simp [Matrix.one_apply,he,h]

theorem exists_discarded_of_weight_gt {S : Finset (Fin 15)} {m : PauliMask}
    (h : S.card < popMask (suppMask m)) :
    ∃ i : Fin 15, i ∉ S ∧ (maskVec m.1 i ≠ 0 ∨ maskVec m.2 i ≠ 0) := by
  classical
  by_contra! hn
  let T := ((List.range 15).filter (suppMask m).testBit).toFinset
  have hT : T.card = popMask (suppMask m) :=
    List.toFinset_card_of_nodup ((List.nodup_range).filter _)
  have hsub : T ⊆ S.map ⟨Fin.val,Fin.val_injective⟩ := by
    intro j hj
    obtain ⟨hjr,hjt⟩ := List.mem_filter.mp (List.mem_toFinset.mp hj)
    let i : Fin 15 := ⟨j,List.mem_range.mp hjr⟩
    apply Finset.mem_map.mpr
    refine ⟨i,?_,rfl⟩
    by_contra hi
    obtain ⟨h1,h2⟩ := hn i hi
    have he : (suppMask m).testBit j = false := by
      simp only [maskVec, i] at h1 h2
      cases ha : m.1.testBit j <;> cases hb : m.2.testBit j <;>
        simp_all [suppMask,Nat.testBit_or,show (1 : ZMod 2) ≠ 0 by decide]
    rw [he] at hjt
    contradiction
  have hc := Finset.card_le_card hsub
  rw [hT,Finset.card_map] at hc
  omega

theorem binaryPartialTrace_sum_zero_of_discarded
    {L : List PauliMask} {W : List (Matrix (BinaryConfig 15) (BinaryConfig 15) ℂ)}
    (S : Finset (Fin 15)) (x y : BinaryLocal S)
    (h : List.Forall₂ LabelRep L W)
    (hL : ∀ p ∈ L, ∃ i : Fin 15, i ∉ S ∧ (maskVec p.1 i ≠ 0 ∨ maskVec p.2 i ≠ 0)) :
    binaryPartialTrace S x y W.sum = 0 := by
  induction h with
  | nil => simp
  | @cons p A L W hp hrel ih =>
    obtain ⟨j,hj,hn⟩ := hL p (by simp)
    obtain ⟨z,rfl⟩ := hp
    rw [List.sum_cons,map_add,map_smul,
      binaryPartialTrace_zero_of_discarded S x y j hj hn,smul_zero,
      ih (fun k hk => hL k (by simp [hk])),add_zero]

theorem stabilizer15_partial_trace (S : Finset (Fin 15)) (hS : S.card = 7)
    (x y : BinaryLocal S) :
    binaryPartialTrace S x y stabilizer15 = if x=y then ((1/16 : ℂ)) else 0 := by
  unfold stabilizer15
  rw [stabilizerProjector_expand]
  obtain ⟨L,hL⟩ := stabilizerWords_cons (genMasks.reverse.map manuscriptGenPauli)
  have hR := stabilizerWords_labelRep genMasks.reverse
  rw [hL,maskWords_cons] at hR
  rw [hL, List.sum_cons, map_smul,map_add,
    binaryPartialTrace_sum_zero_of_discarded S x y (List.forall₂_cons.mp hR).2
      (fun m hm => exists_discarded_of_weight_gt (hS ▸ wordTail_weight_gt hm)),
    add_zero,binaryPartialTrace_one,hS,List.length_map,List.length_reverse,
    show genMasks.length = 12 by decide +kernel]
  split_ifs <;> norm_num

#print axioms Vienna35.Fifteen.stabilizer15_partial_trace
end
end Vienna35.Fifteen
