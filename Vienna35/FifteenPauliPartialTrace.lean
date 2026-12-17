module
public import Vienna35.FifteenPauliMatrix
public import Vienna35.AME

@[expose] public section
namespace Vienna35.Fifteen
noncomputable section
open scoped Matrix BigOperators
open Matrix

def pauliCutTrace {n : Nat} (a b : BinaryConfig n) (S : Finset (Fin n))
    (x y : ↥S → ZMod 2) : ℂ :=
  ∑ t : {j : Fin n // j ∉ S} → ZMod 2,
    pauliOp a b ((Equiv.piEquivPiSubtypeProd (fun i => i ∈ S) (fun _ => ZMod 2)).symm (x,t))
      ((Equiv.piEquivPiSubtypeProd (fun i => i ∈ S) (fun _ => ZMod 2)).symm (y,t))

/-- A Pauli monomial drops out of the exact partial trace if it has any
nonidentity label at a discarded site. -/
theorem pauliCutTrace_zero {n : Nat} (a b : BinaryConfig n) (S : Finset (Fin n))
    (x y : ↥S → ZMod 2) (i : Fin n) (hi : i ∉ S) (h : a i ≠ 0 ∨ b i ≠ 0) :
    pauliCutTrace a b S x y = 0 := by
  classical
  let C := (Equiv.piEquivPiSubtypeProd (fun i => i ∈ S) (fun _ => ZMod 2)).symm
  have hbtrace (hb : b i ≠ 0) : pauliCutTrace a b S x y = 0 := by
    let w : BinaryConfig n := Pi.single i 1
    let shift : {j : Fin n // j ∉ S} → ZMod 2 := Pi.single ⟨i,hi⟩ 1
    have hshift (z : ↥S → ZMod 2) (t : {j : Fin n // j ∉ S} → ZMod 2) :
        C (z,(t : _ → ZMod 2) + shift) = C (z,t) + w := by
      funext j
      by_cases hj : j ∈ S
      · have hji : j ≠ i := fun e => hi (e ▸ hj)
        simp [C,Pi.add_apply,Equiv.piEquivPiSubtypeProd_symm_apply,hj,w,hji]
      · have he : (⟨j,hj⟩ : {j : Fin n // j ∉ S}) = ⟨i,hi⟩ ↔ j = i := Subtype.ext_iff
        by_cases hji : j = i
        · subst j
          simp [C,Pi.add_apply,Equiv.piEquivPiSubtypeProd_symm_apply,hi,w,shift]
        · have hne : (⟨j,hj⟩ : {j : Fin n // j ∉ S}) ≠ ⟨i,hi⟩ := fun h => hji (he.mp h)
          simp [C,Pi.add_apply,Equiv.piEquivPiSubtypeProd_symm_apply,hj,w,shift,hne,hji]
    have Hone : b i = 1 := (binary_zero_or_one (b i)).resolve_left hb
    have he := Equiv.sum_comp (Equiv.addRight shift)
      (fun t : {j : Fin n // j ∉ S} → ZMod 2 => pauliOp a b (C (x,t)) (C (y,t)))
    change (∑ t : {j : Fin n // j ∉ S} → ZMod 2,
      pauliOp a b (C (x,t+shift)) (C (y,t+shift))) = _ at he
    simp_rw [hshift] at he
    have hminus (r s : BinaryConfig n) : pauliOp a b (r+w) (s+w) = -pauliOp a b r s := by
      have hiff : s+w = r+w+a ↔ s = r+a := by
        rw [add_right_comm r w a, add_right_cancel_iff]
      simp only [pauliOp,Matrix.of_apply,hiff,dotProduct_add,pauliSign_add]
      rw [show b ⬝ᵥ w = 1 by simp [w,Hone]]
      rw [show pauliSign 1 = -1 by simp [pauliSign, show (1 : ZMod 2) ≠ 0 by decide]]
      split_ifs <;> ring
    simp_rw [hminus, Finset.sum_neg_distrib] at he
    unfold pauliCutTrace
    change (∑ t : {j : Fin n // j ∉ S} → ZMod 2, pauliOp a b (C (x,t)) (C (y,t))) = 0
    let s := ∑ t : {j : Fin n // j ∉ S} → ZMod 2, pauliOp a b (C (x,t)) (C (y,t))
    change -s = s at he
    change s = 0
    have htwo : (2 : ℂ) * s = 0 := by
      rw [two_mul]
      calc s + s = s + -s := congrArg (s + ·) he.symm
           _ = 0 := by simp
    exact (mul_eq_zero.mp htwo).resolve_left (by norm_num)
  rcases h with ha|hb
  · unfold pauliCutTrace
    apply Finset.sum_eq_zero
    intro t _
    have hne : C (y,t) ≠ C (x,t) + a := by
      intro he
      have hj : t ⟨i,hi⟩ = t ⟨i,hi⟩ + a i := by
        simpa [C,Pi.add_apply,Equiv.piEquivPiSubtypeProd_symm_apply,hi] using congrFun he i
      exact ha (add_left_cancel (show t ⟨i,hi⟩ + a i = t ⟨i,hi⟩ + 0 by simpa using hj.symm))
    change pauliOp a b (C (x,t)) (C (y,t)) = 0
    simp [pauliOp,hne]
  · exact hbtrace hb

#print axioms Vienna35.Fifteen.pauliCutTrace_zero
end
end Vienna35.Fifteen
