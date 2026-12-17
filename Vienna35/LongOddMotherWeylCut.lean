module
public import Vienna35.LongOddMotherWeyl
public import Vienna35.OddCoupling

@[expose] public section
namespace Vienna35.LongOddMother
noncomputable section
open Matrix
open scoped BigOperators Matrix Classical

variable {F : Type*} [Field F] [Fintype F]
variable (P : FieldPhase F)

def fieldCutJoin {n : ℕ} (S : Finset (Fin n)) :=
  (Equiv.piEquivPiSubtypeProd (fun i => i ∈ S) (fun _ => F)).symm

def weylCutTrace {n : ℕ} (a b : Fin n → F) (S : Finset (Fin n))
    (x y : ↥S → F) : ℂ :=
  ∑ t : {j : Fin n // j ∉ S} → F, weyl P a b
    (fieldCutJoin (F := F) S (x,t)) (fieldCutJoin (F := F) S (y,t))

theorem weyl_cut_zero {n : ℕ} (a b : Fin n → F) (S : Finset (Fin n))
    (x y : ↥S → F) (i : Fin n) (hi : i ∉ S) (h : a i ≠ 0 ∨ b i ≠ 0) :
    weylCutTrace P a b S x y = 0 := by
  let C := fieldCutJoin (F := F) S
  rcases h with ha | hb
  · unfold weylCutTrace
    apply Finset.sum_eq_zero
    intro t _
    have hne : C (y,t) ≠ C (x,t) + a := by
      intro he
      have hj : t ⟨i,hi⟩ = t ⟨i,hi⟩ + a i := by
        simpa [C,fieldCutJoin,Pi.add_apply,Equiv.piEquivPiSubtypeProd_symm_apply,hi] using congrFun he i
      exact ha (add_left_cancel (show t ⟨i,hi⟩ + a i = t ⟨i,hi⟩ + 0 by simpa using hj.symm))
    change weyl P a b (C (x,t)) (C (y,t)) = 0
    simp [weyl,hne]
  · obtain ⟨c,hc⟩ := phase_exists_ne_one P
    let v := c / b i
    let w : Fin n → F := Pi.single i v
    let shift : {j : Fin n // j ∉ S} → F := Pi.single ⟨i,hi⟩ v
    have hshift (z : ↥S → F) (t : {j : Fin n // j ∉ S} → F) :
        C (z,t + shift) = C (z,t) + w := by
      funext j
      by_cases hj : j ∈ S
      · have hji : j ≠ i := fun e => hi (e ▸ hj)
        simp [C,fieldCutJoin,Pi.add_apply,Equiv.piEquivPiSubtypeProd_symm_apply,hj,w,hji]
      · by_cases hji : j = i
        · subst j
          simp [C,fieldCutJoin,Pi.add_apply,Equiv.piEquivPiSubtypeProd_symm_apply,hi,w,shift]
        · have hne : (⟨j,hj⟩ : {j : Fin n // j ∉ S}) ≠ ⟨i,hi⟩ := fun h => hji (Subtype.ext_iff.mp h)
          simp [C,fieldCutJoin,Pi.add_apply,Equiv.piEquivPiSubtypeProd_symm_apply,hj,w,shift,hne,hji]
    have hd : dotProduct b w = c := by
      simp [w,v,dotProduct_single,mul_div_cancel₀,mul_comm,hb]
    have hphase (r s : Fin n → F) :
        weyl P a b (r+w) (s+w) = P.χ c * weyl P a b r s := by
      have hiff : s+w = r+w+a ↔ s = r+a := by
        rw [add_right_comm r w a,add_right_cancel_iff]
      simp only [weyl,Matrix.of_apply,hiff,dotProduct_add,hd]
      split_ifs with hh
      · rw [← P.add]
        congr 1
        abel
      · rw [mul_zero]
    have he := Equiv.sum_comp (Equiv.addRight shift)
      (fun t : {j : Fin n // j ∉ S} → F => weyl P a b (C (x,t)) (C (y,t)))
    change (∑ t : {j : Fin n // j ∉ S} → F, weyl P a b (C (x,t+shift)) (C (y,t+shift))) = _ at he
    simp_rw [hshift,hphase,← Finset.mul_sum] at he
    let T := ∑ t : {j : Fin n // j ∉ S} → F, weyl P a b (C (x,t)) (C (y,t))
    change P.χ c * T = T at he
    change T = 0
    exact (mul_eq_zero.mp (show (P.χ c-1)*T = 0 by rw [sub_mul,one_mul,he,sub_self])).resolve_left
      (sub_ne_zero.mpr hc)

#print axioms weyl_cut_zero
end
end Vienna35.LongOddMother
