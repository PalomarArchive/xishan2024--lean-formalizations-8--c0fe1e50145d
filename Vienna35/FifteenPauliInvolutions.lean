module
public import Vienna35.FifteenPauliMatrix

@[expose] public section
namespace Vienna35.Fifteen
noncomputable section
open scoped BigOperators Matrix
open Matrix

theorem star_pauliSign (s : ZMod 2) : star (pauliSign s) = pauliSign s := by
  rcases binary_zero_or_one s with rfl|rfl <;> simp [pauliSign_zero,pauliSign_one]

theorem pauliOp_adj {n} (a b : BinaryConfig n) :
    (pauliOp a b)ᴴ = pauliSign (b ⬝ᵥ a) • pauliOp a b := by
  ext x y
  have hs : x = y+a ↔ y = x+a := by
    constructor <;> intro h <;> rw [h,add_assoc,binary_add_self,add_zero]
  by_cases h : y = x+a
  · have h' : x = y+a := hs.mpr h
    simp only [Matrix.conjTranspose_apply,pauliOp,Matrix.of_apply,
      Matrix.smul_apply,smul_eq_mul]
    rw [if_pos h', if_pos h, star_pauliSign]
    rw [h,dotProduct_add,pauliSign_add,mul_comm]
  · have h' : x ≠ y+a := fun k => h (hs.mp k)
    simp [pauliOp,h,h']

def pauliInvolution {n} (a b : BinaryConfig n) : Matrix (BinaryConfig n) (BinaryConfig n) ℂ :=
  (if b ⬝ᵥ a = 0 then 1 else Complex.I) • pauliOp a b

theorem pauliInvolution_sq {n} (a b : BinaryConfig n) :
    pauliInvolution a b * pauliInvolution a b = 1 := by
  rcases binary_zero_or_one (b ⬝ᵥ a) with h|h
  · simp [pauliInvolution,h,pauliOp_sq,pauliSign_zero]
  · simp [pauliInvolution,h,show (1 : ZMod 2) ≠ 0 by decide,pauliOp_sq,
      Matrix.smul_mul,Matrix.mul_smul,smul_smul,Complex.I_mul_I,pauliSign_one]

theorem pauliInvolution_hermitian {n} (a b : BinaryConfig n) :
    (pauliInvolution a b).IsHermitian := by
  rcases binary_zero_or_one (b ⬝ᵥ a) with h|h
  · simp [Matrix.IsHermitian,pauliInvolution,h,pauliOp_adj,pauliSign_zero]
  · simp [Matrix.IsHermitian,pauliInvolution,h,show (1 : ZMod 2) ≠ 0 by decide,
      Matrix.conjTranspose_smul,pauliOp_adj,smul_smul,pauliSign_one]

theorem pauliInvolution_comm {n} (a b c d : BinaryConfig n)
    (h : d ⬝ᵥ a = b ⬝ᵥ c) :
    pauliInvolution a b * pauliInvolution c d = pauliInvolution c d * pauliInvolution a b := by
  simp only [pauliInvolution,Matrix.smul_mul, Matrix.mul_smul,smul_smul,pauliOp_mul,h]
  rw [add_comm a c,add_comm b d]
  congr 1
  ring

#print axioms Vienna35.Fifteen.pauliInvolution_comm
#print axioms Vienna35.Fifteen.pauliInvolution_hermitian
end
end Vienna35.Fifteen
