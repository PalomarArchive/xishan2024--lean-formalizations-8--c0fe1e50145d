module
public import Vienna35.FifteenBinaryGraphSeparation
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.NumberTheory.LegendreSymbol.AddCharacter

@[expose] public section
namespace Vienna35.Fifteen
noncomputable section
open scoped Matrix BigOperators
open Matrix

abbrev BinaryConfig (n : Nat) := Fin n → ZMod 2

def pauliSign (s : ZMod 2) : ℂ := if s = 0 then 1 else -1

theorem pauliSign_zero : pauliSign 0 = 1 := by simp [pauliSign]

theorem pauliSign_add (s t : ZMod 2) : pauliSign (s+t) = pauliSign s * pauliSign t := by
  have h (x : ZMod 2) : x = 0 ∨ x = 1 := by decide +revert
  rcases h s with rfl|rfl <;> rcases h t with rfl|rfl <;>
    simp [pauliSign, show (1 + 1 : ZMod 2) = 0 by decide, show (1 : ZMod 2) ≠ 0 by decide]

theorem two_eq_zero (t : ZMod 2) : t + t = 0 := by fin_cases t <;> rfl

theorem binary_add_self {n} (a : BinaryConfig n) : a+a = 0 := by
  funext i
  exact two_eq_zero (a i)

def pauliOp {n} (a b : BinaryConfig n) : Matrix (BinaryConfig n) (BinaryConfig n) ℂ :=
  Matrix.of fun x y => if y = x+a then pauliSign (dotProduct b x) else 0

theorem pauliOp_mul {n} (a b c d : BinaryConfig n) :
    pauliOp a b * pauliOp c d =
      pauliSign (dotProduct d a) • pauliOp (a+c) (b+d) := by
  ext x y
  rw [Matrix.mul_apply]
  simp only [pauliOp,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul]
  simp_rw [ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  by_cases h : y = x+(a+c)
  · have h' : y = (x+a)+c := by simpa [add_assoc] using h
    simp [h,add_assoc,dotProduct_add,add_dotProduct,pauliSign_add]
    ring
  · have h' : y ≠ (x+a)+c := by simpa [add_assoc] using h
    simp [h,h']

theorem pauliOp_zero {n} : pauliOp (0 : BinaryConfig n) 0 = 1 := by
  ext x y
  simp [pauliOp,pauliSign,Matrix.one_apply,eq_comm]

theorem pauliOp_sq {n} (a b : BinaryConfig n) :
    pauliOp a b * pauliOp a b = pauliSign (dotProduct b a) • 1 := by
  rw [pauliOp_mul,binary_add_self,binary_add_self,pauliOp_zero]

theorem binary_zero_or_one (s : ZMod 2) : s = 0 ∨ s = 1 := by decide +revert

theorem pauliSign_one : pauliSign 1 = -1 := by
  simp [pauliSign, show (1 : ZMod 2) ≠ 0 by decide]

theorem pauliSign_sum_zero {I : Type*} [Fintype I] [DecidableEq I]
    (b : I → ZMod 2) (hb : b ≠ 0) : (∑ x : I → ZMod 2, pauliSign (b ⬝ᵥ x)) = 0 := by
  classical
  have hn : ¬∀ i, b i = 0 := fun h => hb (funext h)
  obtain ⟨i,hi⟩ := not_forall.mp hn
  have hone := (binary_zero_or_one (b i)).resolve_left hi
  let χ : AddChar (I → ZMod 2) ℂ := {
    toFun := fun x => pauliSign (b ⬝ᵥ x)
    map_zero_eq_one' := by simp [pauliSign_zero]
    map_add_eq_mul' x y := by rw [dotProduct_add, pauliSign_add] }
  have hχ : χ ≠ 1 := by
    intro heq
    have he := congrArg (fun f : AddChar (I → ZMod 2) ℂ => f (Pi.single i 1)) heq
    change pauliSign (b ⬝ᵥ Pi.single i 1) = 1 at he
    rw [dotProduct_single_one, hone, pauliSign_one] at he
    norm_num at he
  exact AddChar.sum_eq_zero_of_ne_one hχ

theorem pauliOp_trace_of_nonzero {n} (a b : BinaryConfig n) (h : a ≠ 0 ∨ b ≠ 0) :
    Matrix.trace (pauliOp a b) = 0 := by
  rcases h with ha|hb
  · have hx (x : BinaryConfig n) : x ≠ x+a := by
      intro he
      exact ha (add_left_cancel (show x+a = x+0 by simpa using he.symm))
    simp [Matrix.trace, Matrix.diag, pauliOp, hx]
  · by_cases ha : a = 0
    · subst a
      simpa [Matrix.trace, Matrix.diag, pauliOp] using pauliSign_sum_zero b hb
    · have hx (x : BinaryConfig n) : x ≠ x+a := by
        intro he
        exact ha (add_left_cancel (show x+a = x+0 by simpa using he.symm))
      simp [Matrix.trace, Matrix.diag, pauliOp, hx]

#print axioms Vienna35.Fifteen.pauliOp_mul
end
end Vienna35.Fifteen
