module
public import Mathlib.Algebra.Field.MinimalAxioms
public import Vienna35.FiniteFieldPhase
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Data.Fintype.OfMap
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.NormNum
public import Mathlib.Data.Fintype.Defs

@[expose] public section
namespace Vienna35

structure SmallMotherField (q : ℕ) where
  code : Fin q
  deriving DecidableEq

def SmallMotherField.codeEquiv (q : ℕ) : SmallMotherField q ≃ Fin q where
  toFun := SmallMotherField.code
  invFun := SmallMotherField.mk
  left_inv := fun ⟨_⟩ => rfl
  right_inv := fun _ => rfl

instance (q : ℕ) : Fintype (SmallMotherField q) :=
  Fintype.ofEquiv (Fin q) (SmallMotherField.codeEquiv q).symm

abbrev MotherF8 := SmallMotherField 8
abbrev MotherF9 := SmallMotherField 9

def smBit (a i : ℕ) : ℕ := (a / 2^i) % 2
def smTrit (a i : ℕ) : ℕ := (a / 3^i) % 3

def motherF8Pack (a₀ a₁ a₂ : ℕ) : ℕ := a₀%2 + 2*(a₁%2) + 4*(a₂%2)
def motherF9Pack (a₀ a₁ : ℕ) : ℕ := a₀%3 + 3*(a₁%3)

def motherF8Add (a b : ℕ) : ℕ :=
  motherF8Pack (smBit a 0 + smBit b 0) (smBit a 1 + smBit b 1) (smBit a 2 + smBit b 2)

def motherF8Mul (a b : ℕ) : ℕ :=
  let a₀ := smBit a 0
  let a₁ := smBit a 1
  let a₂ := smBit a 2
  let b₀ := smBit b 0
  let b₁ := smBit b 1
  let b₂ := smBit b 2
  let c₃ := a₁*b₂ + a₂*b₁
  let c₄ := a₂*b₂
  motherF8Pack (a₀*b₀+c₃) (a₀*b₁+a₁*b₀+c₃+c₄) (a₀*b₂+a₁*b₁+a₂*b₀+c₄)

def motherF9Add (a b : ℕ) : ℕ :=
  motherF9Pack (smTrit a 0 + smTrit b 0) (smTrit a 1 + smTrit b 1)

def motherF9Neg (a : ℕ) : ℕ :=
  motherF9Pack (2 * smTrit a 0) (2 * smTrit a 1)

def motherF9Mul (a b : ℕ) : ℕ :=
  let a₀ := smTrit a 0
  let a₁ := smTrit a 1
  let b₀ := smTrit b 0
  let b₁ := smTrit b 1
  motherF9Pack (a₀*b₀+2*(a₁*b₁)) (a₀*b₁+a₁*b₀)

theorem motherF8Pack_lt (a b c : ℕ) : motherF8Pack a b c < 8 := by
  have ha := Nat.mod_lt a (show 0<2 by decide)
  have hb := Nat.mod_lt b (show 0<2 by decide)
  have hc := Nat.mod_lt c (show 0<2 by decide)
  unfold motherF8Pack; omega

theorem motherF9Pack_lt (a b : ℕ) : motherF9Pack a b < 9 := by
  have ha := Nat.mod_lt a (show 0<3 by decide)
  have hb := Nat.mod_lt b (show 0<3 by decide)
  unfold motherF9Pack; omega

instance : Zero MotherF8 := ⟨⟨0⟩⟩
instance : One MotherF8 := ⟨⟨1⟩⟩
instance : Add MotherF8 := ⟨fun a b => ⟨⟨motherF8Add a.code.val b.code.val, motherF8Pack_lt ..⟩⟩⟩
instance : Mul MotherF8 := ⟨fun a b => ⟨⟨motherF8Mul a.code.val b.code.val, motherF8Pack_lt ..⟩⟩⟩
instance : Neg MotherF8 := ⟨id⟩
instance : Inv MotherF8 := ⟨fun a => ⟨![0,1,5,6,7,2,3,4] a.code⟩⟩

instance : Zero MotherF9 := ⟨⟨0⟩⟩
instance : One MotherF9 := ⟨⟨1⟩⟩
instance : Add MotherF9 := ⟨fun a b => ⟨⟨motherF9Add a.code.val b.code.val, motherF9Pack_lt ..⟩⟩⟩
instance : Mul MotherF9 := ⟨fun a b => ⟨⟨motherF9Mul a.code.val b.code.val, motherF9Pack_lt ..⟩⟩⟩
instance : Neg MotherF9 := ⟨fun a => ⟨⟨motherF9Neg a.code.val, motherF9Pack_lt ..⟩⟩⟩
instance : Inv MotherF9 := ⟨fun a => ⟨![0,1,2,6,5,4,3,8,7] a.code⟩⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
instance : Field MotherF8 :=
  Field.ofMinimalAxioms _ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) ⟨0,1,by decide⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
instance : Field MotherF9 :=
  Field.ofMinimalAxioms _ (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) ⟨0,1,by decide⟩

@[simp] theorem motherF8_code_add (a b : MotherF8) : (a+b).code.val = motherF8Add a.code.val b.code.val := rfl
@[simp] theorem motherF8_code_mul (a b : MotherF8) : (a*b).code.val = motherF8Mul a.code.val b.code.val := rfl
@[simp] theorem motherF9_code_add (a b : MotherF9) : (a+b).code.val = motherF9Add a.code.val b.code.val := rfl
@[simp] theorem motherF9_code_mul (a b : MotherF9) : (a*b).code.val = motherF9Mul a.code.val b.code.val := rfl

def motherF8Decode (n : ℕ) : MotherF8 := ⟨⟨n % 8,Nat.mod_lt n (by decide)⟩⟩
def motherF9Decode (n : ℕ) : MotherF9 := ⟨⟨n % 9,Nat.mod_lt n (by decide)⟩⟩

abbrev motherF8Equiv : MotherF8 ≃ Fin 8 := SmallMotherField.codeEquiv 8
abbrev motherF9Equiv : MotherF9 ≃ Fin 9 := SmallMotherField.codeEquiv 9

@[simp] theorem motherF8_card : Fintype.card MotherF8 = 8 :=
  (Fintype.card_congr motherF8Equiv).trans (Fintype.card_fin 8)
@[simp] theorem motherF9_card : Fintype.card MotherF9 = 9 :=
  (Fintype.card_congr motherF9Equiv).trans (Fintype.card_fin 9)

@[simp] theorem motherF8_decode_zero : motherF8Decode 0 = 0 := rfl
@[simp] theorem motherF8_decode_one : motherF8Decode 1 = 1 := rfl
@[simp] theorem motherF9_decode_zero : motherF9Decode 0 = 0 := rfl
@[simp] theorem motherF9_decode_one : motherF9Decode 1 = 1 := rfl

theorem smBit_mod8 (a : ℕ) (i : Fin 3) : smBit (a%8) i.val = smBit a i.val := by
  have h0 : smBit (a%8) 0 = smBit a 0 := by unfold smBit; norm_num <;> omega
  have h1 : smBit (a%8) 1 = smBit a 1 := by unfold smBit; norm_num <;> omega
  have h2 : smBit (a%8) 2 = smBit a 2 := by unfold smBit; norm_num <;> omega
  exact Fin.cases h0 (fun j => Fin.cases h1 (fun k => Fin.cases h2 (fun k => k.elim0) k) j) i

theorem smTrit_mod9 (a : ℕ) (i : Fin 2) : smTrit (a%9) i.val = smTrit a i.val := by
  have h0 : smTrit (a%9) 0 = smTrit a 0 := by unfold smTrit; norm_num <;> omega
  have h1 : smTrit (a%9) 1 = smTrit a 1 := by unfold smTrit; norm_num <;> omega
  exact Fin.cases h0 (fun j => Fin.cases h1 (fun k => k.elim0) j) i

theorem smBit_mod8_0 (a : ℕ) : smBit (a%8) 0 = smBit a 0 := smBit_mod8 a (0 : Fin 3)
theorem smBit_mod8_1 (a : ℕ) : smBit (a%8) 1 = smBit a 1 := smBit_mod8 a (1 : Fin 3)
theorem smBit_mod8_2 (a : ℕ) : smBit (a%8) 2 = smBit a 2 := smBit_mod8 a (2 : Fin 3)

theorem smTrit_mod9_0 (a : ℕ) : smTrit (a%9) 0 = smTrit a 0 := smTrit_mod9 a (0 : Fin 2)
theorem smTrit_mod9_1 (a : ℕ) : smTrit (a%9) 1 = smTrit a 1 := smTrit_mod9 a (1 : Fin 2)

private theorem motherCode_injective (q : ℕ) : Function.Injective (fun a : SmallMotherField q => a.code.val) := by
  rintro ⟨a⟩ ⟨b⟩ h
  exact congrArg SmallMotherField.mk (Fin.ext h)

theorem motherF8_decode_add (a b : ℕ) : motherF8Decode (motherF8Add a b) = motherF8Decode a + motherF8Decode b := by
  apply motherCode_injective
  change motherF8Add a b % 8 = motherF8Add (a%8) (b%8)
  unfold motherF8Add
  rw [Nat.mod_eq_of_lt (motherF8Pack_lt ..)]
  simp only [smBit_mod8_0,smBit_mod8_1,smBit_mod8_2]

theorem motherF8_decode_mul (a b : ℕ) : motherF8Decode (motherF8Mul a b) = motherF8Decode a * motherF8Decode b := by
  apply motherCode_injective
  change motherF8Mul a b % 8 = motherF8Mul (a%8) (b%8)
  unfold motherF8Mul
  rw [Nat.mod_eq_of_lt (motherF8Pack_lt ..)]
  simp only [smBit_mod8_0,smBit_mod8_1,smBit_mod8_2]

theorem motherF9_decode_add (a b : ℕ) : motherF9Decode (motherF9Add a b) = motherF9Decode a + motherF9Decode b := by
  apply motherCode_injective
  change motherF9Add a b % 9 = motherF9Add (a%9) (b%9)
  unfold motherF9Add
  rw [Nat.mod_eq_of_lt (motherF9Pack_lt ..)]
  simp only [smTrit_mod9_0,smTrit_mod9_1]

theorem motherF9_decode_mul (a b : ℕ) : motherF9Decode (motherF9Mul a b) = motherF9Decode a * motherF9Decode b := by
  apply motherCode_injective
  change motherF9Mul a b % 9 = motherF9Mul (a%9) (b%9)
  unfold motherF9Mul
  rw [Nat.mod_eq_of_lt (motherF9Pack_lt ..)]
  simp only [smTrit_mod9_0,smTrit_mod9_1]

@[simp] theorem motherF8_decode_code (a : MotherF8) : motherF8Decode a.code.val = a := by
  apply motherCode_injective
  exact Nat.mod_eq_of_lt a.code.isLt

@[simp] theorem motherF9_decode_code (a : MotherF9) : motherF9Decode a.code.val = a := by
  apply motherCode_injective
  exact Nat.mod_eq_of_lt a.code.isLt

instance : CharP MotherF8 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by decide)
instance : CharP MotherF9 3 := (CharP.charP_iff_prime_eq_zero Nat.prime_three).mpr (by decide)

@[simp] theorem motherF8_ringChar : ringChar MotherF8 = 2 := ringChar.eq _ _
@[simp] theorem motherF9_ringChar : ringChar MotherF9 = 3 := ringChar.eq _ _

noncomputable def motherF8Phase : FieldPhase MotherF8 := by
  letI : CharP MotherF8 (ringChar MotherF8) := by rw [motherF8_ringChar]; infer_instance
  letI : Algebra (ZMod (ringChar MotherF8)) MotherF8 := ZMod.algebra _ _
  exact finiteFieldPhase MotherF8

noncomputable def motherF9Phase : FieldPhase MotherF9 := by
  letI : CharP MotherF9 (ringChar MotherF9) := by rw [motherF9_ringChar]; infer_instance
  letI : Algebra (ZMod (ringChar MotherF9)) MotherF9 := ZMod.algebra _ _
  exact finiteFieldPhase MotherF9

#print axioms motherF8Phase
#print axioms motherF9Phase
#print axioms motherF8_decode_mul
#print axioms motherF9_decode_mul
#print axioms instFieldMotherF8
#print axioms instFieldMotherF9
end Vienna35