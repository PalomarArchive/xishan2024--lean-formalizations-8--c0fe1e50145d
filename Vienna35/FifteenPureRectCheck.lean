module
public import Vienna35.PureCutCertificate
public import Vienna35.FifteenBinaryGraphSeparation
public import Vienna35.SmallMotherFields

@[expose] public section
namespace Vienna35.Fifteen
open Matrix
open scoped Matrix BigOperators

def checkPureRect (g : GraphInput) (add mul : Nat → Nat → Nat) (m p : Nat) : Bool :=
  let A := maskCut m
  (List.finRange 7).all fun i => (List.finRange 7).all fun j =>
    PureCuts.dotNat add mul ((List.finRange 8).map fun k =>
      (PureCuts.digitsAt g.fieldSize p (i.val*8+k.val), graphCoeff g (traced A k) (kept A j))) ==
      (if i=j then 1 else 0)

theorem checkPureRect_sound {F : Type} [Field F] (E : PureCuts.FieldEncoding F)
    {g : GraphInput} {m p : Nat} (h : checkPureRect g E.add E.mul m p = true) :
    Function.Injective (graphCut g E.decode (maskCut m)).mulVec := by
  let L : Matrix (Fin 7) (Fin 8) F :=
    Matrix.of fun i j => E.decode (PureCuts.digitsAt g.fieldSize p (i.val*8+j.val))
  apply Eleven.injective_of_left_inverse (L := L)
  ext i j
  have hh := beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp h i (by simp)) j (by simp))
  have hk := congrArg E.decode hh
  rw [PureCuts.decode_dotNat] at hk
  rw [Matrix.mul_apply,Matrix.one_apply, ← List.toFinset_finRange,
    List.sum_toFinset _ (List.nodup_finRange _)]
  simpa only [L,graphCut,Matrix.of_apply,List.map_map,Function.comp_def,apply_ite E.decode,E.zero,E.one] using hk

def checkPure7 (p : Nat × Nat) : Bool := checkPureRect graph7
  (fun a b => (a+b)%7) (fun a b => (a*b)%7) p.1 p.2

def checkPure8 (p : Nat × Nat) : Bool :=
  checkPureRect graph8 motherF8Add motherF8Mul p.1 p.2

local instance pureRectPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

def pure7Encoding := PureCuts.modularEncoding 7

def pure8Encoding : PureCuts.FieldEncoding MotherF8 where
  decode := motherF8Decode
  add := motherF8Add
  mul := motherF8Mul
  zero := motherF8_decode_zero
  one := motherF8_decode_one
  map_add := motherF8_decode_add
  map_mul := motherF8_decode_mul

#print axioms Vienna35.Fifteen.checkPureRect_sound
end Vienna35.Fifteen
