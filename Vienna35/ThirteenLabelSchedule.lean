module
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fin.VecNotation

@[expose] public section
namespace Vienna35.Thirteen
open Matrix
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

/-- The manuscript's reorder function for the sixteen binary label values. -/
def e : Fin 16 → Nat := ![0,1,2,5,8,4,9,12,13,14,15,3,7,6,11,10]

def digits (q n k : Nat) (i : Fin n) : ZMod q := ((k / q ^ i.val % q : Nat) : ZMod q)

def label6 (t : Fin 144) : Nat × Nat :=
  (e ⟨t.val/9,by omega⟩,t.val/16)

def label12 (t : Fin 36) : Nat × Nat := (t.val/9,t.val/4)

def label6Response (p : Nat × Nat) (t : Fin 144) : ZMod 2 × ZMod 3 :=
  (dotProduct (digits 2 4 p.1) (digits 2 4 (label6 t).1),
   dotProduct (digits 3 2 p.2) (digits 3 2 (label6 t).2))

theorem label6_binary_uniform : ∀ a : Fin 16,
    ((Finset.univ : Finset (Fin 144)).filter (fun t => (label6 t).1 = a.val)).card = 9 := by
  decide +kernel

theorem label6_ternary_uniform : ∀ a : Fin 9,
    ((Finset.univ : Finset (Fin 144)).filter (fun t => (label6 t).2 = a.val)).card = 16 := by
  decide +kernel

theorem label6_joint_response_uniform (p : Nat × Nat)
    (hp : p = (15,4) ∨ p = (11,4) ∨ p = (7,7)) :
    ∀ a : ZMod 2 × ZMod 3,
      ((Finset.univ : Finset (Fin 144)).filter (fun t => label6Response p t = a)).card = 24 := by
  rcases hp with rfl | rfl | rfl <;> decide +kernel

theorem label6_joint_branch_count :
    ((Finset.univ : Finset (Fin 144)).image label6).card = 24 := by
  decide +kernel

theorem label12_binary_uniform : ∀ a : Fin 4,
    ((Finset.univ : Finset (Fin 36)).filter (fun t => (label12 t).1 = a.val)).card = 9 := by
  decide +kernel

theorem label12_ternary_uniform : ∀ a : Fin 9,
    ((Finset.univ : Finset (Fin 36)).filter (fun t => (label12 t).2 = a.val)).card = 4 := by
  decide +kernel

theorem label12_joint_branch_count :
    ((Finset.univ : Finset (Fin 36)).image label12).card = 12 := by
  decide +kernel

#print axioms Vienna35.Thirteen.label6_joint_response_uniform
#print axioms Vienna35.Thirteen.label12_joint_branch_count
end Vienna35.Thirteen
