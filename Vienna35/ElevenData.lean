module
public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FinCases
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Field.ZMod

@[expose] public section
namespace Vienna35.Eleven

instance factPrime3 : Fact (Nat.Prime 3) := ⟨by decide⟩
abbrev F3 := ZMod 3
abbrev F4 := QuadraticAlgebra (ZMod 2) 1 1

theorem quadraticCheckF4 : ∀ r : ZMod 2, r ^ 2 ≠ 1 + 1 * r :=
  of_decide_eq_true rfl
instance factQuadraticIrreducibleF4 : Fact (∀ r : ZMod 2, r ^ 2 ≠ 1 + 1 * r) :=
  ⟨quadraticCheckF4⟩

instance : DecidableEq F4 := fun a b =>
  if h : a.re = b.re ∧ a.im = b.im then isTrue (QuadraticAlgebra.ext h.1 h.2)
  else isFalse (fun he => h ⟨congrArg QuadraticAlgebra.re he, congrArg QuadraticAlgebra.im he⟩)

def gf4decode (x : Nat) : F4 := ⟨((x % 2 : Nat) : ZMod 2), ((x / 2 % 2 : Nat) : ZMod 2)⟩

def omega : F4 := gf4decode 2

theorem omega_sq : omega ^ 2 = gf4decode 3 := by
  rw [pow_two]
  change QuadraticAlgebra.omega * QuadraticAlgebra.omega = _
  rw [QuadraticAlgebra.omega_mul_omega_eq_mk]
  decide +kernel

theorem omega_pow_three : omega ^ 3 = 1 := by
  rw [show (3 : Nat) = 1 + 2 by decide, pow_add, pow_one, omega_sq]
  change QuadraticAlgebra.omega * (⟨1, 1⟩ : F4) = _
  rw [QuadraticAlgebra.omega_mul_mk]
  decide +kernel

theorem omega_pow_ne (a b : F3) (h : a ≠ b) : omega ^ a.val ≠ omega ^ b.val := by
  intro he
  have hab : a.val ≠ b.val := fun he => h (ZMod.val_injective 3 he)
  have ha := ZMod.val_lt a
  have hb := ZMod.val_lt b
  have hn : ∀ i j : Fin 3, i ≠ j → omega ^ i.val ≠ omega ^ j.val := by
    intro i j
    fin_cases i <;> fin_cases j
    all_goals first
      | exact fun h => False.elim (h rfl)
      | simp only [pow_zero, pow_one, omega_sq]
        decide +kernel
  exact hn ⟨a.val,ha⟩ ⟨b.val,hb⟩ (fun hh => hab (congrArg Fin.val hh)) he

def encodeOrder : Fin 11 → Nat := ![4,7,2,3,10,0,9,8,1,6,5]
def encodePolynomial : Fin 6 → F3 := ![2,2,1,2,0,1]

/-- Matrix for the permuted coefficients of the manuscript product polynomial. -/
def ternaryM (i : Fin 11) (j : Fin 6) : F3 :=
  if h : j.val ≤ encodeOrder i ∧ encodeOrder i - j.val < 6 then
    encodePolynomial ⟨encodeOrder i - j.val,h.2⟩ else 0

def graphRow : Fin 11 → Nat := ![0,0,0,1,2,2,2,2,1,0,0]

def quaternaryG (i j : Fin 11) : F4 :=
  gf4decode (graphRow ⟨(j.val + 11 - i.val) % 11, Nat.mod_lt _ (by decide)⟩)

def u : Fin 11 → F4 := fun i => gf4decode (![0,0,3,2,3,1,2,3,0,1,0] i)
def v : Fin 11 → F4 := fun i => gf4decode (![0,0,0,3,3,3,2,2,3,1,1] i)
def ell : Fin 6 → F3 := ![0,1,2,1,1,0]
def m₀ : Fin 6 → F3 := ![1,0,2,0,0,1]

end Vienna35.Eleven
