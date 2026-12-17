module
public import Vienna35.GraphCharacterCut
public import Mathlib.FieldTheory.Finite.Trace
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

@[expose] public section
namespace Vienna35
noncomputable section
open scoped BigOperators Classical ComplexConjugate

variable (F : Type*) [Field F] [Fintype F] [Algebra (ZMod (ringChar F)) F]
local instance finiteFieldRingCharNeZero : NeZero (ringChar F) := ⟨CharP.ringChar_ne_zero_of_finite F⟩

/-- The actual trace character appearing in the graph-state amplitude. -/
def traceAddChar : AddChar F ℂ :=
  ZMod.stdAddChar.compAddMonoidHom (Algebra.trace (ZMod (ringChar F)) F).toAddMonoidHom

theorem traceAddChar_nontrivial : traceAddChar F ≠ 0 := by
  obtain ⟨b,hb⟩ := FiniteField.trace_to_zmod_nondegenerate F (a := 1) one_ne_zero
  simp only [one_mul] at hb
  intro h
  have hh := congrArg (fun ψ : AddChar F ℂ => ψ b) h
  have hh' : ZMod.stdAddChar (Algebra.trace (ZMod (ringChar F)) F b) = ZMod.stdAddChar (0 : ZMod (ringChar F)) := by
    simpa [traceAddChar] using hh
  exact hb (ZMod.injective_stdAddChar hh')

def finiteFieldPhase : FieldPhase F where
  χ := traceAddChar F
  zero := (traceAddChar F).map_zero_eq_one
  add := (traceAddChar F).map_add_eq_mul
  star_neg a := by
    let k := Algebra.trace (ZMod (ringChar F)) F a
    change star (ZMod.stdAddChar k) =
      ZMod.stdAddChar (Algebra.trace (ZMod (ringChar F)) F (-a))
    rw [map_neg]
    simp only [ZMod.stdAddChar_apply]
    rw [AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]
    rfl
  sum_zero := AddChar.sum_eq_zero_iff_ne_zero.mpr (traceAddChar_nontrivial F)

theorem finiteFieldPhase_formula (a : F) :
    (finiteFieldPhase F).χ a = Complex.exp
      (2 * Real.pi * Complex.I * (Algebra.trace (ZMod (ringChar F)) F a).val / (ringChar F)) := by
  change ZMod.stdAddChar (Algebra.trace (ZMod (ringChar F)) F a) = _
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]

#print axioms Vienna35.finiteFieldPhase_formula
end
end Vienna35
