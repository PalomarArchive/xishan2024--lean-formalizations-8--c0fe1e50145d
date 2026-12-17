module
public import Vienna35.GraphCharacterCut
public import Mathlib.LinearAlgebra.Matrix.Hermitian

@[expose] public section
namespace Vienna35.LongOddMother
noncomputable section
open Matrix
open scoped BigOperators Matrix Classical

variable {F I : Type*} [Field F] [fF : Fintype F] [fI : Fintype I] [dI : DecidableEq I]
variable (P : FieldPhase F)

/-- Weyl convention with the half-shift phase. This convention yields an
ordinary representation on a symplectically isotropic additive code. -/
def weyl (a b : I → F) : Matrix (I → F) (I → F) ℂ :=
  Matrix.of fun x y => if y = x+a then P.χ (dotProduct b x + dotProduct b a / 2) else 0

theorem weyl_zero : weyl P (0 : I → F) 0 = 1 := by
  ext x y
  simp only [weyl,Matrix.of_apply,add_zero,zero_dotProduct,zero_div,P.zero,Matrix.one_apply]
  by_cases h : x = y <;> simp [h,eq_comm]

theorem weyl_mul (h2 : (2:F) ≠ 0) (a b c d : I → F) :
    weyl P a b * weyl P c d =
      P.χ ((dotProduct d a - dotProduct b c)/2) • weyl P (a+c) (b+d) := by
  ext x y
  rw [Matrix.mul_apply]
  simp only [weyl,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul]
  simp_rw [ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  by_cases h : y = x+(a+c)
  · have hh : y = (x+a)+c := h.trans (add_assoc x a c).symm
    simp [h, ← P.add,dotProduct_add,add_dotProduct]
    congr 1
    field_simp
    ring_nf
    rw [if_pos trivial]
  · have hh : y ≠ (x+a)+c := by simpa only [add_assoc] using h
    simp [h,hh]

theorem weyl_mul_isotropic (h2 : (2:F) ≠ 0) (a b c d : I → F)
    (h : dotProduct d a = dotProduct b c) :
    weyl P a b * weyl P c d = weyl P (a+c) (b+d) := by
  rw [weyl_mul P h2,h,sub_self,zero_div,P.zero,one_smul]

theorem weyl_adjoint (h2 : (2:F) ≠ 0) (a b : I → F) :
    (weyl P a b)ᴴ = weyl P (-a) (-b) := by
  ext x y
  rw [Matrix.conjTranspose_apply]
  simp only [weyl,Matrix.of_apply]
  by_cases h : x = y+a
  · have hh : y = x + -a := eq_add_neg_iff_add_eq.mpr h.symm
    rw [if_pos h,if_pos hh,P.star_neg]
    simp only [neg_dotProduct,dotProduct_neg,neg_neg]
    rw [h,dotProduct_add]
    congr 1
    field_simp
    ring
  · have hh : y ≠ x + -a := fun e => h (eq_add_neg_iff_add_eq.mp e).symm
    simp [h,hh]

theorem weyl_trace_zero (a b : I → F) (h : a ≠ 0 ∨ b ≠ 0) :
    Matrix.trace (weyl P a b) = 0 := by
  by_cases ha : a = 0
  · subst a
    have hb : b ≠ 0 := h.resolve_left (not_not_intro rfl)
    have hsum := phase_linear_sum P b
    have hfin : @Pi.instFintype I (fun _ => F) (fun a b => Classical.propDecidable (a=b))
        fI (fun _ => fF) = @Pi.instFintype I (fun _ => F) dI fI (fun _ => fF) :=
      Subsingleton.elim _ _
    rw [hfin] at hsum
    simpa [Matrix.trace,Matrix.diag,weyl,dotProduct,hb] using hsum
  · have hneq (x : I → F) : x ≠ x+a := by
      intro ex
      exact ha (add_left_cancel (show x+a = x+0 by simpa using ex.symm))
    simp [Matrix.trace,Matrix.diag,weyl,hneq]

theorem phase_exists_ne_one : ∃ t : F, P.χ t ≠ 1 := by
  by_contra! h
  have hc : ((Fintype.card F : ℕ) : ℂ) = 0 := by simpa [h] using P.sum_zero
  exact (Nat.cast_ne_zero.mpr Fintype.card_ne_zero) hc

#print axioms weyl_mul_isotropic
#print axioms weyl_adjoint
#print axioms weyl_trace_zero
end
end Vienna35.LongOddMother
