module
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Analysis.Complex.Basic
@[expose] public section
noncomputable section
namespace Vienna14

/-- A nonzero complex residue form is explicitly real-congruent to one
positive and one negative square, independent of its phase. -/
theorem complex_residue_congruence (q : ℂ) (hq : q ≠ 0) :
    ∃ e : (ℝ × ℝ) ≃ₗ[ℝ] ℂ, ∀ u v : ℝ × ℝ,
      (q * e u * e v).re = u.1*v.1-u.2*v.2 := by
  obtain ⟨r,hr⟩ := IsAlgClosed.exists_pow_nat_eq q⁻¹ (n := 2) (by decide)
  have hr0 : r ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide)] at hr
    exact inv_ne_zero hq hr.symm
  let L : ℂ ≃ₗ[ℝ] ℂ := (LinearEquiv.smulOfUnit (M := ℂ) (Units.mk0 r hr0)).restrictScalars ℝ
  let e := Complex.equivRealProdCLM.symm.toLinearEquiv.trans L
  refine ⟨e,fun u v => ?_⟩
  have hqrr : q*r^2 = 1 := by rw [hr,mul_inv_cancel₀ hq]
  change (q*(r*Complex.equivRealProdCLM.symm u)*(r*Complex.equivRealProdCLM.symm v)).re = _
  rw [show q*(r*Complex.equivRealProdCLM.symm u)*(r*Complex.equivRealProdCLM.symm v) =
    (q*r^2)*(Complex.equivRealProdCLM.symm u*Complex.equivRealProdCLM.symm v) by ring, hqrr,one_mul]
  simp [Complex.mul_re]

end Vienna14
#print axioms Vienna14.complex_residue_congruence

