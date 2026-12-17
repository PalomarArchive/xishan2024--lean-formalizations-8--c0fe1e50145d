module
public import Vienna14.ExecutableRatPolynomialOps
public import Vienna14.ExecutableParameterScan
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
@[expose] public section
namespace Vienna14
open Polynomial
open scoped Matrix

/-- The exact, finite rational Cramer computation. -/
def executableRationalCramer (B : ℕ) (A : Matrix (Fin B) (Fin B) ℚ)
    (b : Fin B → ℚ) (i : Fin B) : ℚ :=
  rationalDet B (fun j l => if l = i then b j else A j l) / rationalDet B A

theorem executableRationalCramer_eq (B : ℕ) (A : Matrix (Fin B) (Fin B) ℚ)
    (b : Fin B → ℚ) (i : Fin B) :
    executableRationalCramer B A b i = Matrix.cramer A b i / A.det := by
  unfold executableRationalCramer
  rw [rationalDet_eq B A, Matrix.cramer_apply]
  have he : (fun j l : Fin B => if l = i then b j else A j l) = A.updateCol i b := by
    funext j l
    simp only [Matrix.updateCol_apply]
  rw [he,rationalDet_eq]

theorem executableRationalCramer_solves (B : ℕ) (A : Matrix (Fin B) (Fin B) ℚ)
    (b : Fin B → ℚ) (hA : A.det ≠ 0) :
    A *ᵥ executableRationalCramer B A b = b := by
  have hy : executableRationalCramer B A b = A.det⁻¹ • Matrix.cramer A b := by
    funext i
    simp [executableRationalCramer_eq, div_eq_mul_inv, mul_comm]
  rw [hy,Matrix.mulVec_smul,Matrix.mulVec_cramer,smul_smul,inv_mul_cancel₀ hA,one_smul]

theorem executableRationalCramer_cast_solution (B : ℕ) (A : Matrix (Fin B) (Fin B) ℚ)
    (b : Fin B → ℚ) (x : Fin B → ℝ)
    (hunit : IsUnit (A.map (Rat.castHom ℝ)))
    (hx : (A.map (Rat.castHom ℝ)) *ᵥ x = fun i => (b i:ℝ)) :
    (fun i => (executableRationalCramer B A b i:ℝ)) = x := by
  let f := Rat.castHom ℝ
  have hdet : A.det ≠ 0 := by
    intro h
    have hn := ((Matrix.isUnit_iff_isUnit_det _).mp hunit).ne_zero
    change (f.mapMatrix A).det ≠ 0 at hn
    rw [← RingHom.map_det, h,map_zero] at hn
    exact hn rfl
  apply Matrix.mulVec_injective_iff_isUnit.mpr hunit
  rw [hx]
  ext i
  have he := congrArg (fun g : Fin B → ℚ => f (g i))
    (executableRationalCramer_solves B A b hdet)
  change ((A.map f) *ᵥ (fun j => f (executableRationalCramer B A b j))) i = f (b i)
  simpa only [Matrix.mulVec,Matrix.map_apply,dotProduct,map_sum,map_mul] using he

def executablePowerBasisPolynomial (B : ℕ) (A : Matrix (Fin B) (Fin B) ℚ)
    (b : Fin B → ℚ) : ℚ[X] :=
  rationalCoeffTrunc B (fun i => if h : i < B then executableRationalCramer B A b ⟨i,h⟩ else 0)

theorem executablePowerBasisPolynomial_coeff (B : ℕ) (A : Matrix (Fin B) (Fin B) ℚ)
    (b : Fin B → ℚ) (i : Fin B) :
    (executablePowerBasisPolynomial B A b).coeff i = executableRationalCramer B A b i := by
  simp [executablePowerBasisPolynomial,rationalCoeffTrunc_coeff,i.isLt]

#print axioms executableRationalCramer_cast_solution
end Vienna14
