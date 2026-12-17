module
public import Vienna14.ReductionAtZero
public import Mathlib.RingTheory.Trace.Defs
public import Mathlib.LinearAlgebra.Complex.Module
@[expose] public section
noncomputable section
namespace Vienna14
open scoped BigOperators

theorem trace_nilpotent_zero {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    (a : A) (ha : IsNilpotent a) : Algebra.trace K A a = 0 := by
  rw [Algebra.trace_apply]
  exact (LinearMap.isNilpotent_trace_of_isNilpotent (ha.map (Algebra.lmul K A))).eq_zero

/-- In a local summand with scalar residue field and nilpotent residue kernel,
each multiplication trace sees only the residue times the local dimension. -/
theorem trace_eq_finrank_mul_scalar_residue {K A : Type*} [Field K] [CommRing A] [Algebra K A]
    (χ : A →ₐ[K] K) (hχ : ∀ a, χ a = 0 → IsNilpotent a) (a : A) :
    Algebra.trace K A a = (Module.finrank K A : K) * χ a := by
  have hnil : IsNilpotent (a - algebraMap K A (χ a)) := hχ _ (by simp)
  have hzero := trace_nilpotent_zero (K := K) _ hnil
  rw [map_sub,sub_eq_zero,Algebra.trace_algebraMap,nsmul_eq_mul] at hzero
  exact hzero

theorem trace_real_local_form {A : Type*} [CommRing A] [Algebra ℝ A]
    (χ : A →ₐ[ℝ] ℝ) (hχ : ∀ a, χ a = 0 → IsNilpotent a) (Q u v : A) :
    Algebra.trace ℝ A (Q*u*v) = ((Module.finrank ℝ A : ℝ)*χ Q)*χ u*χ v := by
  rw [trace_eq_finrank_mul_scalar_residue χ hχ,map_mul,map_mul]
  ring

theorem trace_complex_eq_two_real (z : ℂ) : Algebra.trace ℝ ℂ z = 2*z.re := by
  rw [Algebra.trace_apply,LinearMap.trace_eq_matrix_trace ℝ Complex.basisOneI, Matrix.trace,
    Fin.sum_univ_two]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI_repr,Complex.coe_basisOneI,
    Complex.mul_re,Complex.mul_im,Algebra.lmul]
  ring

/-- The complex local contribution factors through the complex residue,
with the real trace given by 2·Re and the correct local length. -/
theorem trace_complex_local_form {A : Type*} [CommRing A] [Algebra ℝ A] [Algebra ℂ A]
    [IsScalarTower ℝ ℂ A] [Module.Finite ℂ A]
    (χ : A →ₐ[ℂ] ℂ) (hχ : ∀ a, χ a = 0 → IsNilpotent a) (Q u v : A) :
    Algebra.trace ℝ A (Q*u*v) = 2*(Module.finrank ℂ A : ℝ)*(χ Q*χ u*χ v).re := by
  let _ : Module.Finite ℝ ℂ := Module.Finite.of_basis Complex.basisOneI
  have he := trace_eq_finrank_mul_scalar_residue χ hχ (Q*u*v)
  simp only [map_mul] at he
  rw [← Algebra.trace_trace (S := ℂ),he,trace_complex_eq_two_real,Complex.mul_re]
  simp
  ring

/-- After factoring out its nilpotent kernel, the complex residue block has
the two-by-two symmetric form [a,−b;−b,−a], with determinant −|q|². -/
theorem complex_residue_block_det (q : ℂ) :
    (!![q.re, -q.im; -q.im, -q.re] : Matrix (Fin 2) (Fin 2) ℝ).det =
      -(q.re^2+q.im^2) := by
  rw [Matrix.det_fin_two]
  simp
  ring

theorem complex_residue_form_flip (q u v : ℂ) :
    (q * (Complex.I*u) * (Complex.I*v)).re = -(q*u*v).re := by
  have H : q * (Complex.I*u) * (Complex.I*v) = -(q*u*v) := by
    ring_nf
    rw [Complex.I_sq]
    ring
  rw [H,Complex.neg_re]

end Vienna14
#print axioms Vienna14.trace_real_local_form
#print axioms Vienna14.trace_complex_local_form

