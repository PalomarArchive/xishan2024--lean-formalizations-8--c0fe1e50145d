module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Span.Basic
public import Mathlib.Tactic.Ring

@[expose] public section

namespace Vienna14
open Matrix
open scoped BigOperators Matrix

abbrev Square (n : ℕ) := Matrix (Fin n) (Fin n) ℂ
abbrev Frame (n k : ℕ) := Matrix (Fin n) (Fin k) ℂ

def Isometry {n k : ℕ} (X : Frame n k) : Prop := Xᴴ * X = 1

def IsScalar {k : ℕ} (H : Square k) : Prop :=
  ∃ z : ℂ, H = z • (1 : Square k)

def compressedPair {n k : ℕ} (X : Frame n k) (A B : Square n) : Square k :=
  Xᴴ * Aᴴ * B * X

/-- Orthogonal-projection formulation of Knill–Laflamme, without normalization of E. -/
def CorrectsProjection {n k : ℕ} (X : Frame n k) (E : Submodule ℂ (Square n)) :
    Prop :=
  ∀ A ∈ E, ∀ B ∈ E, ∃ z : ℂ,
    (X * Xᴴ) * Aᴴ * B * (X * Xᴴ) = z • (X * Xᴴ)

/-- Matrix-frame formulation using an orthonormal basis of the code. -/
def Corrects {n k : ℕ} (X : Frame n k) (E : Submodule ℂ (Square n)) : Prop :=
  ∀ A ∈ E, ∀ B ∈ E, IsScalar (compressedPair X A B)

theorem projection_iff_compressedPair {n k : ℕ} (X : Frame n k)
    (hX : Isometry X) (A B : Square n) (z : ℂ) :
    (X * Xᴴ) * Aᴴ * B * (X * Xᴴ) = z • (X * Xᴴ) ↔
      compressedPair X A B = z • 1 := by
  constructor
  · intro h
    have hp := congrArg (fun M : Square n => Xᴴ * M * X) h
    have hleft :
        Xᴴ * ((X * Xᴴ) * Aᴴ * B * (X * Xᴴ)) * X =
        (Xᴴ * X) * compressedPair X A B * (Xᴴ * X) := by
      simp only [compressedPair, Matrix.mul_assoc]
    have hright : Xᴴ * (X * Xᴴ) * X = (Xᴴ * X) * (Xᴴ * X) := by
      simp only [Matrix.mul_assoc]
    rw [hleft, Matrix.mul_smul, Matrix.smul_mul, hright] at hp
    have hi : Xᴴ * X = 1 := hX
    simpa only [hi, Matrix.one_mul, Matrix.mul_one] using hp
  · intro h
    have hp := congrArg (fun M : Square k => X * M * Xᴴ) h
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one] at hp
    have hh : X * compressedPair X A B * Xᴴ =
        (X * Xᴴ) * Aᴴ * B * (X * Xᴴ) := by
      simp only [compressedPair, Matrix.mul_assoc]
    rwa [hh] at hp

theorem correctsProjection_iff_corrects {n k : ℕ} {X : Frame n k}
    (hX : Isometry X) (E : Submodule ℂ (Square n)) :
    CorrectsProjection X E ↔ Corrects X E := by
  simp only [CorrectsProjection, Corrects, IsScalar, projection_iff_compressedPair X hX]

theorem scalar_iff_trace_residual_zero {k : ℕ} (hk : 0 < k) (H : Square k) :
    IsScalar H ↔ (k : ℂ) • H - Matrix.trace H • (1 : Square k) = 0 := by
  have hk' : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  constructor
  · rintro ⟨z, rfl⟩
    rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_smul, smul_eq_mul,
      mul_comm (k : ℂ), sub_self]
  · intro h
    have he := sub_eq_zero.mp h
    refine ⟨(k : ℂ)⁻¹ * Matrix.trace H, ?_⟩
    have hscaled := congrArg (fun M : Square k => (k : ℂ)⁻¹ • M) he
    simpa only [smul_smul, inv_mul_cancel₀ hk', one_smul] using hscaled

theorem matrix_fin_one_scalar (H : Square 1) : IsScalar H := by
  refine ⟨H 0 0, ?_⟩
  ext i j
  fin_cases i
  fin_cases j
  simp

theorem rankOneFrame_corrects {n : ℕ} (X : Frame n 1)
    (E : Submodule ℂ (Square n)) : Corrects X E := by
  intro A _ B _
  exact matrix_fin_one_scalar _

end Vienna14

#print axioms Vienna14.correctsProjection_iff_corrects
#print axioms Vienna14.scalar_iff_trace_residual_zero
#print axioms Vienna14.rankOneFrame_corrects
