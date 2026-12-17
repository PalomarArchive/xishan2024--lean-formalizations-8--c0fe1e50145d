module

public import Vienna14.Span

@[expose] public section

namespace Vienna14
open Matrix
open scoped BigOperators Matrix

def compress {n k : ℕ} (X : Frame n k) (H : Square n) : Square k :=
  Xᴴ * H * X

theorem compress_add {n k : ℕ} (X : Frame n k) (H K : Square n) :
    compress X (H + K) = compress X H + compress X K := by
  simp only [compress, Matrix.mul_add, Matrix.add_mul]

theorem compress_smul {n k : ℕ} (X : Frame n k) (z : ℂ) (H : Square n) :
    compress X (z • H) = z • compress X H := by
  simp only [compress, Matrix.mul_smul, Matrix.smul_mul]

theorem compress_star {n k : ℕ} (X : Frame n k) (H : Square n) :
    compress X (Hᴴ) = (compress X H)ᴴ := by
  simp only [compress, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]

theorem IsScalar.conjTranspose {k : ℕ} {H : Square k} (h : IsScalar H) :
    IsScalar Hᴴ := by
  obtain ⟨z, rfl⟩ := h
  exact ⟨star z, by rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one]⟩

theorem IsScalar.neg {k : ℕ} {H : Square k} (h : IsScalar H) :
    IsScalar (-H) := by
  simpa only [neg_one_smul] using h.smul (-1 : ℂ)

theorem IsScalar.sub {k : ℕ} {H K : Square k} (h : IsScalar H) (j : IsScalar K) :
    IsScalar (H - K) := by
  rw [sub_eq_add_neg]
  exact h.add j.neg

/-- Hermitian real and imaginary parts of a matrix (not entrywise real and imaginary parts). -/
noncomputable def hReal {n : ℕ} (M : Square n) : Square n :=
  ((2 : ℂ)⁻¹) • (M + Mᴴ)

noncomputable def hImag {n : ℕ} (M : Square n) : Square n :=
  ((2 * Complex.I : ℂ)⁻¹) • (M - Mᴴ)

theorem compress_sub {n k : ℕ} (X : Frame n k) (H K : Square n) :
    compress X (H - K) = compress X H - compress X K := by
  simp only [compress, Matrix.mul_sub, Matrix.sub_mul]

theorem compress_hReal {n k : ℕ} (X : Frame n k) (H : Square n) :
    compress X (hReal H) = hReal (compress X H) := by
  simp only [hReal, compress_smul, compress_add, compress_star]

theorem compress_hImag {n k : ℕ} (X : Frame n k) (H : Square n) :
    compress X (hImag H) = hImag (compress X H) := by
  simp only [hImag, compress_smul, compress_sub, compress_star]

theorem hReal_add_I_hImag {n : ℕ} (M : Square n) :
    hReal M + Complex.I • hImag M = M := by
  have hi : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
  have hcoeff : Complex.I * ((2 * Complex.I : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    field_simp
  rw [hReal, hImag, smul_smul, hcoeff, ← smul_add]
  have hm : M + Mᴴ + (M - Mᴴ) = (2 : ℂ) • M := by
    rw [two_smul]
    abel
  rw [hm, smul_smul, inv_mul_cancel₀ (by norm_num), one_smul]

theorem scalar_iff_hermitian_parts {n : ℕ} (M : Square n) :
    IsScalar M ↔ IsScalar (hReal M) ∧ IsScalar (hImag M) := by
  constructor
  · intro h
    exact ⟨(h.add h.conjTranspose).smul _, (h.sub h.conjTranspose).smul _⟩
  · rintro ⟨hr, hi⟩
    rw [← hReal_add_I_hImag M]
    exact hr.add (hi.smul _)

theorem corrects_iff_diagonal_and_offDiagonal_parts {n k e : ℕ} (X : Frame n k)
    (A : Fin e → Square n) :
    Corrects X (Submodule.span ℂ (Set.range A)) ↔
      (∀ i, IsScalar (compress X ((A i)ᴴ * A i))) ∧
      ∀ i j, i < j →
        IsScalar (compress X (hReal ((A i)ᴴ * A j))) ∧
        IsScalar (compress X (hImag ((A i)ᴴ * A j))) := by
  have hp : ∀ U V : Square n, compressedPair X U V = compress X (Uᴴ * V) := by
    intro U V
    simp [compressedPair, compress, Matrix.mul_assoc]
  rw [corrects_span_iff]
  constructor
  · intro h
    refine ⟨fun i => ?_, fun i j _ => ?_⟩
    · simpa only [hp] using h _ ⟨i, rfl⟩ _ ⟨i, rfl⟩
    · rw [compress_hReal, compress_hImag, ← scalar_iff_hermitian_parts, ← hp]
      exact h _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  · rintro ⟨hd, ho⟩ _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    have hupper : ∀ i j, i < j → IsScalar (compress X ((A i)ᴴ * A j)) := by
      intro i j h
      rw [scalar_iff_hermitian_parts, ← compress_hReal, ← compress_hImag]
      exact ho i j h
    rw [hp]
    rcases lt_trichotomy i j with h | rfl | h
    · exact hupper i j h
    · exact hd i
    · simpa only [← compress_star, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        using (hupper j i h).conjTranspose

end Vienna14

#print axioms Vienna14.corrects_iff_diagonal_and_offDiagonal_parts
