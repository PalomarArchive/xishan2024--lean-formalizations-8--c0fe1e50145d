module
public import Vienna14.CompressionMin
public import Vienna14.DescentTaylor

@[expose] public section
namespace Vienna14
open Matrix
open scoped Matrix BigOperators

theorem tracelessPart_trace {k : ℕ} (hk : 0 < k) (M : Square k) :
    (tracelessPart M).trace = 0 := by
  have hc : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  rw [tracelessPart, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin,
    smul_eq_mul, div_mul_cancel₀ _ hc, sub_self]

theorem tracelessPart_hermitian {k : ℕ} (M : Square k) (hM : Mᴴ = M) :
    (tracelessPart M)ᴴ = tracelessPart M := by
  have ht : (starRingEnd ℂ) M.trace = M.trace := by
    change star M.trace = M.trace
    rw [← Matrix.trace_conjTranspose, hM]
  rw [tracelessPart, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, hM]
  change M - (starRingEnd ℂ) (M.trace / (k : ℂ)) • 1 = _
  rw [map_div₀, ht, map_natCast]

theorem trace_mul_tracelessPart {k : ℕ} (T B : Square k) (ht : T.trace = 0) :
    (T * tracelessPart B).trace = (T * B).trace := by
  rw [tracelessPart, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one,
    Matrix.trace_sub, Matrix.trace_smul, ht, smul_zero, sub_zero]

theorem trace_sq_re_eq_frobeniusSq {k : ℕ} (M : Square k) (hM : Mᴴ = M) :
    (M * M).trace.re = frobeniusSq M := by
  rw [show M * M = Mᴴ * M from congrArg (fun A : Square k => A * M) hM.symm,
    trace_conjTranspose_self_eq_normSq, Complex.ofReal_re, frobeniusSq]
  exact Finset.sum_comm

def crossCompression {p k : ℕ} (R : Frame p k) (Y : Frame p k) : Square k :=
  Rᴴ * Y + Yᴴ * R

theorem crossCompression_hermitian {p k : ℕ} (R Y : Frame p k) :
    (crossCompression R Y)ᴴ = crossCompression R Y := by
  simp only [crossCompression, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]
  exact add_comm _ _

/-- The linear coefficient from squaring one traceless Hermitian compression. -/
theorem variation_first_coeff {p k : ℕ} (T : Square k) (R Y : Frame p k)
    (hT : Tᴴ = T) (ht : T.trace = 0) :
    (T * tracelessPart (crossCompression R Y) +
        tracelessPart (crossCompression R Y) * T).trace.re =
      4 * (Yᴴ * R * T).trace.re := by
  rw [Matrix.trace_add, Matrix.trace_mul_comm (tracelessPart (crossCompression R Y)) T,
    trace_mul_tracelessPart T _ ht, crossCompression, Matrix.mul_add, Matrix.trace_add]
  have hstar : (T * (Rᴴ * Y)).trace.re = (Yᴴ * R * T).trace.re := by
    have hh : (Yᴴ * R * T)ᴴ = T * (Rᴴ * Y) := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hT]
    rw [← hh, Matrix.trace_conjTranspose]
    exact Complex.conj_re _
  simp only [Complex.add_re]
  rw [hstar, Matrix.trace_mul_comm T (Yᴴ * R)]
  ring

/-- The quadratic matrix coefficient after subtracting the fixed scalar part. -/
noncomputable def secondCompression {p k : ℕ} (T : Square k) (D : Square p) (Y : Frame p k) :
    Square k :=
  Yᴴ * D * Y - (2 : ℂ)⁻¹ • ((Yᴴ * Y) * T + T * (Yᴴ * Y))

/-- The quadratic coefficient of one squared residual: norm of the
linear residue plus the two traces of the manuscript's formula. -/
theorem variation_second_coeff {p k : ℕ} (T : Square k) (R Y : Frame p k)
    (D : Square p) (ht : T.trace = 0) :
    (T * tracelessPart (secondCompression T D Y) +
      tracelessPart (crossCompression R Y) * tracelessPart (crossCompression R Y) +
      tracelessPart (secondCompression T D Y) * T).trace.re =
      frobeniusSq (tracelessPart (crossCompression R Y)) +
        2 * (T * ((Yᴴ * D) * Y)).trace.re - 2 * ((T * T) * (Yᴴ * Y)).trace.re := by
  simp only [Matrix.trace_add]
  rw [Matrix.trace_mul_comm (tracelessPart (secondCompression T D Y)) T,
    trace_mul_tracelessPart T _ ht]
  simp only [Complex.add_re]
  rw [trace_sq_re_eq_frobeniusSq _ (tracelessPart_hermitian _ (crossCompression_hermitian R Y))]
  have hm : (T * secondCompression T D Y).trace =
      (T * (Yᴴ * D * Y)).trace - ((T*T) * (Yᴴ * Y)).trace := by
    rw [secondCompression, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_add,
      Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_add]
    have ha : (T * ((Yᴴ * Y) * T)).trace = ((T*T) * (Yᴴ*Y)).trace := by
      rw [Matrix.trace_mul_comm T ((Yᴴ * Y) * T)]
      rw [Matrix.mul_assoc, Matrix.trace_mul_comm (Yᴴ * Y) (T*T)]
    rw [ha, ← Matrix.mul_assoc T T, smul_eq_mul]
    ring
  rw [hm, Complex.sub_re]
  ring

end Vienna14
#print axioms Vienna14.variation_first_coeff
#print axioms Vienna14.variation_second_coeff

