module
public import Vienna14.QubitQuaternionKernel
public import Vienna14.CompressionCoeff
public import Vienna14.HighRank
@[expose] public section
namespace Vienna14
open Matrix
open scoped Matrix
noncomputable section

def pauliQuaternion (j : Fin 4) : Square 2 :=
  ![quaternionMatrix 1 0, quaternionMatrix Complex.I 0,
     quaternionMatrix 0 1, quaternionMatrix 0 Complex.I] j

theorem pauliQuaternion_quaternion (j : Fin 4) : IsQuaternion (pauliQuaternion j) := by
  fin_cases j <;> exact ⟨_,_,rfl⟩

theorem pauliQuaternion_twirl (A : Square 2) :
    ∑ j : Fin 4, pauliQuaternion j * A * (pauliQuaternion j)ᴴ =
      (2*A.trace) • (1 : Square 2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliQuaternion,quaternionMatrix,Fin.sum_univ_four,Fin.sum_univ_two,Matrix.mul_apply,Matrix.vecMul,dotProduct,
      Matrix.trace,Matrix.smul_apply,Complex.conj_I] <;> ring_nf <;> try simp [pow_succ,Complex.I_mul_I] <;> ring

theorem pauliQuaternion_twirl_star (A : Square 2) :
    ∑ j : Fin 4, (pauliQuaternion j)ᴴ * A * pauliQuaternion j =
      (2*A.trace) • (1 : Square 2) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliQuaternion,quaternionMatrix,Fin.sum_univ_four,Fin.sum_univ_two,Matrix.mul_apply,Matrix.vecMul,dotProduct,
      Matrix.trace,Matrix.smul_apply,Complex.conj_I] <;> ring_nf <;> try simp [pow_succ,Complex.I_mul_I] <;> ring

/-- Orthogonality to the traceless Hermitian test directions makes the
first variation of every compressed residual traceless part vanish. -/
theorem firstTraceless_zero_of_quaternion_orthogonal {p : ℕ} (Y R : Frame p 2)
    (h : ∀ S : Square 2, Sᴴ = S → S.trace = 0 → realTracePair Y (R*S) = 0) :
    tracelessPart (Rᴴ*Y + Yᴴ*R) = 0 := by
  let B := Rᴴ*Y + Yᴴ*R
  let S := tracelessPart B
  have hB : Bᴴ = B := by simp [B,Matrix.conjTranspose_add,Matrix.conjTranspose_mul,add_comm]
  have hS : Sᴴ = S := tracelessPart_hermitian _ hB
  have htrace : S.trace = 0 := tracelessPart_trace (by omega) B
  have he : (Yᴴ * (R*S)).trace.re = 0 := h S hS htrace
  have h₁ : (S*(Yᴴ*R)).trace.re = 0 := by
    rw [Matrix.trace_mul_comm,Matrix.mul_assoc]
    exact he
  have h₂ : (S*(Rᴴ*Y)).trace.re = 0 := by
    have hc : star (S*(Yᴴ*R)).trace = (S*(Rᴴ*Y)).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose,hS,Matrix.trace_mul_comm]
    have hh := congrArg Complex.re hc
    simpa [h₁] using hh.symm
  have hz : (S*B).trace.re = 0 := by simp [B,Matrix.mul_add,Matrix.trace_add,h₁,h₂]
  apply (frobeniusSq_eq_zero_iff S).mp
  rw [← trace_sq_re_eq_frobeniusSq S hS]
  change (S*tracelessPart B).trace.re = 0
  rw [trace_mul_tracelessPart _ _ htrace]
  exact hz

#print axioms pauliQuaternion_twirl
#print axioms firstTraceless_zero_of_quaternion_orthogonal
end
end Vienna14
