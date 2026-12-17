module
public import Vienna14.QubitQuaternionElimination
public import Vienna14.QubitPauliTwirl
public import Vienna14.DescentTaylor
@[expose] public section
namespace Vienna14
open Matrix
open scoped Matrix
noncomputable section

theorem pauli_middle_trace_sum {p : ℕ} (Y : Frame p 2) (T : Square 2) (D : Square p)
    (htr : T.trace = 0) :
    ∑ u : Fin 4, (T * ((Y*pauliQuaternion u)ᴴ * D * (Y*pauliQuaternion u))).trace = 0 := by
  have h (u : Fin 4) : (T * ((Y*pauliQuaternion u)ᴴ * D * (Y*pauliQuaternion u))).trace =
      ((Yᴴ*D*Y) * (pauliQuaternion u*T*(pauliQuaternion u)ᴴ)).trace := by
    rw [Matrix.conjTranspose_mul]
    let U := pauliQuaternion u
    change (T * ((Uᴴ * Yᴴ) * D * (Y*U))).trace = ((Yᴴ*D*Y)*(U*T*Uᴴ)).trace
    have e₁ : T * ((Uᴴ * Yᴴ) * D * (Y*U)) = (T*Uᴴ) * ((Yᴴ*D*Y)*U) := by
      simp only [Matrix.mul_assoc]
    rw [e₁, Matrix.trace_mul_comm, Matrix.mul_assoc]
    congr 1
    simp only [Matrix.mul_assoc]
  simp_rw [h]
  rw [← Matrix.trace_sum,← Matrix.mul_sum,pauliQuaternion_twirl,htr,mul_zero,zero_smul,
    Matrix.mul_zero,Matrix.trace_zero]

theorem pauli_gram_trace_sum_pos {p : ℕ} (Y : Frame p 2) (hY : Y ≠ 0)
    (S : Square 2) (hS : 0 < S.trace.re) :
    0 < ∑ u : Fin 4, (S * ((Y*pauliQuaternion u)ᴴ * (Y*pauliQuaternion u))).trace.re := by
  let W := Yᴴ*Y
  have he (u : Fin 4) : S * ((Y*pauliQuaternion u)ᴴ * (Y*pauliQuaternion u)) =
      S * ((pauliQuaternion u)ᴴ * W * pauliQuaternion u) := by
    rw [Matrix.conjTranspose_mul]
    unfold W
    simp only [Matrix.mul_assoc]
  simp_rw [he]
  rw [← Complex.re_sum,← Matrix.trace_sum,← Matrix.mul_sum,pauliQuaternion_twirl_star,
    Matrix.mul_smul,Matrix.mul_one,Matrix.trace_smul,smul_eq_mul]
  have hpos : 0 < W.trace.re := trace_conjTranspose_self_pos Y hY
  have him : W.trace.im = 0 := by
    unfold W
    rw [trace_conjTranspose_self_eq_normSq,Complex.ofReal_im]
  change 0 < ((2*W.trace)*S.trace).re
  rw [Complex.mul_re,Complex.mul_re,Complex.mul_im]
  norm_num [him]
  positivity

theorem rank_two_residual_zero_of_variation {p m : ℕ} (R : Fin m → Frame p 2)
    (T : Fin m → Square 2) (D : Fin m → Square p) (hbound : m ≤ p)
    (hT : ∀ j, (T j)ᴴ = T j) (htr : ∀ j, (T j).trace = 0)
    (hstationary : ∑ j, R j*T j = 0)
    (hvariation : ∀ Y : Frame p 2, 0 ≤ compressionQuadratic R T D (∑ j, T j*T j) Y) :
    ∀ j, T j = 0 := by
  by_contra! hn
  obtain ⟨Y,hY,horth⟩ := quaternion_stationary_direction R T hT htr hstationary hbound hn
  let S : Square 2 := ∑ j, T j*T j
  have hS : 0 < S.trace.re := sum_hermitian_sq_trace_pos T hT hn
  let V (u : Fin 4) := Y*pauliQuaternion u
  have hfirst (u : Fin 4) (j : Fin m) :
      tracelessPart ((R j)ᴴ*(V u) + (V u)ᴴ*R j) = 0 :=
    firstTraceless_zero_of_quaternion_orthogonal (V u) (R j)
      (horth (pauliQuaternion u) (pauliQuaternion_quaternion u) j)
  have hq (u : Fin 4) : compressionQuadratic R T D S (V u) =
      2*(∑ j, (T j*((V u)ᴴ*D j*(V u))).trace).re -
      2*(S*((V u)ᴴ*(V u))).trace.re := by
    change (∑ j, frobeniusSq (tracelessPart ((R j)ᴴ*(V u) + (V u)ᴴ*R j))) +
      2*(∑ j, (T j*((V u)ᴴ*D j*(V u))).trace).re -
      2*(S*((V u)ᴴ*(V u))).trace.re = _
    simp only [hfirst,frobeniusSq,Matrix.zero_apply,map_zero,Finset.sum_const_zero,zero_add]
  have hmid : ∑ u : Fin 4, (∑ j, (T j*((V u)ᴴ*D j*(V u))).trace).re = 0 := by
    rw [← Complex.re_sum, Finset.sum_comm]
    have hh : (∑ j, ∑ u : Fin 4, (T j*((V u)ᴴ*D j*(V u))).trace) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      exact pauli_middle_trace_sum Y (T j) (D j) (htr j)
    rw [hh,Complex.zero_re]
  have hgram := pauli_gram_trace_sum_pos Y hY S hS
  have hnq : 0 ≤ ∑ u : Fin 4, compressionQuadratic R T D S (V u) :=
    Finset.sum_nonneg (fun u _ => hvariation (V u))
  simp_rw [hq] at hnq
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,hmid] at hnq
  change 0 < ∑ u : Fin 4, (S*((V u)ᴴ*(V u))).trace.re at hgram
  linarith only [hnq,hgram]

#print axioms rank_two_residual_zero_of_variation
end
end Vienna14
