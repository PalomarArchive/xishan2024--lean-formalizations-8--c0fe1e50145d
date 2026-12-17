module
public import Vienna14.QubitQuaternionKernel
public import Vienna14.CompressionCoeff
@[expose] public section
namespace Vienna14
open Matrix
open scoped Matrix
noncomputable section

theorem realTracePair_sum_right {ι : Type*} [Fintype ι] {p : ℕ}
    (Y : Frame p 2) (F : ι → Frame p 2) :
    realTracePair Y (∑ j, F j) = ∑ j, realTracePair Y (F j) := by
  simp [realTracePair, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]

theorem realTracePair_neg_right {p : ℕ} (Y Z : Frame p 2) :
    realTracePair Y (-Z) = -realTracePair Y Z := by
  simp [realTracePair, Matrix.mul_neg, Matrix.trace_neg, Complex.neg_re]

theorem exists_quaternion_orthogonal_from_relation {p m : ℕ} (r : Fin m → Frame p 2)
    (κ : Fin m → Square 2) (hj : ∀ j, IsQuaternion (κ j))
    (j₀ : Fin m) (hn : κ j₀ ≠ 0) (hrel : ∑ j, r j*κ j = 0)
    (hbound : m ≤ p) :
    ∃ Y : Frame p 2, Y ≠ 0 ∧ ∀ j Q, IsQuaternion Q → realTracePair Y (r j*Q) = 0 := by
  classical
  let I := {j : Fin m // j ≠ j₀}
  have hI : Fintype.card I < p := by
    have hm : 0 < m := j₀.isLt.trans_le (Nat.le_refl m) |> fun h => Nat.zero_lt_of_lt h
    have he : Fintype.card I = m-1 := by
      rw [Fintype.card_subtype_compl]
      simp
    omega
  obtain ⟨Y,hY,horth⟩ := exists_quaternion_orthogonal (fun j : I => r j) hI
  obtain ⟨U,hU,hκ⟩ := (hj j₀).inv_right hn
  refine ⟨Y,hY,fun j Q hQ => ?_⟩
  by_cases he : j = j₀
  · subst j
    have hsub : (∑ a : I, r a*κ a) + r j₀*κ j₀ = 0 := by
      have H : (∑ a : I, r a*κ a) = ∑ a ∈ Finset.univ.erase j₀, r a*κ a := by
        symm
        apply Finset.sum_subtype
        intro a
        simp
      rw [H,Finset.sum_erase_add _ _ (Finset.mem_univ _)]
      exact hrel
    have hsolve : r j₀*Q = -(∑ a : I, r a*(κ a*U*Q)) := by
      have he : r j₀*κ j₀ = -(∑ a : I, r a*κ a) := eq_neg_of_add_eq_zero_right hsub
      have hs := congrArg (fun A : Frame p 2 => A*U*Q) he
      simpa only [Matrix.mul_assoc,hκ,Matrix.one_mul,Matrix.neg_mul,Matrix.sum_mul] using hs
    rw [hsolve,realTracePair_neg_right,realTracePair_sum_right]
    simp only [horth _ _ (((hj _).mul hU).mul hQ),Finset.sum_const_zero,neg_zero]
  · exact horth ⟨j,he⟩ Q hQ

/-- At a nonzero stationary rank-two residual, the quaternionic
dimension count provides an entire orbit of normal directions. -/
theorem quaternion_stationary_direction {p m : ℕ} (R : Fin m → Frame p 2) (T : Fin m → Square 2)
    (hT : ∀ j, (T j)ᴴ = T j) (htr : ∀ j, (T j).trace = 0)
    (hstationary : ∑ j, R j*T j = 0) (hbound : m ≤ p)
    (hpositive : ∃ j, T j ≠ 0) :
    ∃ Y : Frame p 2, Y ≠ 0 ∧ ∀ U, IsQuaternion U → ∀ j (S : Square 2),
      Sᴴ = S → S.trace = 0 → realTracePair (Y*U) (R j*S) = 0 := by
  let r (j : Fin m) := (-Complex.I) • R j
  let κ (j : Fin m) := Complex.I • T j
  obtain ⟨j₀,hj₀⟩ := hpositive
  have hκ (j : Fin m) : IsQuaternion (κ j) := Hermitian_traceless_i_quaternion _ (hT j) (htr j)
  have hκ₀ : κ j₀ ≠ 0 := by
    dsimp [κ]
    simp [Complex.I_ne_zero,hj₀]
  have hi : Complex.I*(-Complex.I) = 1 := by rw [mul_neg,Complex.I_mul_I,neg_neg]
  have hrel : ∑ j, r j*κ j = 0 := by
    simp only [r,κ,Matrix.smul_mul,Matrix.mul_smul,smul_smul,hi,one_smul]
    exact hstationary
  obtain ⟨Y,hY,horth⟩ := exists_quaternion_orthogonal_from_relation r κ hκ j₀ hκ₀ hrel hbound
  refine ⟨Y,hY,?_⟩
  intro U hU j S hS htrace
  have hS' := Hermitian_traceless_i_quaternion S hS htrace
  rw [realTracePair_right_rotate]
  have hR : R j*S = r j*(Complex.I • S) := by
    simp [r,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
  rw [hR,Matrix.mul_assoc]
  exact horth j _ (hS'.mul hU.star)

#print axioms quaternion_stationary_direction
end
end Vienna14
