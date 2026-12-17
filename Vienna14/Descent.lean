module
public import Vienna14.Twirl

@[expose] public section
namespace Vienna14
open Matrix
open scoped BigOperators Matrix

/-- The actual manuscript's direction, in the common support coordinates. -/
noncomputable def descentDirection {p k r : ℕ} (L : Frame p r) (J : Frame k r)
    (F : Square r) : Frame p k := Complex.I • (L * F * Jᴴ)

theorem descentDirection_gram {p k r : ℕ} (L : Frame p r) (J : Frame k r)
    (F : Square r) (hF : Fᴴ = F) (D : Square p) :
    (descentDirection L J F)ᴴ * D * descentDirection L J F =
      J * F * (Lᴴ * D * L) * F * Jᴴ := by
  rw [descentDirection, Matrix.conjTranspose_smul]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  change (Complex.I * (starRingEnd ℂ) Complex.I) • _ = _
  rw [Complex.conj_I, mul_neg, Complex.I_mul_I, neg_neg, one_smul]
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hF,
    Matrix.mul_assoc]

theorem descentDirection_first_zero {p k r : ℕ}
    (L : Frame p r) (J : Frame k r) (F : Square r) (hF : Fᴴ = F)
    (R : Frame p k) (a : ℝ) (ha : Rᴴ * L = (a : ℂ) • J) :
    Rᴴ * descentDirection L J F + (descentDirection L J F)ᴴ * R = 0 := by
  have hA : Rᴴ * descentDirection L J F = (Complex.I * (a : ℂ)) • (J * F * Jᴴ) := by
    rw [descentDirection, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      ha, Matrix.smul_mul, Matrix.smul_mul, smul_smul]
  have hB := congrArg (fun M : Square k => Mᴴ) hA
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_conjTranspose, hF, Matrix.mul_assoc] at hB
  rw [hA, hB]
  change _ + ((starRingEnd ℂ) (Complex.I * (a : ℂ))) • _ = _
  simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul, neg_smul,
    Matrix.mul_assoc, add_neg_cancel]

/-- A Hermitian direction family satisfying the trace twirl cancels the
traceless middle term in the second variation. -/
theorem descent_middle_sum {p k r : ℕ} {ι : Type*} [Fintype ι]
    (L : Frame p r) (J : Frame k r) (T : Square k) (D : Square p)
    (F : ι → Square r) (hF : ∀ i, (F i)ᴴ = F i)
    (hTwirl : ∀ Z : Square r, (∑ i, F i * Z * F i) = Z.trace • (1 : Square r))
    (hT : (Jᴴ * T * J).trace = 0) :
    (∑ i, (T * ((descentDirection L J (F i))ᴴ * D *
      descentDirection L J (F i))).trace) = 0 := by
  let K := Jᴴ * T * J
  let Z := Lᴴ * D * L
  have hlocal (i : ι) : (T * ((descentDirection L J (F i))ᴴ * D *
      descentDirection L J (F i))).trace = ((F i * K * F i) * Z).trace := by
    rw [descentDirection_gram L J _ (hF i)]
    have hs : T * (J * F i * Z * F i * Jᴴ) =
        (T * J * F i * Z * F i) * Jᴴ := by simp only [Matrix.mul_assoc]
    rw [hs, Matrix.trace_mul_comm]
    have hs' : Jᴴ * (T * J * F i * Z * F i) = (K * F i * Z) * F i := by
      simp only [K, Matrix.mul_assoc]
    rw [hs', Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  simp_rw [hlocal]
  rw [← Matrix.trace_sum, ← Matrix.sum_mul, hTwirl]
  simp only [K, hT, zero_smul, Matrix.zero_mul, Matrix.trace_zero]

/-- The same directions sum to the projection onto the common support,
scaled by the square norm of L (in trace form). -/
theorem descent_gram_sum {p k r : ℕ} {ι : Type*} [Fintype ι]
    (L : Frame p r) (J : Frame k r) (F : ι → Square r)
    (hF : ∀ i, (F i)ᴴ = F i)
    (hTwirl : ∀ Z : Square r, (∑ i, F i * Z * F i) = Z.trace • (1 : Square r)) :
    (∑ i, (descentDirection L J (F i))ᴴ * descentDirection L J (F i)) =
      (Lᴴ * L).trace • (J * Jᴴ) := by
  have he (i : ι) : (descentDirection L J (F i))ᴴ * descentDirection L J (F i) =
      J * (F i * (Lᴴ * L) * F i) * Jᴴ := by
    have h := descentDirection_gram L J _ (hF i) (1 : Square p)
    simpa only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc] using h
  simp_rw [he]
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, hTwirl, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one]

end Vienna14
#print axioms Vienna14.descentDirection_first_zero
#print axioms Vienna14.descent_middle_sum
#print axioms Vienna14.descent_gram_sum

