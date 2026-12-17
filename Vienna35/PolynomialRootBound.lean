module
public import Vienna35.DeterminantLimit

@[expose] public section
namespace Vienna35
open Polynomial Filter
open scoped BigOperators Topology

noncomputable def coefficientMass (P : ℤ[X]) : ℝ :=
  ∑ i ∈ Finset.range (P.natDegree + 1), |(P.coeff i : ℝ)|

theorem coefficientMass_mul_X_pow (P : ℤ[X]) (k : ℕ) (hp : P ≠ 0) :
    coefficientMass (P * X ^ k) = coefficientMass P := by
  rw [coefficientMass, natDegree_mul_X_pow k hp]
  rw [show P.natDegree + k + 1 = k + (P.natDegree + 1) by omega, Finset.sum_range_add]
  have hz : (∑ i ∈ Finset.range k, |((P * X ^ k).coeff i : ℝ)|) = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [coeff_mul_X_pow', ite_eq_right (Nat.not_le.mpr (Finset.mem_range.mp hi))]
    simp
  rw [hz, zero_add, coefficientMass]
  apply Finset.sum_congr rfl
  intro i _
  rw [add_comm k i, coeff_mul_X_pow]

/-- Positive roots stay at least the reciprocal coefficient mass bound from
zero, even when the original polynomial has zero constant term. -/
theorem integer_polynomial_positive_root (P : ℤ[X]) (hP : P ≠ 0) (z L : ℝ)
    (hz : 0 < z) (hz₁ : z ≤ 1) (he : P.eval₂ (Int.castRingHom ℝ) z = 0)
    (hL : coefficientMass P ≤ L) : 1 / L ≤ z := by
  let k := P.natTrailingDegree
  obtain ⟨Q, hQ⟩ : X ^ k ∣ P := X_pow_dvd_iff.mpr fun d hd =>
    coeff_eq_zero_of_lt_natTrailingDegree hd
  have hQnz : Q ≠ 0 := by
    intro hh
    exact hP (by simp [hQ, hh])
  have hqc : Q.coeff 0 ≠ 0 := by
    have hh : P.trailingCoeff = Q.coeff 0 := by
      change P.coeff k = _
      rw [hQ, mul_comm]
      simpa using (coeff_mul_X_pow (p := Q) k 0)
    exact hh ▸ trailingCoeff_nonzero_iff_nonzero.mpr hP
  have heQ : Q.eval₂ (Int.castRingHom ℝ) z = 0 := by
    rw [hQ, eval₂_mul, eval₂_pow, eval₂_X] at he
    exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ hz.ne')
  rw [hQ, mul_comm, coefficientMass_mul_X_pow _ _ hQnz] at hL
  apply positive_root_separation Q.natDegree (fun i => Q.coeff i.val) z L hz hz₁ hqc
  · rw [Fin.sum_univ_eq_sum_range (fun i => (Q.coeff i : ℝ) * z ^ i)]
    simpa [eval₂_eq_sum_range] using heQ
  · rw [Fin.sum_univ_eq_sum_range (fun i => |(Q.coeff i : ℝ)|)]
    exact hL

theorem determinant_limit_root_gap (P : ℤ[X][X]) (hP : P ≠ 0)
    (z : ℝ → ℝ) (z₀ L : ℝ) (hlim : Tendsto z (𝓝[>] (0 : ℝ)) (𝓝 z₀))
    (hroot : ∀ t > 0, perturbationEval P t (z t) = 0)
    (hz₀ : 0 < z₀) (hz₁ : z₀ ≤ 1) (hL : coefficientMass P.trailingCoeff ≤ L) :
    1 / L ≤ z₀ := by
  obtain ⟨hn, hr⟩ := trailing_coefficient_vanishes_at_limit P hP z z₀ hlim hroot
  exact integer_polynomial_positive_root P.trailingCoeff hn z₀ L hz₀ hz₁ hr hL

#print axioms Vienna35.determinant_limit_root_gap
end Vienna35
