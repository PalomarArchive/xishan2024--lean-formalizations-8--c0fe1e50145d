module
public import Vienna35.DeterminantPerturbation
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Algebra.Polynomial.Degree.TrailingDegree

@[expose] public section
namespace Vienna35
open Filter Polynomial
open scoped Topology BigOperators

/-- Double real evaluation of an integer polynomial in the perturbation
and value variables. -/
noncomputable def perturbationEval (P : ℤ[X][X]) (t z : ℝ) : ℝ :=
  P.eval₂ (eval₂RingHom (Int.castRingHom ℝ) z) t

theorem continuous_perturbationEval (P : ℤ[X][X]) :
    Continuous (fun x : ℝ × ℝ => perturbationEval P x.1 x.2) := by
  simp only [perturbationEval, eval₂_eq_sum (p := P), Polynomial.sum]
  apply continuous_finset_sum
  intro i _
  exact (((P.coeff i).continuous_eval₂ (Int.castRingHom ℝ)).comp continuous_snd).mul
    (continuous_fst.pow _)

/-- Along roots with t>0 tending to zero and z(t)→z₀, the first nonzero
coefficient of t gives a nonzero integer polynomial vanishing at z₀. -/
theorem trailing_coefficient_vanishes_at_limit (P : ℤ[X][X]) (hP : P ≠ 0)
    (z : ℝ → ℝ) (z₀ : ℝ) (hlim : Tendsto z (𝓝[>] (0 : ℝ)) (𝓝 z₀))
    (hroot : ∀ t > 0, perturbationEval P t (z t) = 0) :
    P.trailingCoeff ≠ 0 ∧ P.trailingCoeff.eval₂ (Int.castRingHom ℝ) z₀ = 0 := by
  refine ⟨trailingCoeff_nonzero_iff_nonzero.mpr hP, ?_⟩
  let k := P.natTrailingDegree
  obtain ⟨Q, hQ⟩ : X ^ k ∣ P := X_pow_dvd_iff.mpr fun d hd =>
    coeff_eq_zero_of_lt_natTrailingDegree hd
  have hcoeff : P.trailingCoeff = Q.coeff 0 := by
    rw [trailingCoeff]
    change P.coeff k = _
    rw [hQ, mul_comm]
    simpa using (coeff_mul_X_pow (p := Q) k 0)
  have hzero : ∀ t > 0, perturbationEval Q t (z t) = 0 := by
    intro t ht
    have he := hroot t ht
    rw [hQ] at he
    simp only [perturbationEval, eval₂_mul, eval₂_pow, eval₂_X] at he
    exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero _ ht.ne')
  have h₁ : Tendsto (fun t : ℝ => perturbationEval Q t (z t)) (𝓝[>] 0)
      (𝓝 (perturbationEval Q 0 z₀)) :=
    ((continuous_perturbationEval Q).tendsto _).comp
      (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id |>.prodMk_nhds hlim)
  have h₂ : Tendsto (fun t : ℝ => perturbationEval Q t (z t)) (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact (hzero t ht).symm
  have he := tendsto_nhds_unique h₁ h₂
  simpa [perturbationEval, hcoeff] using he

#print axioms Vienna35.trailing_coefficient_vanishes_at_limit
end Vienna35
