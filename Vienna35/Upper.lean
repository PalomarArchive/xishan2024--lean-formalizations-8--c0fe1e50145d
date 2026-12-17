module

public import Vienna35.Purity

@[expose] public section

namespace Vienna35
open scoped BigOperators Matrix
open Matrix

variable {A B : Type*} [Fintype A] [Fintype B]

noncomputable def rowWeight (v : A × B → ℂ) (i : A) : ℝ :=
  ∑ j, Complex.normSq (v (i,j))

omit [Fintype A] in
theorem normSq_reduction_le (v : A × B → ℂ) (i j : A) :
    Complex.normSq (reduction v i j) ≤ rowWeight v i * rowWeight v j := by
  have h : ‖reduction v i j‖ ≤ ∑ b : B, ‖v (i,b)‖ * ‖v (j,b)‖ := by
    unfold reduction
    simpa only [norm_mul, norm_star] using
      (norm_sum_le (Finset.univ : Finset B) (fun b => v (i,b) * star (v (j,b))))
  rw [Complex.normSq_eq_norm_sq]
  apply (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
  dsimp [rowWeight]
  simp only [Complex.normSq_eq_norm_sq]
  exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem frobenius_reduction_le (v : A × B → ℂ) :
    frobeniusSq (reduction v) ≤ (∑ x, Complex.normSq (v x)) ^ 2 := by
  calc
    frobeniusSq (reduction v) ≤ ∑ i, ∑ j, rowWeight v i * rowWeight v j :=
      Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => normSq_reduction_le v i j
    _ = (∑ x, Complex.normSq (v x)) ^ 2 := by
      simp only [← Finset.mul_sum, ← Finset.sum_mul, rowWeight, Fintype.sum_prod_type, pow_two]

theorem swapExpectation_re_le_one (v : A × B → ℂ)
    (hv : ∑ x, Complex.normSq (v x) = 1) : (swapExpectation v).re ≤ 1 := by
  rw [swapExpectation_eq_trace_sq]
  nth_rw 1 [← reduction_conjTranspose v]
  rw [trace_conj_mul, Complex.ofReal_re]
  simpa only [hv, one_pow] using frobenius_reduction_le v

end Vienna35

#print axioms Vienna35.swapExpectation_re_le_one

