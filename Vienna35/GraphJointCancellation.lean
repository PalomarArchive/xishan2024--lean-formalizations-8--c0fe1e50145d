module
public import Vienna35.OddPhaseMarginal

@[expose] public section
namespace Vienna35
noncomputable section
open scoped BigOperators Classical

/-- A graph label character sums to zero along any nonzero field direction. -/
theorem fieldPhase_mul_sum {F : Type*} [Field F] [Fintype F]
    (P : FieldPhase F) {d : F} (hd : d ≠ 0) :
    (∑ z, P.χ (d*z)) = 0 := by
  simpa using (Equiv.sum_comp (Equiv.mulLeft₀ d hd) P.χ).trans P.sum_zero

/-- At a cut where two graph factors are simultaneously deficient, a uniform
pair of response values is enough: neither the underlying label vectors nor
the full branch choices need to be statistically independent. -/
theorem graph_jointResponse_cancel {F E J : Type} [Field F] [Fintype F]
    [Field E] [Fintype E] [Fintype J]
    (P : FieldPhase F) (Q : FieldPhase E) (resp : J → F × E) (weight : J → ℝ)
    (hm : ∀ u, recordWeight (V := fun _ : Unit => F × E) (fun j _ => resp j)
      weight () u = (Fintype.card (F × E) : ℝ)⁻¹)
    (d : F) (e : E) (hne : d ≠ 0 ∨ e ≠ 0) :
    (∑ j, (weight j : ℂ) * (P.χ (d * (resp j).1) * Q.χ (e * (resp j).2))) = 0 := by
  apply zero_branch_phase_of_uniform_record (V := fun _ : Unit => F × E)
    (fun j _ => resp j) weight () hm (fun x => P.χ (d*x.1) * Q.χ (e*x.2))
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, ← Finset.sum_mul]
  rcases hne with h | h
  · rw [fieldPhase_mul_sum P h, zero_mul]
  · rw [fieldPhase_mul_sum Q h, mul_zero]

#print axioms Vienna35.graph_jointResponse_cancel
end
end Vienna35
