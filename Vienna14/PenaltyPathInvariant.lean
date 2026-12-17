module
public import Vienna14.PenaltyDetPolynomial
public import Vienna14.DecisionSeparation

@[expose] public section
noncomputable section
namespace Vienna14

attribute [local irreducible] penaltyDetPolynomial modelPolynomialValue

/-- On a continuous path inside the nonzero locus of the symbolic leading
coefficient, a change in root feasibility is impossible. -/
theorem penaltyDetPolynomial_path_invariant {κ ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : MvPolynomial ι (MvPolynomial κ ℝ)) (hP : P.totalDegree ≤ 4)
    (C0 : ℝ) (hC : 0 ≤ C0)
    (a : ℝ → (κ → ℝ)) (ha : Continuous a)
    (hn : ∀ s x, 0 ≤ modelPolynomialValue P (a s) x)
    (hbounded : ∀ s ∈ Set.Icc (0 : ℝ) 1, (∃ x, modelPolynomialValue P (a s) x = 0) →
      ∃ x, modelPolynomialValue P (a s) x = 0 ∧ sixthPenalty x ≤ C0)
    (hlead : ∀ s ∈ Set.Icc (0 : ℝ) 1, MvPolynomial.eval (a s)
      (penaltyDetPolynomial P hP C0).leadingCoeff ≠ 0) :
    (∃ x, modelPolynomialValue P (a 0) x = 0) ↔ ∃ x, modelPolynomialValue P (a 1) x = 0 := by
  let J := Set.Icc (0 : ℝ) 1
  let D := a '' J
  have hj : (0 : ℝ) ∈ J := ⟨le_rfl,zero_le_one⟩
  let Γ := penaltyDetPolynomial P hP C0
  obtain ⟨B,hB⟩ := compact_symbolic_polynomial_eventually_nonzero D
    (isCompact_Icc.image ha) ⟨a 0,0,hj,rfl⟩ Γ (by
      rintro _ ⟨s,hs,rfl⟩
      exact hlead s hs)
  have hcont : Continuous (fun z : ℝ × (ι → ℝ) => modelPolynomialValue P (a z.1) z.2) :=
    (modelPolynomialValue_continuous P).comp ((ha.comp continuous_fst).prodMk continuous_snd)
  refine feasible_path_endpoints_iff (fun s => modelPolynomialValue P (a s)) hcont hn C0 hC hbounded B ?_
  intro t ht s hs x hmin he
  exact hB t ht (a s) ⟨s,hs,rfl⟩ (penaltyDetPolynomial_eval_zero P hP C0 t (a s) x hmin he)

end Vienna14
#print axioms Vienna14.penaltyDetPolynomial_path_invariant

