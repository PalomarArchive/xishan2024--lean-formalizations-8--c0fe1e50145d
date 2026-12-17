module
public import Vienna14.CriticalDet
@[expose] public section
noncomputable section
namespace Vienna14
open MvPolynomial
open scoped BigOperators
/-- Power-minus-linear perturbation used to move a maximum into the
interior of every positive component. -/
def outerPerturbation {κ : Type*} [Fintype κ] (d : ℕ) : MvPolynomial κ ℝ :=
  ∑ i, ((X i)^d - C (d : ℝ) * X i)

def outerObjective {κ : Type*} [Fintype κ] (H : MvPolynomial κ ℝ) (d : ℕ) (U : ℝ) :
    MvPolynomial κ ℝ := H - C U⁻¹ * outerPerturbation d

theorem eval_outerObjective {κ : Type*} [Fintype κ] (H : MvPolynomial κ ℝ)
    (d : ℕ) (U : ℝ) (a : κ → ℝ) :
    eval a (outerObjective H d U) =
      eval a H - eval a (outerPerturbation d) / U := by
  simp [outerObjective, div_eq_mul_inv, mul_comm]

theorem localMax_partial_zero {κ : Type*} [DecidableEq κ]
    (P : MvPolynomial κ ℝ) (a : κ → ℝ) (ha : IsLocalMax (fun x => eval x P) a)
    (i : κ) : eval a (pderiv i P) = 0 := by
  have hupdate : Continuous (Function.update a i : ℝ → (κ → ℝ)) := by
    apply continuous_pi
    intro j
    by_cases hj : j = i
    · subst j
      simp only [Function.update_self]
      exact continuous_id
    · simpa only [Function.update_of_ne hj] using (continuous_const : Continuous (fun _ : ℝ => a j))
  have hloc : IsLocalMax (fun s : ℝ => eval (Function.update a i s) P) (a i) := by
    have ht := (hupdate.continuousAt (x := a i)).tendsto
    rw [Function.update_eq_self] at ht
    have hh := ht.eventually ha
    change ∀ᶠ s in nhds (a i), eval (Function.update a i s) P ≤ eval (Function.update a i (a i)) P
    simpa only [Function.update_eq_self] using hh
  exact hloc.hasDerivAt_eq_zero (polynomial_hasDerivAt_coordinate P a i)

/-- Every interior maximizing point satisfies the exact outer pure-power
relations, with q=d−1 and no relaxation of the model. -/
theorem outer_max_critical {κ : Type*} [Fintype κ] [DecidableEq κ]
    (H : MvPolynomial κ ℝ) (d : ℕ) (hd : 0 < d) (U : ℝ) (hU : U ≠ 0)
    (a : κ → ℝ) (hm : IsLocalMax (fun x => eval x (outerObjective H d U)) a)
    (i : κ) : a i^(d-1) = 1 + (U/(d:ℝ)) * eval a (pderiv i H) := by
  have he := localMax_partial_zero (outerObjective H d U) a hm i
  simp only [outerObjective, outerPerturbation, map_sub,pderiv_C_mul,
    map_mul,eval_C,map_sum,pderiv_pow] at he
  have hsum : (∑ j : κ, (eval a ((d : ℕ) : MvPolynomial κ ℝ) *
      eval a (X j ^ (d-1)) * eval a (pderiv i (X j)) -
      (d : ℝ) * eval a (pderiv i (X j)))) = (d:ℝ) * a i^(d-1) - (d:ℝ) := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [pderiv_X_of_ne hj]
    · simp
  rw [hsum] at he
  have hd' : (d : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd)
  field_simp [hd',hU] at he ⊢
  linarith

end Vienna14
#print axioms Vienna14.outer_max_critical
