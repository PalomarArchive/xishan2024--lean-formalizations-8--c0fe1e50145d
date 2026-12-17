module
public import Vienna14.SymbolicCritical
public import Vienna14.UniformPolynomial
public import Mathlib.Algebra.Polynomial.Degree.Support

@[expose] public section
noncomputable section
namespace Vienna14
open scoped BigOperators

theorem polynomial_eval₂_coefficients {R : Type*} [CommRing R]
    (p : Polynomial R) (f : R →+* ℝ) (t : ℝ) :
    Polynomial.eval₂ f t p =
      ∑ i ∈ Finset.range (p.natDegree+1), f (p.coeff i) * t^i := by
  conv_lhs => rw [p.as_sum_range]
  change (Polynomial.eval₂RingHom f t) _ = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro i hi
  exact Polynomial.eval₂_monomial f t

theorem mvPolynomial_real_eval_continuous {κ : Type*} (p : MvPolynomial κ ℝ) :
    Continuous (fun a : κ → ℝ => MvPolynomial.eval a p) := by
  classical
  change Continuous (fun a : κ → ℝ => MvPolynomial.eval₂ (RingHom.id ℝ) a p)
  simp_rw [MvPolynomial.eval₂_eq]
  apply continuous_finsetSum
  intro u hu
  exact continuous_const.mul (continuous_finsetProd _ (fun i _ => (continuous_apply i).pow _))

/-- If the leading coefficient is nonzero along the compact model path, the fixed symbolic
polynomial is uniformly nonzero there for all sufficiently large penalty parameters. -/
theorem compact_symbolic_polynomial_eventually_nonzero {κ : Type*}
    (D : Set (κ → ℝ)) (hD : IsCompact D) (hn : D.Nonempty)
    (Γ : Polynomial (MvPolynomial κ ℝ))
    (hl : ∀ a ∈ D, MvPolynomial.eval a Γ.leadingCoeff ≠ 0) :
    ∃ B : ℝ, ∀ t ≥ B, ∀ a ∈ D,
      Polynomial.eval₂ (MvPolynomial.eval a) t Γ ≠ 0 := by
  obtain ⟨B,hB⟩ := compact_uniform_eventually_nonzero_polynomial D hD hn Γ.natDegree
    (fun a i => MvPolynomial.eval a (Γ.coeff i))
    (fun i => mvPolynomial_real_eval_continuous _) (by simpa only [Polynomial.coeff_natDegree] using hl)
  refine ⟨B, fun t ht a ha => ?_⟩
  rw [polynomial_eval₂_coefficients]
  exact hB t ht a ha

def modelPolynomialValue {κ ι : Type*}
    (P : MvPolynomial ι (MvPolynomial κ ℝ)) (a : κ → ℝ) (x : ι → ℝ) : ℝ :=
  MvPolynomial.eval₂ (MvPolynomial.eval a) x P

theorem modelPolynomialValue_continuous {κ ι : Type*}
    (P : MvPolynomial ι (MvPolynomial κ ℝ)) :
    Continuous (fun z : (κ → ℝ) × (ι → ℝ) => modelPolynomialValue P z.1 z.2) := by
  classical
  simp_rw [modelPolynomialValue,MvPolynomial.eval₂_eq]
  apply continuous_finsetSum
  intro u hu
  refine ((mvPolynomial_real_eval_continuous _).comp continuous_fst).mul ?_
  exact continuous_finsetProd _ (fun i _ =>
    ((continuous_apply i).comp continuous_snd).pow _)

theorem totalDegree_map_le_generic {ι R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (P : MvPolynomial ι R) : (MvPolynomial.map f P).totalDegree ≤ P.totalDegree :=
  by
    classical
    unfold MvPolynomial.totalDegree
    exact Finset.sup_mono (MvPolynomial.support_map_subset f P)

def penaltyDetPolynomial {κ ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : MvPolynomial ι (MvPolynomial κ ℝ)) (hP : P.totalDegree ≤ 4) (C0 : ℝ) :
    Polynomial (MvPolynomial κ ℝ) :=
  symbolicCriticalDet (MvPolynomial.map Polynomial.C P)
    ((totalDegree_map_le_generic Polynomial.C P).trans hP)
    Polynomial.X (Polynomial.C (MvPolynomial.C (-(1/6 : ℝ))) * Polynomial.X)
    (Polynomial.C (MvPolynomial.C C0))

theorem penaltyDetPolynomial_eval_at_zero {κ ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : MvPolynomial ι (MvPolynomial κ ℝ)) (hP : P.totalDegree ≤ 4)
    (C0 : ℝ) (a : κ → ℝ) :
    Polynomial.eval₂ (MvPolynomial.eval a) 0 (penaltyDetPolynomial P hP C0) =
      C0 ^ (5 ^ Fintype.card ι) := by
  change (Polynomial.eval₂RingHom (MvPolynomial.eval a) 0) _ = _
  unfold penaltyDetPolynomial
  rw [symbolicCriticalDet_eval_at_zero]
  all_goals simp [Polynomial.eval₂RingHom]

theorem penaltyDetPolynomial_ne_zero {κ ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : MvPolynomial ι (MvPolynomial κ ℝ)) (hP : P.totalDegree ≤ 4)
    (C0 : ℝ) (hC : C0 ≠ 0) : penaltyDetPolynomial P hP C0 ≠ 0 := by
  intro h
  apply pow_ne_zero (5 ^ Fintype.card ι) hC
  rw [← penaltyDetPolynomial_eval_at_zero P hP C0 (fun _ => 0),h,Polynomial.eval₂_zero]

theorem penaltyDetPolynomial_eval_zero {κ ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : MvPolynomial ι (MvPolynomial κ ℝ)) (hP : P.totalDegree ≤ 4) (C0 t : ℝ)
    (a : κ → ℝ) (x : ι → ℝ)
    (hm : ∀ y, penalizedObjective (modelPolynomialValue P a) t x ≤
      penalizedObjective (modelPolynomialValue P a) t y)
    (hC : penalizedObjective (modelPolynomialValue P a) t x = C0) :
    Polynomial.eval₂ (MvPolynomial.eval a) t (penaltyDetPolynomial P hP C0) = 0 := by
  change (Polynomial.eval₂RingHom (MvPolynomial.eval a) t) _ = _
  unfold penaltyDetPolynomial
  let f := Polynomial.eval₂RingHom (MvPolynomial.eval a) t
  change f (symbolicCriticalDet _ _ _ _ _) = _
  have he (z : ι → ℝ) :
      MvPolynomial.eval z (MvPolynomial.map f (MvPolynomial.map Polynomial.C P)) =
        modelPolynomialValue P a z := by
    rw [MvPolynomial.map_map,MvPolynomial.eval_map]
    congr
    ext a' <;> change (Polynomial.eval₂RingHom (MvPolynomial.eval a) t) (Polynomial.C _) = _ <;>
      simp [Polynomial.eval₂RingHom]
  apply symbolicCriticalDet_eval_eq_zero _ _ _ _ _ f ?_ x ?_ ?_
  · simp [f,Polynomial.eval₂RingHom]
    ring
  · simpa only [he,show f Polynomial.X = t by simp [f,Polynomial.eval₂RingHom]] using hm
  · simpa only [he,show f Polynomial.X = t by simp [f,Polynomial.eval₂RingHom],
      show f (Polynomial.C (MvPolynomial.C C0)) = C0 by simp [f,Polynomial.eval₂RingHom]] using hC

end Vienna14
#print axioms Vienna14.compact_symbolic_polynomial_eventually_nonzero
#print axioms Vienna14.penaltyDetPolynomial_ne_zero
#print axioms Vienna14.penaltyDetPolynomial_eval_zero

