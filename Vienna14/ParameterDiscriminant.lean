module
public import Vienna14.SylvesterCertificate
public import Vienna14.ReductionDegree
@[expose] public section
noncomputable section
namespace Vienna14
open scoped BigOperators Matrix
def parameterDiscriminant (P : Polynomial (Polynomial ℝ)) : Polynomial ℝ :=
  (sylvesterMatrix P.natDegree (P.natDegree-1) P P.derivative).det

theorem parameterDiscriminant_eval (P : Polynomial (Polynomial ℝ)) (hm : P.Monic) (u : ℝ) :
    (parameterDiscriminant P).eval u =
      (sylvesterMatrix (P.map (Polynomial.evalRingHom u)).natDegree
        (P.map (Polynomial.evalRingHom u)).derivative.natDegree
        (P.map (Polynomial.evalRingHom u)) (P.map (Polynomial.evalRingHom u)).derivative).det := by
  change (Polynomial.evalRingHom u) (parameterDiscriminant P) = _
  rw [parameterDiscriminant,RingHom.map_det]
  change ((sylvesterMatrix _ _ P P.derivative).map (Polynomial.evalRingHom u)).det = _
  rw [sylvesterMatrix_map,Polynomial.natDegree_derivative,hm.natDegree_map,Polynomial.derivative_map]

theorem parameterDiscriminant_ne_zero (P : Polynomial (Polynomial ℝ)) (hm : P.Monic)
    (h0 : (P.map (Polynomial.evalRingHom 0)).Separable) :
    parameterDiscriminant P ≠ 0 := by
  have he := parameterDiscriminant_eval P hm 0
  have hP := sylvesterMatrix_det_ne_zero_of_coprime (P.map (Polynomial.evalRingHom 0))
    (P.map (Polynomial.evalRingHom 0)).derivative (hm.map _).ne_zero h0
  intro hz
  rw [hz,Polynomial.eval_zero] at he
  exact hP he.symm

theorem separable_of_nonzero_parameterDiscriminant (P : Polynomial (Polynomial ℝ)) (hm : P.Monic)
    (hp : 0 < P.natDegree) (u : ℝ) (hu : (parameterDiscriminant P).eval u ≠ 0) :
    (P.map (Polynomial.evalRingHom u)).Separable := by
  let p := P.map (Polynomial.evalRingHom u)
  have hpm : p.Monic := hm.map _
  have hpd : 0 < p.natDegree := by rw [hm.natDegree_map]; exact hp
  by_contra! hns
  let f := p.map (algebraMap ℝ ℂ)
  have hnf : ¬f.Separable := fun h => hns ((Polynomial.separable_map _).mp h)
  rw [Polynomial.Separable, ← gcd_isUnit_iff, Polynomial.isUnit_iff_degree_eq_zero] at hnf
  let g := gcd f f.derivative
  obtain ⟨x,hx⟩ := Polynomial.Splits.exists_eval_eq_zero (IsAlgClosed.splits g) hnf
  have hxf : f.eval x = 0 := by
    obtain ⟨r,hr⟩ := gcd_dvd_left f f.derivative
    rw [hr,Polynomial.eval_mul,show (gcd f f.derivative).eval x = 0 from hx,zero_mul]
  have hxg : f.derivative.eval x = 0 := by
    obtain ⟨r,hr⟩ := gcd_dvd_right f f.derivative
    rw [hr,Polynomial.eval_mul,show (gcd f f.derivative).eval x = 0 from hx,zero_mul]
  have hpx : Polynomial.aeval x p = 0 := by
    simpa [f,Polynomial.aeval_def,Polynomial.eval_map] using hxf
  have hqx : Polynomial.aeval x p.derivative = 0 := by
    rw [show f.derivative = p.derivative.map (algebraMap ℝ ℂ) by rw [Polynomial.derivative_map]] at hxg
    simpa [Polynomial.aeval_def,Polynomial.eval_map] using hxg
  apply hu
  rw [parameterDiscriminant_eval P hm]
  change (sylvesterMatrix p.natDegree p.derivative.natDegree p p.derivative).det = 0
  exact sylvesterMatrix_det_zero_of_common_root p.natDegree p.derivative.natDegree (by omega) p p.derivative le_rfl le_rfl x hpx hqx

/-- A nonzero parameter polynomial forbids at most its degree many integers:
one of B,B+1,…,B+degree is available. -/
theorem nonzero_polynomial_find_integer (p : Polynomial ℝ) (hp : p ≠ 0) (B : ℕ) :
    ∃ j : Fin (p.natDegree+1), p.eval ((B+j.val : ℕ):ℝ) ≠ 0 := by
  by_contra! h
  apply hp
  apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero p
    (f := fun j : Fin (p.natDegree+1) => ((B+j.val : ℕ):ℝ)) _ h (by simp)
  intro i j he
  apply Fin.ext
  change ((B+i.val : ℕ):ℝ) = ((B+j.val : ℕ):ℝ) at he
  exact Nat.add_left_cancel (by exact_mod_cast he : B+i.val = B+j.val)

theorem parameterDiscriminant_natDegree_le (P : Polynomial (Polynomial ℝ)) (E : ℕ)
    (hE : ∀ j, (P.coeff j).natDegree ≤ E) :
    (parameterDiscriminant P).natDegree ≤ (P.natDegree-1+P.natDegree)*E := by
  unfold parameterDiscriminant
  apply (determinant_natDegree_le _ E ?_).trans
  · simp
  · intro i j
    have hder (n : ℕ) : (P.derivative.coeff n).natDegree ≤ E := by
      rw [Polynomial.coeff_derivative]
      have he : ((n:Polynomial ℝ)+1).natDegree = 0 := by
        simpa only [Nat.cast_succ] using (Polynomial.natDegree_natCast (R := ℝ) (n+1))
      exact Polynomial.natDegree_mul_le.trans (by rw [he,add_zero]; exact hE _)
    cases i with
    | inl i =>
        simp only [sylvesterMatrix,sylvesterRow,Sum.elim_inl,Polynomial.coeff_X_pow_mul']
        split
        · apply hE
        · simp
    | inr i =>
        simp only [sylvesterMatrix,sylvesterRow,Sum.elim_inr,Polynomial.coeff_X_pow_mul']
        split
        · apply hder
        · simp

theorem exists_separable_parameter_in_window
    (P : Polynomial (Polynomial ℝ)) (hm : P.Monic) (hp : 0 < P.natDegree)
    (h0 : (P.map (Polynomial.evalRingHom 0)).Separable) (B : ℕ) :
    ∃ u : ℕ, B ≤ u ∧ u ≤ B+(parameterDiscriminant P).natDegree ∧
      (P.map (Polynomial.evalRingHom (u:ℝ))).Separable := by
  obtain ⟨j,hj⟩ := nonzero_polynomial_find_integer (parameterDiscriminant P)
    (parameterDiscriminant_ne_zero P hm h0) B
  exact ⟨B+j.val, by omega, by omega,separable_of_nonzero_parameterDiscriminant P hm hp _ hj⟩

end Vienna14
#print axioms Vienna14.separable_of_nonzero_parameterDiscriminant
#print axioms Vienna14.exists_separable_parameter_in_window

