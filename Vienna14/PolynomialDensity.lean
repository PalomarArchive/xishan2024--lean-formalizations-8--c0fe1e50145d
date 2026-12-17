module
public import Vienna14.PenaltyDetPolynomial
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Order.Interval.Set.Infinite

@[expose] public section
noncomputable section
namespace Vienna14
open MvPolynomial

theorem polynomial_vanish_on_box_fin (n : ℕ)
    (p : MvPolynomial (Fin n) ℝ) (B : Fin n → Set ℝ) (hB : ∀ i, (B i).Infinite)
    (h : ∀ x ∈ Set.pi Set.univ B, eval x p = 0) : p = 0 := by
  induction n with
  | zero =>
      let r := MvPolynomial.isEmptyRingEquiv ℝ (Fin 0) p
      have hp : p = C r := by
        rw [← isEmptyRingEquiv_symm_apply]
        exact ((MvPolynomial.isEmptyRingEquiv ℝ (Fin 0)).symm_apply_apply p).symm
      have he := h 0 finZeroElim
      rw [hp,eval_C] at he
      simp [hp,he]
  | succ n ih =>
      let q := finSuccEquiv ℝ n p
      have hq : q = 0 := by
        apply Polynomial.ext
        intro j
        rw [Polynomial.coeff_zero]
        apply ih (q.coeff j) (fun i => B i.succ) (fun i => hB i.succ)
        intro x hx
        have hz : Polynomial.map (eval x) q = 0 := by
          apply Polynomial.eq_zero_of_infinite_isRoot
          apply (hB 0).mono
          intro a ha
          change Polynomial.eval a (Polynomial.map (eval x) q) = 0
          rw [← eval_eq_eval_mv_eval']
          apply h
          intro i hi
          exact i.cases ha (fun i => hx i (Set.mem_univ _))
        rw [← Polynomial.coeff_map, hz, Polynomial.coeff_zero]
      exact (finSuccEquiv ℝ n).injective (by simpa [q] using hq)

theorem nonzero_polynomial_hits_open {κ : Type*} [Fintype κ]
    (p : MvPolynomial κ ℝ) (hp : p ≠ 0)
    (D : Set (κ → ℝ)) (hD : IsOpen D) (hDn : D.Nonempty) :
    ∃ a ∈ D, eval a p ≠ 0 := by
  classical
  by_contra! h
  obtain ⟨a,ha⟩ := hDn
  obtain ⟨I,u,hu,hsub⟩ := isOpen_pi_iff.mp hD a ha
  let B : κ → Set ℝ := fun i => if i ∈ I then u i else Set.univ
  have hBi (i : κ) : (B i).Infinite := by
    by_cases hi : i ∈ I
    · rw [show B i = u i by simp [B,hi]]
      obtain ⟨l,r,hlr,hsub⟩ := (hu i hi).1.exists_Ioo_subset ⟨a i,(hu i hi).2⟩
      exact (Set.Ioo_infinite hlr).mono hsub
    · simpa only [B,ite_eq_right hi] using (Set.infinite_univ : (Set.univ : Set ℝ).Infinite)
  let e := Fintype.equivFin κ
  let q := rename e p
  have hq : q = 0 := by
    apply polynomial_vanish_on_box_fin _ q (fun i => B (e.symm i)) (fun i => hBi _)
    intro x hx
    change eval x (rename e p) = 0
    rw [eval_rename]
    apply h
    apply hsub
    intro i hi
    have hx' := hx (e i) (Set.mem_univ _)
    have hi' : i ∈ I := hi
    simpa [B,hi',Function.comp_def] using hx'
  exact hp ((rename_injective e e.injective) (by simpa [q] using hq))

end Vienna14
#print axioms Vienna14.nonzero_polynomial_hits_open

