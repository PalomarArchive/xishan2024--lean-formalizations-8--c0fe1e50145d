module
public import Vienna35.ReplicaOrbits
public import Vienna35.HaarSitewise

@[expose] public section
namespace Vienna35
noncomputable section
open scoped BigOperators Classical

attribute [local instance] replicaAction

variable {X : Type*} [Fintype X]

theorem trace_replicaProjector_fin [LinearOrder X] (n : ℕ) :
    (replicaProjector (X := X) (I := Fin n)).trace =
      (((Fintype.card X + n - 1).choose n : ℕ) : ℂ) := by
  letI : DecidableEq X := Classical.decEq X
  let O := Quotient (MulAction.orbitRel (Equiv.Perm (Fin n)) (Fin n → X))
  letI : Fintype O := Fintype.ofEquiv (Sym X n) replicaOrbitEquivSym.symm
  have hb := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group
    (Equiv.Perm (Fin n)) (Fin n → X)
  have hc : Fintype.card O = (Fintype.card X + n - 1).choose n :=
    (Fintype.card_congr replicaOrbitEquivSym).trans (Sym.card_sym_eq_choose n)
  have hf (p : Equiv.Perm (Fin n)) :
      (∑ x : Fin n → X, (if x = x ∘ p then 1 else 0 : ℂ)) =
        (Fintype.card (MulAction.fixedBy (Fin n → X) p) : ℂ) := by
    have hh (x : Fin n → X) : x = x ∘ p ↔ p • x = x := by
      constructor
      · intro h
        funext i
        change x (p⁻¹ i) = x i
        simpa [Function.comp_def] using congrFun h (p⁻¹ i)
      · intro h
        funext i
        have he := congrFun h (p i)
        change x (p⁻¹ (p i)) = x (p i) at he
        simpa [Function.comp_def] using he
    simp_rw [if_congr (hh _) rfl rfl]
    norm_cast
    simp only [Finset.sum_boole]
    change (Finset.univ.filter (fun x : Fin n → X => p • x = x)).card =
      Fintype.card {x : Fin n → X // p • x = x}
    exact (Fintype.card_subtype (fun x : Fin n → X => p • x = x)).symm
  simp only [Matrix.trace, Matrix.diag, replicaProjector]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hsum :
      (∑ p : Equiv.Perm (Fin n), ∑ x : Fin n → X, (if x = x ∘ p then 1 else 0 : ℂ)) =
      ∑ p : Equiv.Perm (Fin n), (Fintype.card (MulAction.fixedBy (Fin n → X) p) : ℂ) :=
    Finset.sum_congr rfl (fun p _ => hf p)
  rw [← Nat.cast_sum, hb, Nat.cast_mul] at hsum
  change _ * (∑ p : Equiv.Perm (Fin n), ∑ x : Fin n → X, (if x = x ∘ p then 1 else 0 : ℂ)) = _
  rw [hsum, ← mul_assoc]
  have hnz : (Fintype.card (Equiv.Perm (Fin n)) : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [mul_comm ((Fintype.card (Equiv.Perm (Fin n)) : ℂ)⁻¹) (Fintype.card O : ℂ),
    mul_assoc, inv_mul_cancel₀ hnz, mul_one]
  exact congrArg (fun k : ℕ => (k : ℂ)) hc

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem replicaProjector_reindex (e : Fin (Fintype.card I) ≃ I) :
    (replicaProjector (X := X) (I := Fin (Fintype.card I))).submatrix
      (fun x : I → X => x ∘ e) (fun x : I → X => x ∘ e) =
    replicaProjector (X := X) (I := I) := by
  ext x y
  simp only [Matrix.submatrix_apply, replicaProjector, Fintype.card_perm, Fintype.card_fin]
  congr 1
  let f : Equiv.Perm (Fin (Fintype.card I)) ≃ Equiv.Perm I := e.permCongr
  calc
    _ = ∑ p : Equiv.Perm (Fin (Fintype.card I)), (if y = x ∘ (f p) then 1 else 0 : ℂ) := by
      apply Finset.sum_congr rfl
      intro p _
      have h : y ∘ e = (x ∘ e) ∘ p ↔ y = x ∘ (f p) := by
        constructor
        · intro h
          funext i
          have hh := congrFun h (e.symm i)
          simpa [f, Function.comp_def, Equiv.permCongr_apply] using hh
        · intro h
          funext i
          have hh := congrFun h (e i)
          simpa [f, Function.comp_def, Equiv.permCongr_apply] using hh
      rw [if_congr h rfl rfl]
    _ = _ := Equiv.sum_comp f (fun p => if y = x ∘ p then (1 : ℂ) else 0)

theorem trace_replicaProjector_choose [LinearOrder X] :
    (replicaProjector (X := X) (I := I)).trace =
      (((Fintype.card X + Fintype.card I - 1).choose (Fintype.card I) : ℕ) : ℂ) := by
  let e := (Fintype.equivFin I).symm
  let g : (I → X) ≃ (Fin (Fintype.card I) → X) := Equiv.arrowCongr e.symm (Equiv.refl X)
  rw [← replicaProjector_reindex e]
  change (∑ x, replicaProjector (g x) (g x)) = _
  calc
    _ = (replicaProjector (X := X) (I := Fin (Fintype.card I))).trace :=
      Equiv.sum_comp g (fun x => replicaProjector x x)
    _ = _ := trace_replicaProjector_fin _

/-- Exact denominator and normalization in the manuscript's sitewise Haar formula. -/
theorem haarMoment_eq_binomial_sitewise {S A : Type*} [Fintype S] [Fintype A]
    (v₀ : UnitVectors (S → A)) (hD : 0 < Fintype.card (S → A)) :
    haarMoment (X := S → A) (I := I) =
      (((Fintype.card (S → A) + Fintype.card I - 1).choose (Fintype.card (S → A) - 1)
        : ℕ) : ℂ)⁻¹ •
        (symmetricMatrix : Matrix (S → I → A) (S → I → A) ℂ).submatrix
          (replicaCoordinates (I := I) (S := S) (A := A))
          (replicaCoordinates (I := I) (S := S) (A := A)) := by
  let e := Fintype.equivFin (S → A)
  letI : LinearOrder (S → A) := LinearOrder.lift' e e.injective
  rw [haarMoment_eq_normalized_sitewise v₀, ← trace_replicaProjector_eq_sitewise,
    trace_replicaProjector_choose]
  push_cast
  congr 3
  exact Nat.choose_symm_of_eq_add (by omega)

#print axioms Vienna35.haarMoment_eq_binomial_sitewise
#print axioms Vienna35.trace_replicaProjector_choose
end
end Vienna35
