module
public import Vienna35.QuarticHeight

@[expose] public section
namespace Vienna35
noncomputable section
open MvPolynomial
open scoped BigOperators

/-- Matricization on a fixed ordered product of the two cut dimensions. -/
def cutTraceTerm {N D A B : ℕ} (e : Fin A × Fin B ≃ Fin D)
    (r i : Fin D → Fin N) (j k : Fin D) : PairPoly N :=
  let j' := e.symm j
  let k' := e.symm k
  let a := e (k'.1, j'.2)
  let b := e (j'.1, k'.2)
  pairMul (pairMul (coordPair (r j) (i j) false) (coordPair (r a) (i a) true))
    (pairMul (coordPair (r k) (i k) false) (coordPair (r b) (i b) true))

theorem cutTraceTerm_homogeneous {N D A B : ℕ} (e : Fin A × Fin B ≃ Fin D)
    (r i : Fin D → Fin N) (j k : Fin D) :
    (cutTraceTerm e r i j k).1.IsHomogeneous 4 := by
  unfold cutTraceTerm
  exact (pairMul_homogeneous _ _
    (pairMul_homogeneous _ _ (coordPair_homogeneous ..) (coordPair_homogeneous ..))
    (pairMul_homogeneous _ _ (coordPair_homogeneous ..) (coordPair_homogeneous ..))).1

theorem cutTraceTerm_height {N D A B : ℕ} (e : Fin A × Fin B ≃ Fin D)
    (r i : Fin D → Fin N) (j k : Fin D) :
    mvL1 integerAbsSeminorm (cutTraceTerm e r i j k).1 ≤ 16 := by
  have h₂ : ∀ (a b : Fin N) s (c d : Fin N) t,
      pairHeight (pairMul (coordPair a b s) (coordPair c d t)) ≤ 4 := by
    intros
    refine (pairHeight_mul _ _).trans ?_
    rw [coordPair_height, coordPair_height]
    norm_num
  have hn (p : PairPoly N) : 0 ≤ pairHeight p := by
    unfold pairHeight mvL1
    exact add_nonneg (Finset.sum_nonneg fun _ _ => apply_nonneg ..)
      (Finset.sum_nonneg fun _ _ => apply_nonneg ..)
  refine (le_add_of_nonneg_right (show 0 ≤ mvL1 integerAbsSeminorm
    (cutTraceTerm e r i j k).2 from Finset.sum_nonneg fun _ _ => apply_nonneg ..)).trans ?_
  change pairHeight (cutTraceTerm e r i j k) ≤ 16
  unfold cutTraceTerm
  refine (pairHeight_mul _ _).trans ?_
  exact (mul_le_mul (h₂ ..) (h₂ ..) (hn _) (by norm_num)).trans (by norm_num)

/-- Sum of real parts of the four-entry trace monomials over every cut. -/
def cutPurityQuartic {S : Type*} [Fintype S] {N D A B : ℕ}
    (e : S → Fin A × Fin B ≃ Fin D) (r i : Fin D → Fin N) : QuarticData N :=
  ∑ s, ∑ jk : Fin D × Fin D, (cutTraceTerm (e s) r i jk.1 jk.2).1

theorem cutPurityQuartic_homogeneous {S : Type*} [Fintype S] {N D A B : ℕ}
    (e : S → Fin A × Fin B ≃ Fin D) (r i : Fin D → Fin N) :
    (cutPurityQuartic e r i).IsHomogeneous 4 :=
  IsHomogeneous.sum _ _ _ (fun s _ =>
    IsHomogeneous.sum _ _ _ (fun jk _ => cutTraceTerm_homogeneous (e s) r i jk.1 jk.2))

theorem cutPurityQuartic_height {S : Type*} [Fintype S] {N D A B : ℕ}
    (e : S → Fin A × Fin B ≃ Fin D) (r i : Fin D → Fin N) :
    mvL1 integerAbsSeminorm (cutPurityQuartic e r i) ≤ 16 * Fintype.card S * (D : ℝ)^2 := by
  unfold cutPurityQuartic
  refine (mvL1_sum_le _ _ _).trans ?_
  calc
    _ ≤ ∑ _ : S, ∑ _ : Fin D × Fin D, (16 : ℝ) := by
      apply Finset.sum_le_sum
      intro s _
      exact (mvL1_sum_le _ _ _).trans (Finset.sum_le_sum fun jk _ =>
        cutTraceTerm_height (e s) r i jk.1 jk.2)
    _ = _ := by simp [Fintype.card_prod]; push_cast; ring

#print axioms Vienna35.cutPurityQuartic_height
end
end Vienna35
