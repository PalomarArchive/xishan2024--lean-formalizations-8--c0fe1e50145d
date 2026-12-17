module
public import Vienna35.MomentTrace

@[expose] public section
namespace Vienna35
open scoped BigOperators Classical
variable {ι S A U : Type*} [Fintype S] [Fintype ι] [Fintype A] [Fintype U]

noncomputable def orderedProduct {M : Type*} [Monoid M] :
    (n : ℕ) → (Fin n → M) → M
  | 0, _ => 1
  | n+1, F => F 0 * orderedProduct n (fun i => F i.succ)

theorem complexSitePerm_one :
    complexSitePerm (A := A) (fun _ : S => (1 : Equiv.Perm ι)) = 1 := by
  ext w v
  simp [complexSitePerm_apply, Matrix.one_apply, eq_comm]

/-- Expand the ordered replica-block product: no commutation required. -/
theorem orderedProduct_weighted :
    ∀ (n : ℕ) (σ : Fin n → U → S → Equiv.Perm ι) (weight : U → ℂ),
    orderedProduct n (fun j => ∑ u, weight u • complexSitePerm (A := A) (σ j u)) =
      ∑ x : Fin n → U,
        (∏ j, weight (x j)) • complexSitePerm
          (fun s => orderedProduct n (fun j => σ j (x j) s)) := by
  intro n
  induction n with
  | zero =>
    intro σ weight
    simp [orderedProduct, complexSitePerm_one]
  | succ n ih =>
    intro σ weight
    rw [orderedProduct, ih]
    simp only [Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
      Finset.smul_sum, smul_smul, complexSitePerm_mul]
    rw [Finset.sum_comm]
    let f (z : U × (Fin n → U)) : Matrix (S → ι → A) (S → ι → A) ℂ :=
      ((∏ j, weight (z.2 j)) * weight z.1) •
        complexSitePerm (fun s => σ 0 z.1 s * orderedProduct n (fun j => σ j.succ (z.2 j) s))
    change (∑ y, ∑ x, f (y,x)) = _
    rw [← Fintype.sum_prod_type f]
    let e : U × (Fin n → U) ≃ (Fin (n+1) → U) := Fin.consEquiv (fun _ : Fin (n+1) => U)
    apply Fintype.sum_equiv e
    intro x
    rcases x with ⟨u, xs⟩
    simp [f, e, Fin.prod_univ_succ, orderedProduct, mul_comm]

theorem trace_symmetric_ordered_factorial (n : ℕ)
    (σ : Fin n → U → S → Equiv.Perm ι) (weight : U → ℂ) :
    ((symmetricMatrix : Matrix (S → ι → A) (S → ι → A) ℂ) *
      orderedProduct n (fun j => ∑ u, weight u • complexSitePerm (σ j u))).trace =
    ((Fintype.card ι).factorial : ℂ)⁻¹ *
      ∑ p : Equiv.Perm ι, ∑ x : Fin n → U, (∏ j, weight (x j)) *
        (Fintype.card A : ℂ) ^ (∑ s, cycleCount
          (p * orderedProduct n (fun j => σ j (x j) s))) := by
  rw [orderedProduct_weighted]
  exact trace_symmetric_weighted_factorial _ _

section SwapTerms

variable {Cut : Type*} [Fintype Cut]

/-- A choice of a cut applies the replica swap on that cut; the empty
choice leaves every site unchanged. -/
noncomputable def blockPerm (left right : ι) (inCut : Cut → S → Prop) :
    Option Cut → S → Equiv.Perm ι
  | none, _ => 1
  | some cut, site => if inCut cut site then Equiv.swap left right else 1

/-- The identity term has weight C; each cut term has weight minus one. -/
def blockWeight (C : ℂ) : Option Cut → ℂ
  | none => C
  | some _ => -1

noncomputable def blockMatrix (C : ℂ) (left right : ι) (inCut : Cut → S → Prop) :
    Matrix (S → ι → A) (S → ι → A) ℂ :=
  C • 1 - ∑ cut, complexSitePerm (blockPerm left right inCut (some cut))

theorem blockMatrix_expand (C : ℂ) (left right : ι) (inCut : Cut → S → Prop) :
    blockMatrix (A := A) C left right inCut =
      ∑ u : Option Cut, blockWeight C u • complexSitePerm (blockPerm left right inCut u) := by
  rw [Fintype.sum_option]
  simp only [blockMatrix, blockWeight, sub_eq_add_neg, Finset.sum_neg_distrib, neg_one_smul]
  change C • (1 : Matrix (S → ι → A) (S → ι → A) ℂ) + _ =
    C • complexSitePerm (fun _ : S => (1 : Equiv.Perm ι)) + _
  rw [complexSitePerm_one]

/-- The ordered block-swap operator has the prescribed finite cycle sum.
When the left/right labels are disjoint pairs this is the moment
operator expansion in the manuscript. -/
theorem trace_symmetric_blocks (n : ℕ) (C : ℂ) (left right : Fin n → ι)
    (inCut : Cut → S → Prop) :
    ((symmetricMatrix : Matrix (S → ι → A) (S → ι → A) ℂ) *
      orderedProduct n (fun j => blockMatrix C (left j) (right j) inCut)).trace =
    ((Fintype.card ι).factorial : ℂ)⁻¹ *
      ∑ p : Equiv.Perm ι, ∑ x : Fin n → Option Cut, (∏ j, blockWeight C (x j)) *
        (Fintype.card A : ℂ) ^ (∑ s, cycleCount
          (p * orderedProduct n (fun j => blockPerm (left j) (right j) inCut (x j) s))) := by
  simp_rw [blockMatrix_expand]
  exact trace_symmetric_ordered_factorial n _ _

end SwapTerms

#print axioms Vienna35.trace_symmetric_blocks
#print axioms Vienna35.trace_symmetric_ordered_factorial
end Vienna35
