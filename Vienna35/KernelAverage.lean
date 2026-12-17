module
public import Vienna35.KernelFiber

@[expose] public section
namespace Vienna35
noncomputable section
open scoped BigOperators Classical

variable {A B F : Type*} [Fintype A] [Fintype B] [Fintype F] [Field F]

def rowwiseOrthogonalEquiv (x : A → F) :
    {M : B → A → F // ∀ b, rowDot x (M b) = 0} ≃
      (B → {u : A → F // rowDot x u = 0}) where
  toFun M b := ⟨M.1 b,M.2 b⟩
  invFun M := ⟨fun b => (M b).1,fun b => (M b).2⟩
  left_inv _ := rfl
  right_inv M := by funext b; rfl

theorem card_kernelMatrices_nonzero (x : A → F) (hx : x ≠ 0) :
    Fintype.card {M : B → A → F // ∀ b, rowDot x (M b) = 0} =
      (Fintype.card F ^ (Fintype.card A - 1)) ^ Fintype.card B := by
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  rw [Fintype.card_congr (rowwiseOrthogonalEquiv x)]
  simp [card_kernelRow x i hi]

theorem card_kernelMatrices_zero :
    Fintype.card {M : B → A → F // ∀ b, rowDot (0 : A → F) (M b) = 0} =
      Fintype.card (B → A → F) := by
  apply Fintype.card_congr (Equiv.subtypeUnivEquiv _)
  intro M b
  simp [rowDot]

def kernelIncidenceEquiv :
    (Σ M : B → A → F, {x : A → F // ∀ b, rowDot x (M b) = 0}) ≃
    (Σ x : A → F, {M : B → A → F // ∀ b, rowDot x (M b) = 0}) where
  toFun e := ⟨e.2.1,⟨e.1,e.2.2⟩⟩
  invFun e := ⟨e.2.1,⟨e.1,e.2.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Exact integer numerator of the Haar-free average kernel size of a
uniformly sampled rectangular cross matrix. -/
theorem sum_card_matrixKernels :
    (∑ M : B → A → F, Fintype.card {x : A → F // ∀ b, rowDot x (M b) = 0}) =
      Fintype.card (B → A → F) +
      (Fintype.card (A → F)-1) *
        ((Fintype.card F ^ (Fintype.card A - 1)) ^ Fintype.card B) := by
  have h := Fintype.card_congr (kernelIncidenceEquiv (A := A) (B := B) (F := F))
  simp only [Fintype.card_sigma] at h
  rw [h, ← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : A → F)),
    card_kernelMatrices_zero]
  rw [add_comm]
  congr 1
  rw [Finset.sum_congr rfl (fun x hx => card_kernelMatrices_nonzero x (Finset.mem_erase.mp hx).1)]
  simp

theorem average_card_matrixKernels {k : ℕ} (hk : 0 < k)
    (ha : Fintype.card A = k) (hb : Fintype.card B = k+1) :
    ((∑ M : B → A → F, Fintype.card {x : A → F // ∀ b, rowDot x (M b) = 0}) : ℝ) /
      Fintype.card (B → A → F) =
      1 + ((Fintype.card F : ℝ)^k - 1) / ((Fintype.card F : ℝ)^(k+1)) := by
  rw [← Nat.cast_sum, sum_card_matrixKernels]
  simp only [Fintype.card_fun, ha, hb]
  have hq : 0 < Fintype.card F := Fintype.card_pos
  have hq' : 0 < (Fintype.card F : ℝ) := by exact_mod_cast hq
  have hqk : 1 ≤ Fintype.card F ^ k := pow_pos hq _
  push_cast [Nat.cast_sub hqk]
  have hp : (Fintype.card F : ℝ)^k =
      (Fintype.card F : ℝ)^(k-1) * (Fintype.card F : ℝ) := by
    nth_rw 1 [← Nat.sub_add_cancel (by omega : 1 ≤ k)]
    rw [pow_succ]
  have hu : ((Fintype.card F : ℝ)^k)^(k+1) =
      ((Fintype.card F : ℝ)^(k-1))^(k+1) * (Fintype.card F : ℝ)^(k+1) := by
    rw [← mul_pow, ← hp]
  rw [hu]
  field_simp

#print axioms Vienna35.sum_card_matrixKernels
#print axioms Vienna35.average_card_matrixKernels
end
end Vienna35
