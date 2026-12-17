module
public import Vienna35.BlockTensor

@[expose] public section
namespace Vienna35
open scoped BigOperators Classical
noncomputable local instance (priority := 10000) instLocalPairReindexReplica {s : ℕ} : DecidableEq (Fin s × Bool) := Classical.decEq _

variable {S A Cut : Type*} [Fintype S] [Fintype A]

/-- Regroup replica coordinates into their physical two-copy blocks. -/
def pairCoordinates (n : ℕ) :
    (S → Replica n → A) ≃ (Fin n → S → Bool → A) where
  toFun w j s b := w s (j,b)
  invFun w s x := w x.1 s x.2
  left_inv w := by funext s x; cases x; rfl
  right_inv _ := rfl

/-- Swap the two coordinates of a block precisely when its cut includes the site. -/
theorem blockPerm_pair_action (n : ℕ) (j k : Fin n)
    (inCut : Cut → S → Prop) (u : Option Cut) (s : S) (b : Bool) :
    blockPerm (j,false) (j,true) inCut u s (k,b) =
      (k, if j = k then blockPerm false true inCut u s b else b) := by
  cases u with
  | none => simp [blockPerm]
  | some cut =>
    by_cases hs : inCut cut s
    · by_cases hk : j = k
      · subst k
        cases b <;> simp [blockPerm, hs]
      · have hf : (k,b) ≠ (j,false) := fun h => hk (congrArg Prod.fst h).symm
        have ht : (k,b) ≠ (j,true) := fun h => hk (congrArg Prod.fst h).symm
        simp [blockPerm, hs, hk, Equiv.swap_apply_def, hf, ht]
    · simp [blockPerm, hs]

theorem submatrix_blockPerm (n : ℕ) (j : Fin n) (inCut : Cut → S → Prop)
    (u : Option Cut) :
    (complexSitePerm (A := A) (blockPerm (j,false) (j,true) inCut u)).submatrix
        (pairCoordinates (S := S) (A := A) n).symm
        (pairCoordinates (S := S) (A := A) n).symm =
      tensorMatrix (onFactor j (complexSitePerm (A := A)
        (blockPerm false true inCut u))) := by
  ext x y
  simp only [Matrix.submatrix_apply, complexSitePerm_apply, tensorMatrix, onFactor]
  have hcoord : (pairCoordinates (S := S) (A := A) n).symm y =
      (fun s i => (pairCoordinates (S := S) (A := A) n).symm x s
        (blockPerm (j,false) (j,true) inCut u s i)) ↔
      ∀ k, y k = (fun s b => x k s (if j = k then blockPerm false true inCut u s b else b)) := by
    constructor
    · intro h k
      funext s b
      have hh := congrFun (congrFun h s) (k,b)
      simpa [pairCoordinates, blockPerm_pair_action] using hh
    · intro h
      funext s i
      rcases i with ⟨k,b⟩
      have hh := congrFun (congrFun (h k) s) b
      simpa [pairCoordinates, blockPerm_pair_action] using hh
  rw [if_congr hcoord rfl rfl]
  let p (k : Fin n) := y k = (fun s b => x k s
    (if j = k then blockPerm false true inCut u s b else b))
  calc
    _ = ∏ k, (if p k then 1 else 0 : ℂ) := by
      have hh := (Fintype.prod_boole (p := p) (M₀ := ℂ)).symm
      by_cases hp : ∀ k, p k
      · have hpp : ∀ k, y k = (fun s b => x k s
          (if j = k then blockPerm false true inCut u s b else b)) := hp
        simpa only [ite_eq_left hp, ite_eq_left hpp] using hh
      · have hpp : ¬ ∀ k, y k = (fun s b => x k s
          (if j = k then blockPerm false true inCut u s b else b)) := hp
        simpa only [ite_eq_right hp, ite_eq_right hpp] using hh
    _ = _ := by
      apply Finset.prod_congr rfl
      intro k _
      by_cases h : j = k
      · simp [p, h, complexSitePerm_apply]
      · simp [p, h, Matrix.one_apply, eq_comm]

theorem tensorMatrix_onFactor_apply {X : Type*} [DecidableEq X] (n : ℕ) (j : Fin n)
    (M : Matrix X X ℂ) (x y : Fin n → X) :
    tensorMatrix (onFactor j M) x y = M (x j) (y j) *
      ∏ k ∈ Finset.univ.erase j, (1 : Matrix X X ℂ) (x k) (y k) := by
  rw [tensorMatrix, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  congr 1
  · simp [onFactor]
  · apply Finset.prod_congr rfl
    intro k hk
    simp [onFactor, Ne.symm (Finset.ne_of_mem_erase hk)]

variable [Fintype Cut]

theorem submatrix_blockMatrix (n : ℕ) (j : Fin n) (C : ℂ) (inCut : Cut → S → Prop) :
    (blockMatrix (A := A) C (j,false) (j,true) inCut).submatrix
        (pairCoordinates (S := S) (A := A) n).symm
        (pairCoordinates (S := S) (A := A) n).symm =
      tensorMatrix (onFactor j (blockMatrix (A := A) C false true inCut)) := by
  rw [blockMatrix_expand C (j,false) (j,true) inCut, blockMatrix_expand C false true inCut]
  ext x y
  rw [tensorMatrix_onFactor_apply]
  simp only [Matrix.submatrix_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    Finset.sum_mul, mul_assoc]
  apply Finset.sum_congr rfl
  intro u _
  congr 1
  have h := congrArg (fun M : Matrix (Fin n → S → Bool → A) (Fin n → S → Bool → A) ℂ =>
    M x y) (submatrix_blockPerm (A := A) n j inCut u)
  simpa only [Matrix.submatrix_apply, tensorMatrix_onFactor_apply] using h

theorem orderedProduct_submatrix {W Y : Type*} [Fintype W] [Fintype Y] [DecidableEq W] [DecidableEq Y]
    (e : W ≃ Y) (n : ℕ) (M : Fin n → Matrix Y Y ℂ) :
    (orderedProduct n M).submatrix e e =
      orderedProduct n (fun j => (M j).submatrix e e) := by
  induction n with
  | zero => exact Matrix.submatrix_one_equiv e
  | succ n ih => rw [orderedProduct, orderedProduct, ← Matrix.submatrix_mul_equiv _ _ e e e, ih]

/-- In physical pair coordinates the ordered block operator is the tensor
power of the original two-copy matrix, not just an equal trace. -/
theorem disjoint_blocks_eq_tensor_power (n : ℕ) (C : ℂ) (inCut : Cut → S → Prop) :
    (orderedProduct n (fun j => blockMatrix (A := A) C (j,false) (j,true) inCut)).submatrix
        (pairCoordinates (S := S) (A := A) n).symm
        (pairCoordinates (S := S) (A := A) n).symm =
      tensorMatrix (fun _ : Fin n => blockMatrix (A := A) C false true inCut) := by
  rw [orderedProduct_submatrix (pairCoordinates (S := S) (A := A) n).symm n
    (fun j => blockMatrix (A := A) C (j,false) (j,true) inCut)]
  simp_rw [submatrix_blockMatrix]
  exact orderedProduct_factor_matrices n (fun _ => blockMatrix (A := A) C false true inCut)

/-- The normalized ordered product has the same tensor-power identification. -/
theorem normalized_disjoint_blocks_eq_tensor_power (n : ℕ) (c C : ℂ)
    (inCut : Cut → S → Prop) :
    (orderedProduct n (fun j => c • blockMatrix (A := A) C (j,false) (j,true) inCut)).submatrix
        (pairCoordinates (S := S) (A := A) n).symm
        (pairCoordinates (S := S) (A := A) n).symm =
      tensorMatrix (fun _ : Fin n => c • blockMatrix (A := A) C false true inCut) := by
  rw [orderedProduct_const_smul]
  have hh := disjoint_blocks_eq_tensor_power (A := A) n C inCut
  change c ^ n • (orderedProduct n (fun j => blockMatrix (A := A) C (j,false) (j,true) inCut)).submatrix
    (pairCoordinates (S := S) (A := A) n).symm (pairCoordinates (S := S) (A := A) n).symm = _
  rw [hh]
  ext x y
  simp only [tensorMatrix, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]

#print axioms Vienna35.normalized_disjoint_blocks_eq_tensor_power
#print axioms Vienna35.disjoint_blocks_eq_tensor_power
end Vienna35
