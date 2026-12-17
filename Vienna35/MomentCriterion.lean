module
public import Vienna35.MomentExpansion

@[expose] public section
namespace Vienna35
open scoped BigOperators Classical
variable {S A Cut ι : Type*} [Fintype S] [Fintype A] [Fintype Cut] [Fintype ι]

abbrev Replica (n : ℕ) := Fin n × Bool

noncomputable def momentPermSum (n : ℕ) (C : ℂ) (left right : Fin n → ι)
    (inCut : Cut → S → Prop) : ℂ :=
  ∑ p : Equiv.Perm ι, ∑ x : Fin n → Option Cut, (∏ j, blockWeight C (x j)) *
    (Fintype.card A : ℂ) ^ (∑ s, cycleCount (p *
      orderedProduct n (fun j => blockPerm (left j) (right j) inCut (x j) s)))

theorem orderedProduct_const_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (c : ℂ) : ∀ (n : ℕ) (F : Fin n → Matrix ι ι ℂ),
    orderedProduct n (fun j => c • F j) = c ^ n • orderedProduct n F := by
  intro n
  induction n with
  | zero => intro F; simp [orderedProduct]
  | succ n ih =>
    intro F
    rw [orderedProduct, ih, orderedProduct, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      pow_succ']

/-- Exact normalized trace coefficient with the manuscript's `(2n)!`
and `(h/(C(h-1)))^n` factors on disjoint replica pairs. -/
theorem trace_normalized_disjoint_blocks (n : ℕ) (C h : ℂ)
    (left right : Fin n → ι) (hcard : Fintype.card ι = 2*n)
    (inCut : Cut → S → Prop) :
    ((symmetricMatrix : Matrix (S → ι → A) (S → ι → A) ℂ) *
      orderedProduct n (fun j : Fin n =>
        (h / (C * (h - 1))) • blockMatrix C (left j) (right j) inCut)).trace =
    (h / (C * (h - 1))) ^ n *
      (((2*n).factorial : ℂ)⁻¹ * momentPermSum (A := A) n C left right inCut) := by
  rw [orderedProduct_const_smul, Matrix.mul_smul, Matrix.trace_smul]
  change _ * _ = _
  congr 1
  unfold momentPermSum
  rw [trace_symmetric_blocks n C left right inCut, hcard]

theorem actual_replica_count (n : ℕ) : Fintype.card (Replica n) = 2*n := by
  change Fintype.card (Fin n × Bool) = _
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]

#print axioms Vienna35.trace_normalized_disjoint_blocks
end Vienna35
