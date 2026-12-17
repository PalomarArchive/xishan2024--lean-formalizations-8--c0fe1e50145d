module
public import Vienna35.FifteenPauliInvolutions
public import Vienna35.FifteenStabilizerProduct

@[expose] public section
namespace Vienna35.Fifteen
noncomputable section
open Matrix
open scoped Matrix

def maskVec (m : Nat) : BinaryConfig 15 := fun i => if m.testBit i.val then 1 else 0

def maskPauli (p : PauliMask) : Matrix (BinaryConfig 15) (BinaryConfig 15) ℂ :=
  pauliInvolution (maskVec p.1) (maskVec p.2)

def maskSympEq (p q : PauliMask) : Bool :=
  decide (maskVec q.2 ⬝ᵥ maskVec p.1 = maskVec p.2 ⬝ᵥ maskVec q.1)

theorem maskSympEq_gen : genMasks.all (fun p => genMasks.all (maskSympEq p)) = true := by
  decide +kernel

theorem maskSympEq_logical : genMasks.all (maskSympEq logicalMask) = true := by
  decide +kernel

theorem maskPauli_comm {p q} (h : maskSympEq p q = true) : Commute (maskPauli p) (maskPauli q) :=
  pauliInvolution_comm _ _ _ _ (of_decide_eq_true h)

theorem maskPauli_hermitian (p : PauliMask) : (maskPauli p).IsHermitian :=
  pauliInvolution_hermitian _ _

theorem maskPauli_sq (p : PauliMask) : (maskPauli p) * (maskPauli p) = 1 :=
  pauliInvolution_sq _ _

/-- Both manuscript generator strings have exactly two Y labels. In the
row-index convention of pauliOp each Y contributes -i, hence the sign -1. -/
def manuscriptGenPauli (p : PauliMask) := -maskPauli p

theorem genMasks_twoY : genMasks.all (fun p => popMask (p.1 &&& p.2) == 2) = true := by
  decide +kernel

theorem genMasks_parityZero : genMasks.all
    (fun p => decide (maskVec p.2 ⬝ᵥ maskVec p.1 = 0)) = true := by decide +kernel

theorem manuscriptGenPauli_eq {p : PauliMask} (hp : p ∈ genMasks) :
    manuscriptGenPauli p = ((-Complex.I)^popMask (p.1 &&& p.2)) •
      pauliOp (maskVec p.1) (maskVec p.2) := by
  have hy : popMask (p.1 &&& p.2) = 2 := by
    simpa using List.all_eq_true.mp genMasks_twoY p hp
  have hd := of_decide_eq_true (List.all_eq_true.mp genMasks_parityZero p hp)
  rw [manuscriptGenPauli,maskPauli,pauliInvolution,hy]
  simp [hd,pow_two,Complex.I_mul_I]

theorem genMaskPaulis_pairwise : (genMasks.map manuscriptGenPauli).Pairwise Commute := by
  rw [List.pairwise_map]
  have h (p q : PauliMask) (hp : p ∈ genMasks) (hq : q ∈ genMasks) :
      Commute (manuscriptGenPauli p) (manuscriptGenPauli q) := by
    have he := maskPauli_comm (List.all_eq_true.mp (List.all_eq_true.mp maskSympEq_gen p hp) q hq)
    change (-maskPauli p) * (-maskPauli q) = (-maskPauli q) * (-maskPauli p)
    simpa using he.eq
  have aux (l : List PauliMask) (hl : l ⊆ genMasks) :
      l.Pairwise (fun p q => Commute (manuscriptGenPauli p) (manuscriptGenPauli q)) := by
    induction l with
    | nil => exact .nil
    | cons p l ih =>
      apply List.Pairwise.cons
      · exact fun q hq => h p q (hl (by simp)) (hl (by simp [hq]))
      · exact ih (fun q hq => hl (by simp [hq]))
  exact aux _ (fun _ h => h)

def stabilizer15 : Matrix (BinaryConfig 15) (BinaryConfig 15) ℂ :=
  stabilizerProjector (genMasks.reverse.map manuscriptGenPauli)

theorem stabilizer15_is_projection :
    stabilizer15.IsHermitian ∧ stabilizer15*stabilizer15=stabilizer15 := by
  have hc : (genMasks.reverse.map manuscriptGenPauli).Pairwise Commute := by
    rw [List.map_reverse,List.pairwise_reverse]
    exact genMaskPaulis_pairwise.imp fun h => h.symm
  apply stabilizerProjector_is_projection _ hc
  intro g hg
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp hg
  exact ⟨by simpa [manuscriptGenPauli] using (maskPauli_hermitian p).neg,
    by simpa [manuscriptGenPauli] using maskPauli_sq p⟩

theorem stabilizer15_comm_logical : Commute (maskPauli logicalMask) stabilizer15 := by
  apply stabilizerProjector_comm
  intro g hg
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hg
  exact (maskPauli_comm (List.all_eq_true.mp maskSympEq_logical p (List.mem_reverse.mp hp))).neg_right

#print axioms Vienna35.Fifteen.stabilizer15_is_projection
#print axioms Vienna35.Fifteen.stabilizer15_comm_logical
end
end Vienna35.Fifteen
