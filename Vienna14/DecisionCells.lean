module
public import Vienna14.DecisionModelPath
public import Mathlib.Topology.Connected.LocallyPathConnected
@[expose] public section
noncomputable section
namespace Vienna14
open MvPolynomial
open scoped BigOperators
def decisionCellPolynomial (n k e : ℕ) (g : MvPolynomial (ErrorCoord n e) ℝ) :
    MvPolynomial (ErrorCoord n e) ℝ :=
  (1 - ∑ i, X i ^ 2) * (g * (decisionGamma n k e).leadingCoeff)^2

def decisionPositiveSet (n k e : ℕ) (g : MvPolynomial (ErrorCoord n e) ℝ) :
    Set (ErrorCoord n e → ℝ) := {x | 0 < eval x (decisionCellPolynomial n k e g)}

theorem decisionPositiveSet_open (n k e : ℕ) (g : MvPolynomial (ErrorCoord n e) ℝ) :
    IsOpen (decisionPositiveSet n k e g) :=
  isOpen_lt continuous_const (mvPolynomial_real_eval_continuous _)

theorem decisionPositiveSet_properties (n k e : ℕ) (g : MvPolynomial (ErrorCoord n e) ℝ)
    (x : ErrorCoord n e → ℝ) (hx : x ∈ decisionPositiveSet n k e g) :
    (∑ i, x i ^ 2) < 1 ∧ eval x g ≠ 0 ∧ eval x (decisionGamma n k e).leadingCoeff ≠ 0 := by
  have h : 0 < (1 - ∑ i, x i^2) *
      (eval x g * eval x (decisionGamma n k e).leadingCoeff)^2 := by
    simpa [decisionPositiveSet,decisionCellPolynomial] using hx
  refine ⟨by linarith [(pos_of_mul_pos_left h (sq_nonneg _))],?_,?_⟩
  · intro he
    simp [he] at h
  · intro he
    simp [he] at h

theorem decisionPositiveSet_cell_invariant (n k e : ℕ) (hk : 0 < k)
    (g : MvPolynomial (ErrorCoord n e) ℝ) (a b : ErrorCoord n e → ℝ)
    (h : JoinedIn (decisionPositiveSet n k e g) a b) :
    correctsCoordinates n k e a ↔ correctsCoordinates n k e b := by
  have he := correctsCoordinates_path_invariant n k e hk h.somePath.extend
    h.somePath.continuous_extend (fun s hs => by
      rw [h.somePath.extend_apply hs]
      exact (decisionPositiveSet_properties n k e g _ (h.somePath_mem _)).2.2)
  simpa only [Path.extend_zero,Path.extend_one] using he

theorem closure_pathComponentIn_inter_open {α : Type*} [TopologicalSpace α]
    [LocallyPathConnectedSpace α] (S : Set α) (hS : IsOpen S) (a b : α)
    (hb : b ∈ closure (pathComponentIn S a)) (hbS : b ∈ S) :
    b ∈ pathComponentIn S a := by
  obtain ⟨z,hbz,haz⟩ := mem_closure_iff.mp hb _ (hS.pathComponentIn b)
    (mem_pathComponentIn_self hbS)
  exact (show JoinedIn S a z from haz).trans (show JoinedIn S b z from hbz).symm

theorem decisionCellClosure_compact (n k e : ℕ) (g : MvPolynomial (ErrorCoord n e) ℝ)
    (a : ErrorCoord n e → ℝ) :
    IsCompact (closure (pathComponentIn (decisionPositiveSet n k e g) a)) := by
  let K := Set.univ.pi (fun _ : ErrorCoord n e => Set.Icc (-1 : ℝ) 1)
  have hK : IsCompact K := isCompact_univ_pi (fun _ => isCompact_Icc)
  apply hK.of_isClosed_subset isClosed_closure
  apply closure_minimal _ hK.isClosed
  intro x hx
  have hnorm := (decisionPositiveSet_properties n k e g x (pathComponentIn_subset hx)).1
  intro i hi
  have hsq := (Finset.single_le_sum (f := fun j => x j^2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)).trans_lt hnorm
  refine ⟨?_,?_⟩ <;> nlinarith [sq_nonneg (x i + 1),sq_nonneg (x i - 1)]

theorem decisionCellClosure_boundary (n k e : ℕ) (g : MvPolynomial (ErrorCoord n e) ℝ)
    (a b : ErrorCoord n e → ℝ)
    (hb : b ∈ closure (pathComponentIn (decisionPositiveSet n k e g) a))
    (h : b ∉ pathComponentIn (decisionPositiveSet n k e g) a) :
    eval b (decisionCellPolynomial n k e g) ≤ 0 := by
  apply le_of_not_gt
  intro hpos
  exact h (closure_pathComponentIn_inter_open _ (decisionPositiveSet_open n k e g) a b hb hpos)

end Vienna14
#print axioms Vienna14.decisionPositiveSet_cell_invariant
#print axioms Vienna14.decisionCellClosure_compact
#print axioms Vienna14.decisionCellClosure_boundary

