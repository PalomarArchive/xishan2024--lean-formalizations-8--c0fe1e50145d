module
public import Vienna35.ThirteenLabelSchedule
public import Vienna35.GraphJointCancellation
public import Mathlib.Tactic.NormNum

@[expose] public section
namespace Vienna35.Thirteen
noncomputable section
open scoped BigOperators Classical

theorem uniform_label6_response_measure (p : Nat × Nat)
    (hp : p = (15,4) ∨ p = (11,4) ∨ p = (7,7)) (v : ZMod 2 × ZMod 3) :
    recordWeight (V := fun _ : Unit => ZMod 2 × ZMod 3)
      (fun j _ => label6Response p j) (fun _ => (144:ℝ)⁻¹) () v =
        (Fintype.card (ZMod 2 × ZMod 3) : ℝ)⁻¹ := by
  have hR : recordWeight (V := fun _ : Unit => ZMod 2 × ZMod 3)
      (fun j _ => label6Response p j) (fun _ => (144:ℝ)⁻¹) () v =
      ∑ t : Fin 144, if label6Response p t = v then (144:ℝ)⁻¹ else 0 := by
    unfold recordWeight
    apply Finset.sum_congr rfl
    intro t _
    by_cases hh : label6Response p t = v <;> simp [hh]
  have hF := Finset.sum_filter
    (s := (Finset.univ : Finset (Fin 144))) (p := fun t => label6Response p t = v)
    (f := fun _ => (144:ℝ)⁻¹)
  rw [hR, ← hF, Finset.sum_const, label6_joint_response_uniform p hp,
    Fintype.card_prod, ZMod.card, ZMod.card]
  norm_num [nsmul_eq_mul]

/-- For each overlapping deficient-cut response code listed in the manuscript,
the literal 144-branch schedule cancels the joint graph phase in all
nonzero directions, not only in the computation of sample counts. -/
theorem label6_joint_graph_cancel (P : FieldPhase (ZMod 2)) (Q : FieldPhase (ZMod 3))
    (p : Nat × Nat) (hp : p = (15,4) ∨ p = (11,4) ∨ p = (7,7))
    (d : ZMod 2) (e : ZMod 3) (hne : d ≠ 0 ∨ e ≠ 0) :
    (∑ j : Fin 144, Complex.ofReal ((144:ℝ)⁻¹) *
      (P.χ (d * (label6Response p j).1) * Q.χ (e * (label6Response p j).2))) = 0 :=
  graph_jointResponse_cancel P Q (label6Response p) (fun _ => (144:ℝ)⁻¹)
    (uniform_label6_response_measure p hp) d e hne

#print axioms Vienna35.Thirteen.label6_joint_graph_cancel
end
end Vienna35.Thirteen
