module
public import Vienna35.ThirteenPhysicalReduction
public import Vienna35.ThirteenMarginalCancel

@[expose] public section
namespace Vienna35.Thirteen
noncomputable section
open scoped BigOperators Classical
open Matrix

theorem mixture6_cancel_of_check (A : List (Fin 13)) (w : CutTriple)
    (h : checkTriple (A,w) = true) (d : Fin 6 → ZMod 2) (f : Fin 6 → ZMod 3)
    (hd : (mixture6B A).cut *ᵥ d = 0) (hf : (mixture6T A).cut *ᵥ f = 0)
    (hne : d ≠ 0 ∨ f ≠ 0) :
    (∑ j, Complex.ofReal ((144:ℝ)⁻¹) *
      ((mixture6B A).phase.χ (dotProduct ((mixture6B A).za j) d) *
       (mixture6T A).phase.χ (dotProduct ((mixture6T A).za j) f))) = 0 := by
  simp only [checkTriple,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨hB,hT⟩,_⟩,hjoint⟩,_⟩ := h
  by_cases hd0 : d = 0
  · have hf0 : f ≠ 0 := hne.resolve_left (by simp [hd0])
    obtain ⟨hr,_,z,hz,hR⟩ := checked_null_response hT hf hf0
    subst d
    have ht (j : Fin 144) : dotProduct ((mixture6T A).za j) f =
        z * dotProduct (digits 3 2 w.ternary.response) (digits 3 2 (label6 j).2) :=
      hR _
    simp only [dotProduct_zero,(mixture6B A).phase.zero,one_mul,ht]
    exact cancel_label6_ternary _ _ hr _ hz
  · obtain ⟨hr,hn,x,hx,hR⟩ := checked_null_response hB hd hd0
    have hb (j : Fin 144) : dotProduct ((mixture6B A).za j) d =
        x * dotProduct (digits 2 4 w.binary.response) (digits 2 4 (label6 j).1) :=
      hR _
    by_cases hf0 : f = 0
    · subst f
      simp only [dotProduct_zero,(mixture6T A).phase.zero,mul_one,hb]
      exact cancel_label6_binary _ _ hr _ hx
    · obtain ⟨_,hfn,y,_,htR⟩ := checked_null_response hT hf hf0
      have hj := (hjoint.resolve_left hn).resolve_left hfn
      have ht (j : Fin 144) : dotProduct ((mixture6T A).za j) f =
          y * dotProduct (digits 3 2 w.ternary.response) (digits 3 2 (label6 j).2) :=
        htR _
      simp only [hb,ht]
      exact label6_joint_graph_cancel _ _ _ hj _ _ (Or.inl hx)

theorem mixture12_cancel_of_check (A : List (Fin 13)) (w : CutTriple)
    (h : checkTriple (A,w) = true) (d : Fin 12 → ZMod 2) (f : Fin 6 → ZMod 3)
    (hd : (mixture12B A).cut *ᵥ d = 0) (hf : (mixture12T A).cut *ᵥ f = 0)
    (hne : d ≠ 0 ∨ f ≠ 0) :
    (∑ j, Complex.ofReal ((36:ℝ)⁻¹) *
      ((mixture12B A).phase.χ (dotProduct ((mixture12B A).za j) d) *
       (mixture12T A).phase.χ (dotProduct ((mixture12T A).za j) f))) = 0 := by
  simp only [checkTriple,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨_,hT⟩,hB⟩,_⟩,hjoint⟩ := h
  by_cases hd0 : d = 0
  · have hf0 : f ≠ 0 := hne.resolve_left (by simp [hd0])
    obtain ⟨hr,_,z,hz,hR⟩ := checked_null_response hT hf hf0
    subst d
    have ht (j : Fin 36) : dotProduct ((mixture12T A).za j) f =
        z * dotProduct (digits 3 2 w.ternary.response) (digits 3 2 (label12 j).2) :=
      hR _
    simp only [dotProduct_zero,(mixture12B A).phase.zero,one_mul,ht]
    exact cancel_label12_ternary _ _ hr _ hz
  · obtain ⟨hr,hn,x,hx,hR⟩ := checked_null_response hB hd hd0
    have hf0 : f = 0 := (bad_response_nonzero hT (hjoint.resolve_left hn)) (hf.trans (mulVec_zero _).symm)
    subst f
    have hb (j : Fin 36) : dotProduct ((mixture12B A).za j) d =
        x * dotProduct (digits 2 2 w.pair.response) (digits 2 2 (label12 j).1) :=
      hR _
    simp only [dotProduct_zero,(mixture12T A).phase.zero,mul_one,hb]
    exact cancel_label12_pair _ _ hr _ hx

#print axioms mixture6_cancel_of_check
#print axioms mixture12_cancel_of_check
end
end Vienna35.Thirteen
