module
public import Vienna35.ThirteenResponseWeights
public import Vienna35.ThirteenCutSound
public import Vienna35.GraphResponseCertificate

@[expose] public section
namespace Vienna35.Thirteen
noncomputable section
open scoped BigOperators
open Matrix

theorem label6_binary_response_card : ∀ (r : Fin 4 → ZMod 2), r ≠ 0 → ∀ v : ZMod 2,
    ((Finset.univ : Finset (Fin 144)).filter (fun t =>
      dotProduct r (digits 2 4 (label6 t).1) = v)).card = 72 := by
  decide +kernel

theorem label6_ternary_response_card : ∀ (r : Fin 2 → ZMod 3), r ≠ 0 → ∀ v : ZMod 3,
    ((Finset.univ : Finset (Fin 144)).filter (fun t =>
      dotProduct r (digits 3 2 (label6 t).2) = v)).card = 48 := by
  decide +kernel

theorem label12_pair_response_card : ∀ (r : Fin 2 → ZMod 2), r ≠ 0 → ∀ v : ZMod 2,
    ((Finset.univ : Finset (Fin 36)).filter (fun t =>
      dotProduct r (digits 2 2 (label12 t).1) = v)).card = 18 := by
  decide +kernel

theorem label12_ternary_response_card : ∀ (r : Fin 2 → ZMod 3), r ≠ 0 → ∀ v : ZMod 3,
    ((Finset.univ : Finset (Fin 36)).filter (fun t =>
      dotProduct r (digits 3 2 (label12 t).2) = v)).card = 12 := by
  decide +kernel

theorem uniformRecord_of_counts {F J : Type} [Fintype F] [DecidableEq F] [Fintype J]
    (resp : J → F) (c : ℝ) (m : ℕ)
    (hc : ∀ v, ((Finset.univ : Finset J).filter (fun t => resp t = v)).card = m)
    (hcm : (m:ℝ)*c = (Fintype.card F : ℝ)⁻¹) (v : F) :
    recordWeight (V := fun _ : Unit => F) (fun j _ => resp j) (fun _ => c) () v =
      (Fintype.card F : ℝ)⁻¹ := by
  classical
  have h : recordWeight (V := fun _ : Unit => F) (fun j _ => resp j) (fun _ => c) () v =
      ∑ t : J, if resp t = v then c else 0 := by
    unfold recordWeight
    apply Finset.sum_congr rfl
    intro t _
    by_cases ht : resp t = v <;> simp [ht]
  rw [h,← Finset.sum_filter,Finset.sum_const, hc,nsmul_eq_mul,hcm]

theorem cancel_label6_binary (P : FieldPhase (ZMod 2)) (r : Fin 4 → ZMod 2)
    (hr : r ≠ 0) (x : ZMod 2) (hx : x ≠ 0) :
    (∑ j : Fin 144, Complex.ofReal ((144:ℝ)⁻¹) * P.χ (x * dotProduct r (digits 2 4 (label6 j).1))) = 0 := by
  apply zero_branch_phase_of_uniform_record (V := fun _ : Unit => ZMod 2)
    (fun j _ => dotProduct r (digits 2 4 (label6 j).1)) (fun _ => (144:ℝ)⁻¹) ()
    (uniformRecord_of_counts _ _ 72 (label6_binary_response_card r hr) (by norm_num [ZMod.card]))
    (fun v => P.χ (x*v))
  exact fieldPhase_mul_sum P hx

theorem cancel_label6_ternary (P : FieldPhase (ZMod 3)) (r : Fin 2 → ZMod 3)
    (hr : r ≠ 0) (x : ZMod 3) (hx : x ≠ 0) :
    (∑ j : Fin 144, Complex.ofReal ((144:ℝ)⁻¹) * P.χ (x * dotProduct r (digits 3 2 (label6 j).2))) = 0 := by
  apply zero_branch_phase_of_uniform_record (V := fun _ : Unit => ZMod 3)
    (fun j _ => dotProduct r (digits 3 2 (label6 j).2)) (fun _ => (144:ℝ)⁻¹) ()
    (uniformRecord_of_counts _ _ 48 (label6_ternary_response_card r hr) (by norm_num [ZMod.card]))
    (fun v => P.χ (x*v))
  exact fieldPhase_mul_sum P hx

theorem cancel_label12_pair (P : FieldPhase (ZMod 2)) (r : Fin 2 → ZMod 2)
    (hr : r ≠ 0) (x : ZMod 2) (hx : x ≠ 0) :
    (∑ j : Fin 36, Complex.ofReal ((36:ℝ)⁻¹) * P.χ (x * dotProduct r (digits 2 2 (label12 j).1))) = 0 := by
  apply zero_branch_phase_of_uniform_record (V := fun _ : Unit => ZMod 2)
    (fun j _ => dotProduct r (digits 2 2 (label12 j).1)) (fun _ => (36:ℝ)⁻¹) ()
    (uniformRecord_of_counts _ _ 18 (label12_pair_response_card r hr) (by norm_num [ZMod.card]))
    (fun v => P.χ (x*v))
  exact fieldPhase_mul_sum P hx

theorem cancel_label12_ternary (P : FieldPhase (ZMod 3)) (r : Fin 2 → ZMod 3)
    (hr : r ≠ 0) (x : ZMod 3) (hx : x ≠ 0) :
    (∑ j : Fin 36, Complex.ofReal ((36:ℝ)⁻¹) * P.χ (x * dotProduct r (digits 3 2 (label12 j).2))) = 0 := by
  apply zero_branch_phase_of_uniform_record (V := fun _ : Unit => ZMod 3)
    (fun j _ => dotProduct r (digits 3 2 (label12 j).2)) (fun _ => (36:ℝ)⁻¹) ()
    (uniformRecord_of_counts _ _ 12 (label12_ternary_response_card r hr) (by norm_num [ZMod.card]))
    (fun v => P.χ (x*v))
  exact fieldPhase_mul_sum P hx

/-- A nonzero kernel displacement has nonzero normalized response and
interacts with each label via a nonzero scalar times that response. -/
theorem checked_null_response {q m n r : ℕ} [Fact q.Prime]
    {M : Matrix (Fin m) (Fin n) (ZMod q)} {L : Matrix (Fin r) (Fin n) (ZMod q)}
    {w : CutWitness} (h : check M L w = true) {d : Fin n → ZMod q}
    (hd : M *ᵥ d = 0) (hn : d ≠ 0) :
    (digits q r w.response ≠ 0) ∧ w.response ≠ 0 ∧
      ∃ s : ZMod q, s ≠ 0 ∧ ∀ a : Fin r → ZMod q,
        dotProduct (Lᵀ *ᵥ a) d = s * dotProduct (digits q r w.response) a := by
  rcases check_sound h with h | ⟨p,v,c,hc,_,_,hLv,he,hline⟩
  · exact False.elim (hn (h.2 (hd.trans (mulVec_zero _).symm)))
  have hdp : d p ≠ 0 := by
    intro hp
    exact hn ((hline d hd).trans (by simp [hp]))
  have hdg : digits q r w.response ≠ 0 := by
    intro hg
    exact hLv (by simp [he,hg])
  have hr : w.response ≠ 0 := by
    intro h0
    apply hdg
    ext j
    simp [digits,h0]
  refine ⟨hdg,hr,d p * c,mul_ne_zero hdp hc,?_⟩
  intro a
  nth_rw 1 [hline d hd]
  rw [label_pairing_of_kernel_multiple,cutResponse,he,smul_dotProduct,smul_eq_mul,mul_assoc]

#print axioms checked_null_response
end
end Vienna35.Thirteen
