module
public import Vienna35.ElevenRankChecks

@[expose] public section
namespace Vienna35.Eleven
open Matrix
noncomputable section

def beta (t : Fin 6 → F3) (i : Fin 11) : F4 :=
  omega ^ (dotProduct ell t).val * u i + omega ^ (dotProduct m₀ t).val * v i

theorem line_of_augFin {M : Matrix (Fin 6) (Fin 6) F3} {p : Fin 6} {h x : Fin 6 → F3}
    {L : Matrix (Fin 6) (Fin 7) F3}
    (hL : L * augFin M p = 1) (hh : M *ᵥ h = 0) (hp : h p = 1) (hx : M *ᵥ x = 0) :
    x = x p • h := by
  apply injective_of_left_inverse hL
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Matrix.mulVec, dotProduct, augFin, Matrix.of_apply, Fin.lastCases_last]
    simp_rw [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp [hp]
  · have hrow (z : Fin 6 → F3) : (augFin M p *ᵥ z) j.castSucc = (M *ᵥ z) j := by
      simp [Matrix.mulVec, dotProduct, augFin]
    rw [hrow,hrow]
    rw [Matrix.mulVec_smul, hx, hh]
    simp

theorem label_evaluation_change {p : Fin 6} {h t t' f : Fin 6 → F3}
    (ht : t ≠ t') (hl : t-t' = (t-t') p • h) (hf : dotProduct f h ≠ 0) :
    (omega ^ (dotProduct f t).val - omega ^ (dotProduct f t').val) ≠ 0 := by
  apply sub_ne_zero.mpr
  apply omega_pow_ne
  have hsc : (t-t') p ≠ 0 := by
    intro z
    exact ht (sub_eq_zero.mp (by simpa [z] using hl))
  apply sub_ne_zero.mp
  rw [← dotProduct_sub, hl, dotProduct_smul, smul_eq_mul]
  exact mul_ne_zero hsc hf

theorem label_evaluation_constant {p : Fin 6} {h t t' f : Fin 6 → F3}
    (hl : t-t' = (t-t') p • h) (hf : dotProduct f h = 0) :
    (omega ^ (dotProduct f t).val - omega ^ (dotProduct f t').val) = 0 := by
  have he : dotProduct f t - dotProduct f t' = 0 := by
    rw [← dotProduct_sub, hl, dotProduct_smul, hf, smul_zero]
  rw [sub_eq_zero.mp he, sub_self]

theorem beta_pairing_change (A : List (Fin 11))
    {p : Fin 6} {h t t' : Fin 6 → F3} {w : Fin 6 → F4}
    (ht : t ≠ t') (hl : t-t' = (t-t') p • h)
    (hflag : xor (labelFlag ell h (u ∘ traced A) w) (labelFlag m₀ h (v ∘ traced A) w) = true) :
    dotProduct (beta t ∘ traced A - beta t' ∘ traced A) w ≠ 0 := by
  let c₁ := omega ^ (dotProduct ell t).val - omega ^ (dotProduct ell t').val
  let c₂ := omega ^ (dotProduct m₀ t).val - omega ^ (dotProduct m₀ t').val
  let v₁ := dotProduct (u ∘ traced A) w
  let v₂ := dotProduct (v ∘ traced A) w
  have he : beta t ∘ traced A - beta t' ∘ traced A =
      c₁ • (u ∘ traced A) + c₂ • (v ∘ traced A) := by
    funext i
    simp only [Function.comp_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, beta]
    dsimp [c₁,c₂]
    ring
  rw [he, add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  change c₁*v₁ + c₂*v₂ ≠ 0
  have hx (f : Fin 6 → F3) (v : F4) :
      (omega ^ (dotProduct f t).val - omega ^ (dotProduct f t').val) * v ≠ 0 ↔
        dotProduct f h ≠ 0 ∧ v ≠ 0 := by
    constructor
    · intro hu
      exact ⟨fun hz => hu (by rw [label_evaluation_constant hl hz, zero_mul]),
        fun hz => hu (by rw [hz, mul_zero])⟩
    · rintro ⟨hf,hv⟩
      exact mul_ne_zero (label_evaluation_change ht hl hf) hv
  have hf₁ : labelFlag ell h (u ∘ traced A) w = decide (c₁*v₁ ≠ 0) := by
    simp only [labelFlag, ← Bool.decide_and, c₁, v₁, hx]
  have hf₂ : labelFlag m₀ h (v ∘ traced A) w = decide (c₂*v₂ ≠ 0) := by
    simp only [labelFlag, ← Bool.decide_and, c₂, v₂, hx]
  rw [hf₁,hf₂] at hflag
  by_cases h₁ : c₁*v₁ = 0 <;> by_cases h₂ : c₂*v₂ = 0
  · simp [h₁,h₂,Bool.xor] at hflag
  · simpa only [h₁, zero_add] using h₂
  · simpa only [h₂, add_zero] using h₁
  · simp [h₁,h₂,Bool.xor] at hflag

/-- The certificate eliminates all distinct branches with equal traced
ternary coordinates, including exactly the rank-deficient cuts. -/
theorem checkBranches_separates {A : List (Fin 11)} (hc : checkBranches A = true)
    {t t' : Fin 6 → F3} (hne : t ≠ t') (he : mb A *ᵥ t = mb A *ᵥ t') :
    ∃ w : Fin 6 → F4, graphBlock A *ᵥ w = 0 ∧
      dotProduct (beta t ∘ traced A - beta t' ∘ traced A) w ≠ 0 := by
  unfold checkBranches at hc
  dsimp only at hc
  split at hc
  · rename_i hf
    exact (hne (injective_of_left_inverse (checkLeft_sound hf) he)).elim
  · split at hc
    · rename_i p h g w hN hG
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      obtain ⟨⟨⟨⟨hp,hh⟩,hL⟩,hw⟩,hX⟩ := hc
      refine ⟨w, checkNull_sound hw, beta_pairing_change A (p := p) hne ?_ hX⟩
      apply line_of_augFin (checkLeft_sound hL) (checkNull_sound hh) hp
      rw [Matrix.mulVec_sub, he, sub_self]
    · simp at hc

#print axioms Vienna35.Eleven.checkBranches_separates

end
end Vienna35.Eleven
