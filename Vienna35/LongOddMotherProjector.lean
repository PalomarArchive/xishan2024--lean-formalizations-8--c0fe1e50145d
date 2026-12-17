module
public import Vienna35.LongOddMotherWeyl
public import Vienna35.FifteenProjectionEnsemble

@[expose] public section
namespace Vienna35.LongOddMother
noncomputable section
open Matrix
open scoped BigOperators Matrix Classical

variable {F I : Type*} [Field F] [Fintype F] [Fintype I] [DecidableEq I]
variable (P : FieldPhase F)

abbrev WeylLabels (I F : Type*) := (I → F) × (I → F)
abbrev CodeGroup (I F : Type*) [AddGroup F] := AddSubgroup (WeylLabels I F)

def Isotropic (C : CodeGroup I F) : Prop :=
  ∀ c d : C, dotProduct d.val.2 c.val.1 = dotProduct c.val.2 d.val.1

def codeWeyl (C : CodeGroup I F) (c : C) : Matrix (I → F) (I → F) ℂ :=
  weyl P c.val.1 c.val.2

theorem codeWeyl_add (h2 : (2:F) ≠ 0) (C : CodeGroup I F) (hC : Isotropic C) (c d : C) :
    codeWeyl P C c * codeWeyl P C d = codeWeyl P C (c+d) :=
  weyl_mul_isotropic P h2 _ _ _ _ (hC c d)

theorem codeWeyl_neg (h2 : (2:F) ≠ 0) (C : CodeGroup I F) (c : C) :
    (codeWeyl P C c)ᴴ = codeWeyl P C (-c) :=
  weyl_adjoint P h2 _ _

def codeProjector (C : CodeGroup I F) [Fintype C] : Matrix (I → F) (I → F) ℂ :=
  ((Fintype.card C : ℂ)⁻¹) • ∑ c : C, codeWeyl P C c

theorem codeProjector_idem (h2 : (2:F) ≠ 0) (C : CodeGroup I F) [Fintype C]
    (hC : Isotropic C) :
    codeProjector P C * codeProjector P C = codeProjector P C := by
  let W := ∑ c : C, codeWeyl P C c
  have hW : W * W = (Fintype.card C : ℂ) • W := by
    change (∑ c : C, codeWeyl P C c) * (∑ d : C, codeWeyl P C d) = _
    rw [Finset.sum_mul]
    simp_rw [Finset.mul_sum,codeWeyl_add P h2 C hC]
    have hsum (c : C) : ∑ d : C, codeWeyl P C (c+d) = W :=
      Equiv.sum_comp (Equiv.addLeft c) (codeWeyl P C)
    simp_rw [hsum]
    rw [Finset.sum_const,Finset.card_univ]
    exact (Nat.cast_smul_eq_nsmul ℂ (Fintype.card C) W).symm
  have hpos : (Fintype.card C : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  change ((Fintype.card C : ℂ)⁻¹ • W) * ((Fintype.card C : ℂ)⁻¹ • W) = _
  rw [Matrix.smul_mul,Matrix.mul_smul,hW,smul_smul,smul_smul,mul_assoc,inv_mul_cancel₀ hpos,mul_one]
  rfl

theorem codeProjector_hermitian (h2 : (2:F) ≠ 0) (C : CodeGroup I F) [Fintype C] :
    (codeProjector P C).IsHermitian := by
  change (codeProjector P C)ᴴ = _
  rw [codeProjector,Matrix.conjTranspose_smul,Matrix.conjTranspose_sum]
  simp_rw [codeWeyl_neg P h2 C]
  rw [show (∑ c : C, codeWeyl P C (-c)) = ∑ c : C, codeWeyl P C c from
    Equiv.sum_comp (Equiv.neg C) (codeWeyl P C)]
  simp

theorem codeWeyl_trace (C : CodeGroup I F) (c : C) :
    Matrix.trace (codeWeyl P C c) = if c = 0 then (Fintype.card (I → F) : ℂ) else 0 := by
  by_cases h : c=0
  · subst c
    simp only [codeWeyl,AddSubgroup.coe_zero,Prod.fst_zero,Prod.snd_zero,weyl_zero,
      Matrix.trace_one,ite_true]
  · have hn : c.val.1 ≠ 0 ∨ c.val.2 ≠ 0 := by
      by_contra! hz
      exact h (Subtype.ext (Prod.ext hz.1 hz.2))
    simp only [codeWeyl,weyl_trace_zero P _ _ hn,h,ite_false]

theorem codeProjector_trace (C : CodeGroup I F) [Fintype C] :
    (codeProjector P C).trace = (Fintype.card C : ℂ)⁻¹ * Fintype.card (I → F) := by
  rw [codeProjector,Matrix.trace_smul,Matrix.trace_sum]
  simp_rw [codeWeyl_trace P C]
  simp [smul_eq_mul]

theorem codeProjector_rank_one (h2 : (2:F) ≠ 0) (C : CodeGroup I F) [Fintype C]
    (hC : Isotropic C) (hcard : Fintype.card C = Fintype.card (I → F)) :
    (codeProjector P C).rank = 1 := by
  have ht := Fifteen.trace_eq_rank_of_idem _ (codeProjector_idem P h2 C hC)
  have hne : (Fintype.card C : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [codeProjector_trace P C,← hcard,inv_mul_cancel₀ hne] at ht
  exact_mod_cast ht.symm

theorem codeProjector_pure (h2 : (2:F) ≠ 0) (C : CodeGroup I F) [Fintype C]
    (hC : Isotropic C) (hcard : Fintype.card C = Fintype.card (I → F)) :
    ∃ u : (I → F) → ℂ, ∀ x y, codeProjector P C x y = u x * star (u y) := by
  obtain ⟨u,hu⟩ := Fifteen.projection_outerProducts (codeProjector_hermitian P h2 C)
    (codeProjector_idem P h2 C hC) (codeProjector_rank_one P h2 C hC hcard)
  exact ⟨u 0,fun x y => by simpa [Fin.sum_univ_one] using hu x y⟩

#print axioms codeProjector_pure
end
end Vienna35.LongOddMother
