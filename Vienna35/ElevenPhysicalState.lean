module
public import Vienna35.ElevenGraphSplit
public import Vienna35.AME

@[expose] public section
namespace Vienna35.Eleven
noncomputable section
open scoped BigOperators Classical
open Matrix

set_option maxHeartbeats 1500000
local instance physicalFin6DecEq : DecidableEq (Fin 6) := Classical.decEq _
local instance physicalFin5DecEq : DecidableEq (Fin 5) := Classical.decEq _

theorem f4char : ringChar F4 = 2 :=
  (Algebra.ringChar_eq (ZMod 2) F4).symm.trans (ZMod.ringChar_zmod_n 2)

instance : Algebra (ZMod (ringChar F4)) F4 := by
  rw [f4char]
  infer_instance

def manuscriptPhase : FieldPhase F4 := finiteFieldPhase F4

abbrev Alphabet := F3 × F4

def graphAmplitude (t : Fin 6 → F3) (y : Fin 11 → F4) : ℂ :=
  ((Nat.cast (Nat.succ (Nat.succ 0)) : ℂ)^11)⁻¹ * manuscriptPhase.χ (graphQuadratic id y + dotProduct (beta t) y)

/-- The manuscript vector with local coordinates grouped into a single
ternary/quaternary alphabet of size twelve. -/
def physicalState (x : Fin 11 → Alphabet) : ℂ :=
  ∑ t : Fin 6 → F3, ((3:ℂ)^3)⁻¹ *
    (if (fun i => ∑ j, ternaryM i j * t j) = (fun i => (x i).1) then 1 else 0) *
    graphAmplitude t (fun i => (x i).2)

def toFin12 : Alphabet ≃ Fin 12 := Fintype.equivFinOfCardEq (by
  rw [Fintype.card_prod, ZMod.card,card_F4])

def ameVector (x : Config 11 12) : ℂ :=
  physicalState (fun i => toFin12.symm (x i))

theorem splitLabel (S : Finset (Fin 11)) (h : S.card = 5) (z y : Fin 11 → F4) :
    dotProduct z y =
      dotProduct (z ∘ retained (cutList S)) (y ∘ retained (cutList S)) +
      dotProduct (z ∘ traced (cutList S)) (y ∘ traced (cutList S)) := by
  unfold dotProduct
  rw [← Equiv.sum_comp (physicalCut S h) (fun i => z i * y i), Fintype.sum_sum_type]
  simp [physicalCut_inl,physicalCut_inr]

theorem graphAmplitude_eq_local (S : Finset (Fin 11)) (h : S.card = 5) (y : Fin 11 → F4)
    (t : Fin 6 → F3) :
    graphAmplitude t y =
      localGraph manuscriptPhase (cutList S) t (y ∘ retained (cutList S), y ∘ traced (cutList S)) := by
  rw [graphAmplitude, graphQuadratic_split S h, splitLabel S h]
  simp only [localGraph, splitGraphVector, dotProduct, Function.comp_apply, add_mul, Finset.sum_add_distrib]
  apply congrArg fun z : ℂ => ((2:ℂ)^11)⁻¹ * z
  apply congrArg manuscriptPhase.χ
  abel

def exposeCut (S : Finset (Fin 11)) (h : S.card = 5) :
    (Fin 11 → Alphabet) ≃
      ((Fin 5 → F3) × (Fin 5 → F4)) × ((Fin 6 → F3) × (Fin 6 → F4)) where
  toFun x := ((fun i => (x (retained (cutList S) i)).1, fun i => (x (retained (cutList S) i)).2),
      (fun j => (x (traced (cutList S) j)).1, fun j => (x (traced (cutList S) j)).2))
  invFun x i := ((physicalCut S h).symm i).elim
    (fun a => (x.1.1 a,x.1.2 a)) (fun b => (x.2.1 b,x.2.2 b))
  left_inv x := by
    funext i
    obtain ⟨i,rfl⟩ := (physicalCut S h).surjective i
    dsimp only
    rw [Equiv.symm_apply_apply]
    cases i <;> simp [physicalCut_inl,physicalCut_inr]
  right_inv x := by
    apply Prod.ext <;> apply Prod.ext <;> funext i <;>
      simp [← physicalCut_inl S h, ← physicalCut_inr S h]

theorem physicalState_split (S : Finset (Fin 11)) (h : S.card = 5) (x : Fin 11 → Alphabet) :
    physicalState x = localState manuscriptPhase (cutList S) (exposeCut S h x) := by
  unfold physicalState localState coupledVector
  apply Finset.sum_congr rfl
  intro t _
  rw [graphAmplitude_eq_local S h]
  have hB : (fun i => ∑ j, ternaryM i j * t j) = (fun i => (x i).1) ↔
      (splitTernary (cutList S) t, mb (cutList S) *ᵥ t) =
        ((exposeCut S h x).1.1, (exposeCut S h x).2.1) := by
    simp only [Prod.ext_iff, splitTernary, AddMonoidHom.coe_mk,
      ZeroHom.coe_mk, ma, mb, exposeCut, Equiv.coe_fn_mk]
    constructor
    · intro he
      exact ⟨congrArg (fun zy => zy ∘ retained (cutList S)) he,
        congrArg (fun zy => zy ∘ traced (cutList S)) he⟩
    · rintro ⟨he₁,he₂⟩
      funext i
      obtain ⟨j,rfl⟩ := (physicalCut S h).surjective i
      cases j with
      | inl j => simpa only [physicalCut_inl, Matrix.mulVec, dotProduct, Matrix.of_apply] using congrFun he₁ j
      | inr j => simpa only [physicalCut_inr, Matrix.mulVec, dotProduct, Matrix.of_apply] using congrFun he₂ j
  by_cases hX : (fun i => ∑ j, ternaryM i j * t j) = (fun i => (x i).1)
  · have he := hB.mp hX
    simp only [hX, ite_true, basisBranch, he]
    rfl
  · have he : ¬ ((splitTernary (cutList S) t, mb (cutList S) *ᵥ t) =
        ((exposeCut S h x).1.1, (exposeCut S h x).2.1)) := fun yes => hX (hB.mpr yes)
    simp only [hX, ite_false, basisBranch, he]
    rfl

end
end Vienna35.Eleven
