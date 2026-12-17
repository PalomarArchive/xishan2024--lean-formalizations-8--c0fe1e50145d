module
public import Vienna35.LongOddMotherDeletion

@[expose] public section
namespace Vienna35.LongOddMother
noncomputable section
open Matrix
open scoped BigOperators Matrix Classical

variable {K E J : Type*} [Field K] [Field E] [Fintype J]

def parentWord (A : Matrix J J E) (u : J → E) : J ⊕ J → E :=
  Sum.elim u (u ᵥ* A)

theorem automorphism_vecMul (σ : E ≃+* E) (A : Matrix J J E) (v : J → E) :
    σ ∘ (v ᵥ* A) = (σ ∘ v) ᵥ* A.map σ := by
  funext i
  simp [Function.comp_apply,Matrix.vecMul,dotProduct,Matrix.map_apply,map_sum,map_mul]

theorem parent_right_injective (σ : E ≃+* E) (A : Matrix J J E)
    (hA : A * (A.map σ).transpose = -1) :
    Function.Injective (fun u : J → E => u ᵥ* A) := by
  intro u v h
  have h' := congrArg (fun w => w ᵥ* (A.map σ).transpose) h
  simp only [Matrix.vecMul_vecMul,hA,Matrix.vecMul_neg,Matrix.vecMul_one,neg_inj] at h'
  exact h'

theorem parent_word_orthogonality (σ : E ≃+* E) (A : Matrix J J E)
    (hA : A * (A.map σ).transpose = -1) (u v : J → E) :
    dotProduct (parentWord A u) (σ ∘ parentWord A v) = 0 := by
  have he : dotProduct (parentWord A u) (σ ∘ parentWord A v) =
      dotProduct u (σ ∘ v) + dotProduct (u ᵥ* A) (σ ∘ (v ᵥ* A)) := by
    simp only [dotProduct, Fintype.sum_sum_type, parentWord,Function.comp_apply,Sum.elim_inl,Sum.elim_inr]
  rw [he,automorphism_vecMul,← dotProduct_mulVec,Matrix.mulVec_vecMul,hA,
    Matrix.neg_mulVec,Matrix.one_mulVec,dotProduct_neg,add_neg_cancel]

def parentLabels (A : Matrix J J E) (e : E →+ K × K) :
    (J → E) →+ WeylLabels (J ⊕ J) K where
  toFun u := (fun i => (e (parentWord A u i)).1, fun i => (e (parentWord A u i)).2)
  map_zero' := by
    apply Prod.ext <;> funext i <;> cases i <;> simp [parentWord]
  map_add' u v := by
    apply Prod.ext <;> funext i <;> cases i <;> simp [parentWord,Matrix.add_vecMul]

/-- A coordinate system for a quadratic extension transfers the exact
Hermitian pairing to the alternating base-field Weyl pairing. -/
theorem parent_label_orthogonality (σ : E ≃+* E) (A : Matrix J J E)
    (hA : A * (A.map σ).transpose = -1) (e : E →+ K × K) (φ : E →+ K)
    (he : ∀ x y : E, φ (x*σ y) = (e y).2*(e x).1 - (e x).2*(e y).1)
    (u v : J → E) :
    dotProduct (parentLabels A e v).2 (parentLabels A e u).1 =
      dotProduct (parentLabels A e u).2 (parentLabels A e v).1 := by
  have h := congrArg φ (parent_word_orthogonality σ A hA u v)
  simp only [dotProduct,map_sum,map_zero,Function.comp_apply,he,Finset.sum_sub_distrib] at h
  exact sub_eq_zero.mp h

theorem parent_code_isotropic (σ : E ≃+* E) (A : Matrix J J E)
    (hA : A * (A.map σ).transpose = -1) (e : E →+ K × K) (φ : E →+ K)
    (he : ∀ x y : E, φ (x*σ y) = (e y).2*(e x).1 - (e x).2*(e y).1)
    (T : AddSubgroup (J → E)) : Isotropic (T.map (parentLabels A e)) := by
  intro c d
  obtain ⟨u,hu,huc⟩ := c.property
  obtain ⟨v,hv,hvd⟩ := d.property
  change dotProduct d.val.2 c.val.1 = dotProduct c.val.2 d.val.1
  rw [← huc,← hvd]
  exact parent_label_orthogonality σ A hA e φ he u v

#print axioms parent_word_orthogonality
#print axioms parent_code_isotropic
end
end Vienna35.LongOddMother
