module
public import Vienna35.GraphCharacterCut
public import Mathlib.Data.Matrix.Mul

@[expose] public section
namespace Vienna35
noncomputable section
open scoped BigOperators Classical
open Matrix

variable {F I A B : Type*} [Field F] [Fintype F] [Fintype I] [LinearOrder I]
variable [Fintype A] [Fintype B]

def graphQuadraticAlong {J : Type*} [Fintype J] (G : I → I → F) (r : J → I) (x : J → F) : F :=
  ∑ i, ∑ j, if r i < r j then G (r i) (r j) * x i * x j else 0

def graphPhysicalVector (P : FieldPhase F) (c : ℂ) (G : I → I → F) (z : I → F)
    (x : I → F) : ℂ :=
  c * P.χ (graphQuadraticAlong G id x + dotProduct z x)

def graphCutMatrix (G : I → I → F) (a : A → I) (b : B → I) : Matrix B A F :=
  Matrix.of fun j i => G (b j) (a i)

theorem graphQuadraticAlong_split (G : I → I → F) (hG : ∀ i j, G i j = G j i)
    (e : A ⊕ B ≃ I) (x : I → F) :
    graphQuadraticAlong G id x =
      graphQuadraticAlong G (e ∘ Sum.inl) (x ∘ e ∘ Sum.inl) +
      graphQuadraticAlong G (e ∘ Sum.inr) (x ∘ e ∘ Sum.inr) +
      dotProduct ((graphCutMatrix G (e ∘ Sum.inl) (e ∘ Sum.inr)) *ᵥ (x ∘ e ∘ Sum.inl))
        (x ∘ e ∘ Sum.inr) := by
  let a (i : A) := e (.inl i)
  let b (j : B) := e (.inr j)
  let W (i j : I) : F := G i j * x i * x j
  let Q (i j : I) : F := if i < j then W i j else 0
  have hsum (f : I → F) : ∑ i, f i = (∑ i, f (a i)) + ∑ j, f (b j) := by
    rw [← Equiv.sum_comp e f,Fintype.sum_sum_type]
  have hsplit : (∑ i : I, ∑ j : I, Q i j) =
      (∑ i : A, ∑ j : A, Q (a i) (a j)) +
      (∑ i : B, ∑ j : B, Q (b i) (b j)) +
      (∑ j : B, ∑ i : A, (Q (a i) (b j) + Q (b j) (a i))) := by
    rw [hsum]
    simp_rw [hsum (Q _),Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j => Q (a i) (b j))]
    abel
  have hw (i : A) (j : B) : Q (a i) (b j) + Q (b j) (a i) = W (b j) (a i) := by
    have hne : a i ≠ b j := fun he => Sum.inl_ne_inr (e.injective he)
    have hs : W (a i) (b j) = W (b j) (a i) := by
      simp [W,hG (a i) (b j),mul_right_comm]
    rcases lt_or_gt_of_ne hne with h | h
    · simp [Q,h,h.not_gt,hs]
    · simp [Q,h,h.not_gt]
  change (∑ i : I, ∑ j : I, Q i j) = _
  rw [hsplit]
  simp_rw [hw]
  have hcross : (∑ j : B, ∑ i : A, W (b j) (a i)) =
      dotProduct ((graphCutMatrix G a b) *ᵥ (x ∘ a)) (x ∘ b) := by
    simp only [graphCutMatrix,dotProduct,Matrix.mulVec,Matrix.of_apply,Function.comp_apply,
      Finset.sum_mul,W]
    simp only [mul_right_comm]
  exact congrArg (fun z : F => _ + z) hcross

theorem graphPhysicalVector_split (P : FieldPhase F) (c : ℂ) (G : I → I → F)
    (hG : ∀ i j, G i j = G j i) (e : A ⊕ B ≃ I) (z x : I → F) :
    graphPhysicalVector P c G z x =
      splitGraphVector P c
        (fun a => graphQuadraticAlong G (e ∘ Sum.inl) a + dotProduct (z ∘ e ∘ Sum.inl) a)
        (graphQuadraticAlong G (e ∘ Sum.inr))
        (fun a => (graphCutMatrix G (e ∘ Sum.inl) (e ∘ Sum.inr)) *ᵥ a)
        (z ∘ e ∘ Sum.inr) (x ∘ e ∘ Sum.inl,x ∘ e ∘ Sum.inr) := by
  rw [graphPhysicalVector,graphQuadraticAlong_split G hG e x]
  have h : dotProduct z x =
      dotProduct (z ∘ e ∘ Sum.inl) (x ∘ e ∘ Sum.inl) +
        dotProduct (z ∘ e ∘ Sum.inr) (x ∘ e ∘ Sum.inr) := by
    unfold dotProduct
    rw [← Equiv.sum_comp e (fun i => z i * x i),Fintype.sum_sum_type]
    rfl
  rw [h]
  simp only [splitGraphVector,dotProduct,add_mul,Finset.sum_add_distrib]
  exact congrArg (fun l : F => c * P.χ l) (by abel)

#print axioms graphPhysicalVector_split
end
end Vienna35
