module
public import Vienna14.ReductionEvaluation
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

@[expose] public section
noncomputable section
namespace Vienna14
open MvPolynomial
open scoped BigOperators

def reductionMatrix {ι R : Type*} [Fintype ι] [CommRing R]
    (q : ℕ) (g : ι → MvPolynomial ι R) (hg : ∀ i, (g i).totalDegree < q)
    (W : MvPolynomial ι R) : Matrix (ι → Fin q) (ι → Fin q) R :=
  fun a b => ∑ u ∈ W.support, W.coeff u *
    reductionCoordinates q g hg (boundedMonomial q a + u) b

/-- A root of the critical relations at which the objective equals the threshold
forces the symbolic reduction determinant to vanish after specialization. -/
theorem reductionMatrix_det_eval_zero {ι R S : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [Field S] (q : ℕ) (hq : 0 < q) (g : ι → MvPolynomial ι R)
    (hg : ∀ i, (g i).totalDegree < q) (f : R →+* S) (x : ι → S)
    (hx : ∀ i, x i ^ q = eval₂ f x (g i)) (W : MvPolynomial ι R)
    (hW : eval₂ f x W = 0) :
    f (reductionMatrix q g hg W).det = 0 := by
  classical
  let M := reductionMatrix q g hg W
  let v : (ι → Fin q) → S := fun b => exponentValue x (boundedMonomial q b)
  let b₀ : ι → Fin q := fun _ => ⟨0,hq⟩
  have hv₀ : v b₀ = 1 := by
    have hb : boundedMonomial q b₀ = 0 := by ext i; rfl
    simp [v,hb,exponentValue,monomial_zero']
  have hv : v ≠ 0 := by
    intro he
    have : v b₀ = 0 := congrFun he b₀
    rw [hv₀] at this
    exact one_ne_zero this
  rw [RingHom.map_det]
  apply (Matrix.exists_mulVec_eq_zero_iff (M := M.map f)).mp
  refine ⟨v,hv,?_⟩
  ext a
  change (∑ b, f (∑ u ∈ W.support, W.coeff u *
        reductionCoordinates q g hg (boundedMonomial q a + u) b) *
      exponentValue x (boundedMonomial q b)) = 0
  simp_rw [map_sum, Finset.sum_mul, map_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, reductionCoordinates_evaluate q g hg f x hx, exponentValue_add]
  simp_rw [← mul_left_comm (exponentValue x (boundedMonomial q a)), ← Finset.mul_sum]
  rw [← eval₂_expansion, hW, mul_zero]

end Vienna14
#print axioms Vienna14.reductionMatrix_det_eval_zero

