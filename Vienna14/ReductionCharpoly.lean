module
public import Vienna14.ReductionAtZero
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
@[expose] public section
noncomputable section
namespace Vienna14
open MvPolynomial
open scoped BigOperators Matrix
theorem reductionMatrix_eval_mulVec {ι R S : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [CommRing S] (q : ℕ) (g : ι → MvPolynomial ι R)
    (hg : ∀ i, (g i).totalDegree < q) (f : R →+* S) (x : ι → S)
    (hx : ∀ i, x i ^ q = eval₂ f x (g i)) (W : MvPolynomial ι R) :
    let v : (ι → Fin q) → S := fun b => exponentValue x (boundedMonomial q b)
    (reductionMatrix q g hg W).map f *ᵥ v = eval₂ f x W • v := by
  classical
  ext a
  change (∑ b, f (∑ u ∈ W.support, W.coeff u *
        reductionCoordinates q g hg (boundedMonomial q a + u) b) *
      exponentValue x (boundedMonomial q b)) =
    eval₂ f x W * exponentValue x (boundedMonomial q a)
  simp_rw [map_sum, Finset.sum_mul, map_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, reductionCoordinates_evaluate q g hg f x hx, exponentValue_add]
  simp_rw [← mul_left_comm (exponentValue x (boundedMonomial q a)), ← Finset.mul_sum]
  rw [← eval₂_expansion, mul_comm]

theorem reductionMatrix_eval_charpoly_zero {ι R S : Type*} [Fintype ι] [DecidableEq ι]
    [CommRing R] [Field S] (q : ℕ) (hq : 0 < q) (g : ι → MvPolynomial ι R)
    (hg : ∀ i, (g i).totalDegree < q) (f : R →+* S) (x : ι → S)
    (hx : ∀ i, x i ^ q = eval₂ f x (g i)) (W : MvPolynomial ι R) :
    Polynomial.eval₂ f (eval₂ f x W) (reductionMatrix q g hg W).charpoly = 0 := by
  classical
  let M := (reductionMatrix q g hg W).map f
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
  have hMv : M *ᵥ v = eval₂ f x W • v := reductionMatrix_eval_mulVec q g hg f x hx W
  rw [← Polynomial.eval_map, ← Matrix.charpoly_map]
  rw [Matrix.eval_charpoly]
  apply (Matrix.exists_mulVec_eq_zero_iff).mp
  refine ⟨v,hv,?_⟩
  rw [Matrix.sub_mulVec]
  change Matrix.scalar _ (eval₂ f x W) *ᵥ v - M *ᵥ v = 0
  have hs : Matrix.scalar (ι → Fin q) (eval₂ f x W) = eval₂ f x W • (1 : Matrix (ι → Fin q) (ι → Fin q) S) := by
    ext a b
    by_cases h : a = b <;> simp [Matrix.scalar,Matrix.diagonal,h]
  rw [hs,Matrix.smul_mulVec,Matrix.one_mulVec,hMv,sub_self]

end Vienna14
#print axioms Vienna14.reductionMatrix_eval_charpoly_zero
