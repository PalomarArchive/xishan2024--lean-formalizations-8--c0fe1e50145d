module
public import Vienna14.ReductionQuotientBasis
@[expose] public section
noncomputable section
namespace Vienna14
open MvPolynomial
open scoped BigOperators
theorem purePowerBasis_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ℕ) (g : ι → MvPolynomial ι ℝ) (hg : ∀ i, (g i).totalDegree < q)
    (b : ι → Fin q) :
    purePowerBasis q g hg b =
      Ideal.Quotient.mk (purePowerIdeal q g) (monomial (boundedMonomial q b) 1) := by
  classical
  unfold purePowerBasis
  exact Module.Basis.mk_apply _ _ _

theorem reductionCoordinateLinear_eq_repr {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ℕ) (g : ι → MvPolynomial ι ℝ) (hg : ∀ i, (g i).totalDegree < q)
    (W : MvPolynomial ι ℝ) (b : ι → Fin q) :
    reductionCoordinateLinear q g hg b W =
      (purePowerBasis q g hg).repr (Ideal.Quotient.mk (purePowerIdeal q g) W) b := by
  classical
  let I := purePowerIdeal q g
  let B := purePowerBasis q g hg
  let Q := Ideal.Quotient.mkₐ ℝ I
  let w := B.repr (Q W)
  let S := ∑ a : ι → Fin q, w a • (monomial (boundedMonomial q a) 1 : MvPolynomial ι ℝ)
  have hQ : Q (W-S) = 0 := by
    rw [map_sub,sub_eq_zero]
    have h := B.sum_repr (Q W)
    symm
    simpa only [S,w,map_sum,map_smul,B,purePowerBasis_apply,Q,I,Ideal.Quotient.mkₐ_eq_mk] using h
  have hI : W-S ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hQ
  have he := reductionCoordinateLinear_ideal_zero q g hg b (W-S) hI
  rw [map_sub,sub_eq_zero] at he
  rw [he]
  change reductionCoordinateLinear q g hg b S = w b
  simp only [S,map_sum,map_smul,reductionCoordinateLinear_monomial,reductionCoordinates_bounded,
    smul_eq_mul,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]

/-- The reduction matrix used in the symbolic determinant is exactly the
transpose of the multiplication matrix in the bounded-monomial basis. -/
theorem reductionMatrix_eq_mul_repr {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ℕ) (g : ι → MvPolynomial ι ℝ) (hg : ∀ i, (g i).totalDegree < q)
    (W : MvPolynomial ι ℝ) (a b : ι → Fin q) :
    reductionMatrix q g hg W a b =
      (purePowerBasis q g hg).repr
        (Ideal.Quotient.mk (purePowerIdeal q g) W * purePowerBasis q g hg a) b := by
  classical
  rw [purePowerBasis_apply,← map_mul,← reductionCoordinateLinear_eq_repr]
  conv_rhs =>
    rw [W.as_sum,Finset.sum_mul,map_sum]
  apply Finset.sum_congr rfl
  intro u hu
  rw [monomial_mul_monomial,mul_one,reductionCoordinateLinear_monomial,add_comm]

end Vienna14
#print axioms Vienna14.reductionMatrix_eq_mul_repr

