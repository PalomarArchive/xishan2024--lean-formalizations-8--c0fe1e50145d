module
public import Vienna14.ReductionDiamond
@[expose] public section
noncomputable section
namespace Vienna14
open MvPolynomial
open scoped BigOperators
def reductionCoordinateLinear {ι R : Type*} [Fintype ι] [CommRing R]
    (q : ℕ) (g : ι → MvPolynomial ι R) (hg : ∀ i, (g i).totalDegree < q)
    (b : ι → Fin q) : MvPolynomial ι R →ₗ[R] R where
  toFun P := Finsupp.sum P.coeff (fun u r => r * reductionCoordinates q g hg u b)
  map_add' P Q := by
    change Finsupp.sum (P.coeff+Q.coeff) (fun u s => s * reductionCoordinates q g hg u b) = _
    exact Finsupp.sum_add_index' (fun u => zero_mul _) (fun u x y => add_mul _ _ _)
  map_smul' r P := by
    change Finsupp.sum (r • P.coeff) (fun u s => s * reductionCoordinates q g hg u b) = r * Finsupp.sum P.coeff _
    rw [Finsupp.sum_smul_index (fun u => zero_mul _)]
    simp only [Finsupp.sum, Finset.mul_sum,mul_assoc]

theorem reductionCoordinateLinear_monomial {ι R : Type*} [Fintype ι] [CommRing R]
    (q : ℕ) (g : ι → MvPolynomial ι R) (hg : ∀ i, (g i).totalDegree < q)
    (b : ι → Fin q) (a : ι →₀ ℕ) (r : R) :
    reductionCoordinateLinear q g hg b (monomial a r) = r * reductionCoordinates q g hg a b := by
  change (Finsupp.single a r).sum (fun u s => s * reductionCoordinates q g hg u b) = _
  apply Finsupp.sum_single_index
  exact zero_mul _

theorem reductionCoordinateLinear_purePower_multiple_zero {ι R : Type*}
    [Fintype ι] [DecidableEq ι] [CommRing R]
    (q : ℕ) (g : ι → MvPolynomial ι R) (hg : ∀ i, (g i).totalDegree < q)
    (b : ι → Fin q) (i : ι) (P : MvPolynomial ι R) :
    reductionCoordinateLinear q g hg b (P * (X i ^ q - g i)) = 0 := by
  classical
  rw [show P * (X i ^ q - g i) =
    ∑ a ∈ P.support, monomial a (P.coeff a) * (X i ^ q - g i) by
      conv_lhs => rw [P.as_sum, Finset.sum_mul]]
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro a ha
  rw [mul_sub,map_sub,sub_eq_zero]
  rw [X_pow_eq_monomial,monomial_mul_monomial,mul_one,reductionCoordinateLinear_monomial]
  rw [reductionCoordinates_replace q g hg _ i a (add_comm _ _) b]
  conv_rhs =>
    rw [(g i).as_sum,Finset.mul_sum,map_sum]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro u hu
  rw [monomial_mul_monomial,reductionCoordinateLinear_monomial,mul_assoc]

theorem reductionCoordinateLinear_ideal_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ℕ) (g : ι → MvPolynomial ι ℝ) (hg : ∀ i, (g i).totalDegree < q)
    (b : ι → Fin q) (P : MvPolynomial ι ℝ) (hP : P ∈ purePowerIdeal q g) :
    reductionCoordinateLinear q g hg b P = 0 := by
  rcases Ideal.mem_span_range_iff_exists_fun.mp hP with ⟨c,hc⟩
  rw [← hc,map_sum]
  exact Finset.sum_eq_zero (fun i _ => reductionCoordinateLinear_purePower_multiple_zero q g hg b i (c i))

theorem boundedMonomial_linearIndependent_purePowerQuotient {ι : Type*}
    [Fintype ι] [DecidableEq ι] (q : ℕ) (g : ι → MvPolynomial ι ℝ)
    (hg : ∀ i, (g i).totalDegree < q) :
    LinearIndependent ℝ (fun b : ι → Fin q =>
      Ideal.Quotient.mk (purePowerIdeal q g) (monomial (boundedMonomial q b) 1)) := by
  classical
  let I := purePowerIdeal q g
  let Q := Ideal.Quotient.mkₐ ℝ I
  rw [Fintype.linearIndependent_iff]
  intro w hw b
  let P := ∑ a : ι → Fin q, w a • (monomial (boundedMonomial q a) 1 : MvPolynomial ι ℝ)
  have hQ : Q P = 0 := by
    simpa only [P,Q,I,map_sum,map_smul,Ideal.Quotient.mkₐ_eq_mk] using hw
  have hP : P ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp hQ
  have h := reductionCoordinateLinear_ideal_zero q g hg b P hP
  have he : reductionCoordinateLinear q g hg b P = w b := by
    unfold P
    simp only [map_sum,map_smul,reductionCoordinateLinear_monomial,reductionCoordinates_bounded,
      smul_eq_mul,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
  exact he ▸ h

def purePowerBasis {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ℕ) (g : ι → MvPolynomial ι ℝ) (hg : ∀ i, (g i).totalDegree < q) :
    Module.Basis (ι → Fin q) ℝ (PurePowerQuotient q g) :=
  Module.Basis.mk (boundedMonomial_linearIndependent_purePowerQuotient q g hg)
    (boundedMonomial_span_purePowerQuotient q g hg).ge

theorem finrank_purePowerQuotient {ι : Type*} [Fintype ι] [DecidableEq ι]
    (q : ℕ) (g : ι → MvPolynomial ι ℝ) (hg : ∀ i, (g i).totalDegree < q) :
    Module.finrank ℝ (PurePowerQuotient q g) = q ^ Fintype.card ι := by
  classical
  simpa using Module.finrank_eq_card_basis (purePowerBasis q g hg)

end Vienna14
#print axioms Vienna14.finrank_purePowerQuotient

