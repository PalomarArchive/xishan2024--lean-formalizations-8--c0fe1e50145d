module
public import Vienna14.ExecutableGammaTable
@[expose] public section
namespace Vienna14
open Polynomial MvPolynomial
open scoped BigOperators

theorem gammaOuterRepack_monomial {κ : Type*} (u : κ →₀ ℕ) (p : ℚ[X]) :
    gammaOuterRepack κ (MvPolynomial.monomial u p) =
      p.map MvPolynomial.C * Polynomial.C (MvPolynomial.monomial u (1 : ℚ)) := by
  rw [gammaOuterRepack, MvPolynomial.eval₂Hom_monomial]
  simp only [Polynomial.coe_mapRingHom, MvPolynomial.monic_monomial_eq, Finsupp.prod,
    map_prod,map_pow]

theorem gammaOuterRepack_coeff_row {κ : Type*} (u : κ →₀ ℕ) (p : ℚ[X]) (j : ℕ) :
    (gammaOuterRepack κ (MvPolynomial.monomial u p)).coeff j = MvPolynomial.monomial u (p.coeff j) := by
  rw [gammaOuterRepack_monomial,Polynomial.coeff_mul_C,Polynomial.coeff_map]
  rw [MvPolynomial.C_mul_monomial, mul_one]

theorem gammaOuterRepack_table_coeff {κ : Type*} (t : RatMvTable κ) (j : ℕ) :
    (gammaOuterRepack κ (gammaTableValue t)).coeff j =
      ∑ u ∈ t.support, MvPolynomial.monomial u ((t.coeff u).coeff j) := by
  simp [gammaTableValue,Polynomial.finsetSum_coeff,gammaOuterRepack_coeff_row]

def gammaCoefficientTable {κ : Type*} [DecidableEq κ] (t : RatMvTable κ) (j : ℕ) : RatMvTable κ :=
  normalizeRatMv t.support (fun u => ratPolyConst ((t.coeff u).coeff j))

theorem gammaCoefficientTable_agrees {κ : Type*} [DecidableEq κ]
    (t : RatMvTable κ) (j : ℕ) :
    (gammaCoefficientTable t j).Agrees
      (MvPolynomial.map Polynomial.C ((gammaOuterRepack κ (gammaTableValue t)).coeff j)) := by
  rw [gammaOuterRepack_table_coeff,map_sum]
  simp only [MvPolynomial.map_monomial]
  apply normalizeRatMv_agrees
  · intro u hu
    by_contra h
    exact MvPolynomial.mem_support_iff.mp hu (by simp [h,MvPolynomial.coeff_monomial])
  · intro u hu
    simp [hu,ratPolyConst_eq,MvPolynomial.coeff_monomial]

def gammaCoefficientDegreeBound {κ : Type*} (t : RatMvTable κ) : ℕ :=
  t.support.sup (fun u => (t.coeff u).natDegree)

theorem gammaCoefficientDegreeBound_le {κ : Type*} (t : RatMvTable κ) :
    (gammaOuterRepack κ (gammaTableValue t)).natDegree ≤ gammaCoefficientDegreeBound t := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro j hj
  rw [gammaOuterRepack_table_coeff]
  apply Finset.sum_eq_zero
  intro u hu
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt
      ((Finset.le_sup (f := fun u => (t.coeff u).natDegree) hu).trans_lt hj),MvPolynomial.monomial_zero]

def gammaCoefficientPresent {κ : Type*} [DecidableEq κ] (t : RatMvTable κ) (j : ℕ) : Bool :=
  decide ((gammaCoefficientTable t j).support ≠ ∅)

theorem gammaCoefficientPresent_iff {κ : Type*} [DecidableEq κ] (t : RatMvTable κ) (j : ℕ) :
    gammaCoefficientPresent t j = true ↔ (gammaOuterRepack κ (gammaTableValue t)).coeff j ≠ 0 := by
  rw [gammaCoefficientPresent,decide_eq_true_eq,(gammaCoefficientTable_agrees t j).1]
  simp only [ne_eq,MvPolynomial.support_eq_empty]
  exact ⟨fun hn hz => hn (by rw [hz,map_zero]), fun hn hz =>
    hn ((MvPolynomial.map_injective _ Polynomial.C_injective) (by simpa using hz))⟩

def gammaExactDegree {κ : Type*} [DecidableEq κ] (t : RatMvTable κ) : ℕ :=
  ((Finset.range (gammaCoefficientDegreeBound t + 1)).filter
    (fun j => gammaCoefficientPresent t j = true)).sup id

theorem gammaExactDegree_eq {κ : Type*} [DecidableEq κ] (t : RatMvTable κ) :
    gammaExactDegree t = (gammaOuterRepack κ (gammaTableValue t)).natDegree := by
  let p := gammaOuterRepack κ (gammaTableValue t)
  apply le_antisymm
  · apply Finset.sup_le
    intro j hj
    exact Polynomial.le_natDegree_of_ne_zero ((gammaCoefficientPresent_iff t j).mp (Finset.mem_filter.mp hj).2)
  · by_cases hp : p = 0
    · simp [p] at hp
      simp [hp]
    · apply Finset.le_sup (f := id)
      apply Finset.mem_filter.mpr
      exact ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (gammaCoefficientDegreeBound_le t)),
        (gammaCoefficientPresent_iff t p.natDegree).mpr (by rw [Polynomial.coeff_natDegree]; exact Polynomial.leadingCoeff_ne_zero.mpr hp)⟩

/-- Exact sparse rational leading coefficient of Γ in the penalty variable. -/
def executableGammaLeading (n k e : ℕ) : RatMvTable (ErrorCoord n e) :=
  let t := executableGammaTable n k e
  gammaCoefficientTable t (gammaExactDegree t)

theorem executableGammaLeading_agrees (n k e : ℕ) :
    (executableGammaLeading n k e).Agrees
      (MvPolynomial.map Polynomial.C (rationalDecisionGamma n k e).leadingCoeff) := by
  change (gammaCoefficientTable (executableGammaTable n k e) (gammaExactDegree (executableGammaTable n k e))).Agrees _
  rw [← executableGammaTable_exact, ← Polynomial.coeff_natDegree, ← gammaExactDegree_eq]
  exact gammaCoefficientTable_agrees _ _

#print axioms executableGammaLeading_agrees
end Vienna14
