module
public import Vienna35.MultivariateHeight

@[expose] public section
namespace Vienna35
noncomputable section
open MvPolynomial
open scoped BigOperators Classical

abbrev valueNorm := polynomialCoeffSeminorm integerAbsSeminorm
abbrev timeNorm := polynomialCoeffSeminorm valueNorm

theorem valueNorm_C (a : ℤ) : valueNorm (Polynomial.C a) = |(a : ℝ)| :=
  Polynomial.sum_C_index (map_zero integerAbsSeminorm)

theorem valueNorm_X : valueNorm (Polynomial.X : ValuePoly) = 1 := by
  change coeffL1 integerAbsSeminorm (Polynomial.monomial 1 1) = 1
  exact (coeffL1_monomial integerAbsSeminorm 1 1).trans (by change |((1 : ℤ) : ℝ)| = 1; norm_num)

theorem timeNorm_C (a : ValuePoly) : timeNorm (Polynomial.C a) = valueNorm a :=
  Polynomial.sum_C_index (map_zero valueNorm)

theorem timeNorm_X : timeNorm (Polynomial.X : Polynomial ValuePoly) = 1 := by
  change coeffL1 valueNorm (Polynomial.monomial 1 1) = 1
  refine (coeffL1_monomial valueNorm 1 1).trans ?_
  rw [← Polynomial.C_1, valueNorm_C]
  norm_num

theorem mvL1_map_value_C {Y : Type*} (P : MvPolynomial Y ℤ) :
    mvL1 valueNorm (map Polynomial.C P) = mvL1 integerAbsSeminorm P := by
  rw [mvL1_eq_sum_of_subset valueNorm _ P.support (support_map_subset _ _)]
  simp only [coeff_map, valueNorm_C, mvL1]
  rfl

theorem valueFactor_height (h C₀ : ℤ) (hh : 1 ≤ h) (hC : 0 ≤ C₀) :
    valueNorm (valueFactor h C₀) ≤ 4 * (C₀ : ℝ) * (h : ℝ) := by
  have hhr : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hCr : (0 : ℝ) ≤ C₀ := by exact_mod_cast hC
  have h1 : valueNorm (1 : ValuePoly) = 1 := by
    rw [← Polynomial.C_1, valueNorm_C]
    norm_num
  have hIn : valueNorm (1 + Polynomial.C (h-1) * Polynomial.X) ≤ (h : ℝ) := by
    calc
      _ ≤ valueNorm 1 + valueNorm (Polynomial.C (h-1) * Polynomial.X) := map_add_le_add _ _ _
      _ ≤ valueNorm 1 + valueNorm (Polynomial.C (h-1)) * valueNorm Polynomial.X :=
        add_le_add_right (map_mul_le_mul valueNorm _ _) _
      _ = _ := by rw [h1, valueNorm_C, valueNorm_X]; push_cast; rw [abs_of_nonneg (by linarith)]; ring
  unfold valueFactor
  exact (map_mul_le_mul valueNorm _ _).trans (by
    rw [valueNorm_C]
    push_cast
    rw [abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left hIn (by positivity))

theorem radius_height (N : ℕ) : mvL1 valueNorm (radiusPoly N) ≤ (N : ℝ) := by
  unfold radiusPoly
  refine (mvL1_sum_le valueNorm _ _).trans ?_
  have hh (i : Fin N) : mvL1 valueNorm ((X i : SpatialPoly N)^2) = 1 := by
    rw [X_pow_eq_monomial, mvL1_monomial, ← Polynomial.C_1, valueNorm_C]
    norm_num
  simp [hh]

theorem stationarityBase_height {N : ℕ} (P : QuarticData N) (hP : P.IsHomogeneous 4)
    (h C₀ : ℤ) (hh : 1 ≤ h) (hC : 0 ≤ C₀) (i : Fin N) (K : ℝ)
    (hK : mvL1 integerAbsSeminorm P ≤ K) :
    mvL1 valueNorm (stationarityBase P h C₀ i) ≤
      4 * (h : ℝ) * (K + (C₀ : ℝ) * N) := by
  have hhr : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hCr : (0 : ℝ) ≤ C₀ := by exact_mod_cast hC
  have hn (n : ℕ) : valueNorm (n : ValuePoly) ≤ n := by
    rw [← Polynomial.C_eq_natCast, valueNorm_C]
    push_cast
    exact (abs_of_nonneg (by positivity)).le
  have hD : mvL1 valueNorm (pderiv i (map Polynomial.C P)) ≤ 4*K := by
    refine (mvL1_pderiv_le valueNorm hn _ 4 (hP.map Polynomial.C) i).trans ?_
    rw [mvL1_map_value_C]
    exact mul_le_mul_of_nonneg_left hK (by norm_num)
  have hterm : mvL1 valueNorm (C (Polynomial.C h) * pderiv i (map Polynomial.C P)) ≤
      (h : ℝ) * (4*K) := by
    refine (mvL1_mul_le valueNorm _ _).trans ?_
    rw [show C (Polynomial.C h) = (monomial 0 (Polynomial.C h) : SpatialPoly N) from rfl,
      mvL1_monomial, valueNorm_C, abs_of_nonneg (by linarith)]
    exact mul_le_mul_of_nonneg_left hD (by linarith)
  have hrad : mvL1 valueNorm (C (valueFactor h C₀) * X i * radiusPoly N) ≤
      (4 * (C₀ : ℝ) * (h : ℝ)) * N := by
    refine (mvL1_mul_le valueNorm _ _).trans ?_
    have hh' : mvL1 valueNorm (C (valueFactor h C₀) * X i : SpatialPoly N) ≤
        4 * (C₀ : ℝ) * (h : ℝ) := by
      refine (mvL1_mul_le valueNorm _ _).trans ?_
      rw [show C (valueFactor h C₀) = (monomial 0 (valueFactor h C₀) : SpatialPoly N) from rfl,
        show (X i : SpatialPoly N) = monomial (Finsupp.single i 1) 1 from rfl,
        mvL1_monomial, mvL1_monomial, ← Polynomial.C_1, valueNorm_C]
      simpa using valueFactor_height h C₀ hh hC
    exact mul_le_mul hh' (radius_height N) (Finset.sum_nonneg fun _ _ => apply_nonneg _ _)
      (by positivity)
  unfold stationarityBase
  rw [sub_eq_add_neg]
  refine (mvL1_add_le valueNorm _ _).trans ?_
  rw [mvL1_neg]
  exact (add_le_add hterm hrad).trans_eq (by ring)

theorem rowBase_height_eq_sum {N : ℕ} (P : QuarticData N) (hP : P.IsHomogeneous 4)
    (h C₀ : ℤ) (a : manuscriptRows N) :
    (∑ b : manuscriptRows N, valueNorm (baseCoefficientMatrix P h C₀ a b)) =
      mvL1 valueNorm (rowBase P h C₀ a) := by
  have hs : (rowBase P h C₀ a).support ⊆ manuscriptRows N := by
    intro b hb
    apply (mem_manuscriptRows b).mpr
    rw [Finsupp.degree_eq_weight_one]
    exact (rowBase_homogeneous P hP h C₀ a) (mem_support_iff.mp hb)
  rw [mvL1_eq_sum_of_subset valueNorm _ _ hs]
  classical
  exact Finset.sum_attach (manuscriptRows N) (fun b => valueNorm ((rowBase P h C₀ a).coeff b))

def determinantRowCap (N : ℕ) (h C₀ : ℤ) (K : ℝ) : ℝ :=
  4 * (h : ℝ) * (K + 1 + (C₀ : ℝ) * N)

theorem manuscriptDeterminant_height {N : ℕ} (P : QuarticData N)
    (hP : P.IsHomogeneous 4) (h C₀ : ℤ) (hh : 1 ≤ h) (hC : 0 ≤ C₀) (K : ℝ)
    (hK : mvL1 integerAbsSeminorm P ≤ K) :
    timeNorm (manuscriptDeterminant P h C₀) ≤
      determinantRowCap N h C₀ K ^ Fintype.card (manuscriptRows N) := by
  let q : ValuePoly := Polynomial.C (4*h)
  let B := baseCoefficientMatrix P h C₀
  let M : Matrix (manuscriptRows N) (manuscriptRows N) (Polynomial ValuePoly) :=
    (Polynomial.X : Polynomial ValuePoly) • (q • (1 : Matrix (manuscriptRows N) (manuscriptRows N) ValuePoly)).map Polynomial.C + B.map Polynomial.C
  have hhr : (1 : ℝ) ≤ h := by exact_mod_cast hh
  have hv1 : valueNorm (1 : ValuePoly) = 1 := by rw [← Polynomial.C_1, valueNorm_C]; norm_num
  have ht1 : timeNorm (1 : Polynomial ValuePoly) = 1 := by rw [← Polynomial.C_1, timeNorm_C, hv1]
  have hbase (a : manuscriptRows N) :
      (∑ b : manuscriptRows N, valueNorm (B a b)) ≤ 4 * (h : ℝ) * (K + (C₀ : ℝ) * N) := by
    rw [rowBase_height_eq_sum P hP h C₀ a, rowBase]
    exact (mvL1_monomial_shift valueNorm _ _ hv1.le).trans
      (stationarityBase_height P hP h C₀ hh hC (cubeIndex a) K hK)
  have hrow (a : manuscriptRows N) :
      (∑ b : manuscriptRows N, timeNorm (M a b)) ≤ determinantRowCap N h C₀ K := by
    have hterm (b : manuscriptRows N) :
        timeNorm (M a b) ≤ (if a = b then 4 * (h : ℝ) else 0) + valueNorm (B a b) := by
      by_cases hab : a = b
      · have he : M a b = Polynomial.X * Polynomial.C q + Polynomial.C (B a b) := by
          simp [M, hab, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
        rw [he, if_pos hab]
        refine (map_add_le_add timeNorm _ _).trans ?_
        rw [timeNorm_C]
        refine add_le_add_left ((map_mul_le_mul timeNorm _ _).trans ?_) _
        rw [timeNorm_X, timeNorm_C, one_mul]
        change valueNorm (Polynomial.C (4*h)) ≤ _
        rw [valueNorm_C]
        push_cast
        exact (abs_of_nonneg (by positivity)).le
      · have he : M a b = Polynomial.C (B a b) := by
          simp [M, hab, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.one_apply, smul_eq_mul]
        rw [he, timeNorm_C, if_neg hab, zero_add]
    calc
      _ ≤ ∑ b, ((if a = b then 4 * (h : ℝ) else 0) + valueNorm (B a b)) :=
        Finset.sum_le_sum (fun b _ => hterm b)
      _ = 4 * (h : ℝ) + ∑ b, valueNorm (B a b) := by
        rw [Finset.sum_add_distrib]
        simp
      _ ≤ _ := (add_le_add_right (hbase a) _).trans_eq (by unfold determinantRowCap; ring)
  change timeNorm M.det ≤ _
  rw [← Matrix.det_transpose]
  exact ringSeminorm_det_le_of_column_cap timeNorm ht1.le M.transpose _ (by simpa using hrow)

/-- The low nonvanishing coefficient used for the t→0 argument has no
larger coefficient mass than the full bivariate determinant. -/
theorem manuscriptTrailingCoeff_height {N : ℕ} (P : QuarticData N)
    (hP : P.IsHomogeneous 4) (h C₀ : ℤ) (hh : 1 ≤ h) (hC : 0 ≤ C₀) (K : ℝ)
    (hK : mvL1 integerAbsSeminorm P ≤ K) :
    coefficientMass (manuscriptDeterminant P h C₀).trailingCoeff ≤
      determinantRowCap N h C₀ K ^ Fintype.card (manuscriptRows N) := by
  rw [← integerCoeffSeminorm_eq_mass, Polynomial.trailingCoeff]
  exact (coefficient_seminorm_le _ _).trans (manuscriptDeterminant_height P hP h C₀ hh hC K hK)

#print axioms Vienna35.manuscriptTrailingCoeff_height
#print axioms Vienna35.stationarityBase_height
end
end Vienna35
