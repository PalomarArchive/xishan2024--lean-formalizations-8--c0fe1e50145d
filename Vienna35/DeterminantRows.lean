module
public import Vienna35.DeterminantPerturbation
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import Mathlib.Algebra.Order.Antidiag.FinsuppEquiv

@[expose] public section
namespace Vienna35
noncomputable section
open MvPolynomial
open scoped BigOperators Classical

abbrev QuarticData (N : ℕ) := MvPolynomial (Fin N) ℤ
abbrev ValuePoly := Polynomial ℤ
abbrev SpatialPoly (N : ℕ) := MvPolynomial (Fin N) ValuePoly

def manuscriptRowDegree (N : ℕ) : ℕ := 2 * N + 1

def manuscriptRows (N : ℕ) : Finset (Fin N →₀ ℕ) :=
  Finset.univ.finsuppAntidiag (manuscriptRowDegree N)

theorem mem_manuscriptRows {N : ℕ} (a : Fin N →₀ ℕ) :
    a ∈ manuscriptRows N ↔ a.degree = manuscriptRowDegree N := by
  rw [manuscriptRows, Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]
  simp

theorem card_manuscriptRows (N : ℕ) (hN : 0 < N) :
    Fintype.card (manuscriptRows N) = (3*N).choose (N-1) := by
  rw [Fintype.card_coe, manuscriptRows, Finset.card_finsuppAntidiag_nat_eq_choose]
  simp only [Finset.card_univ, Fintype.card_fin, manuscriptRowDegree]
  rw [show N + (2 * N + 1) - 1 = 3*N by omega]
  exact Nat.choose_symm_of_eq_add (by omega)

def cubeSites {N : ℕ} (a : manuscriptRows N) : Finset (Fin N) :=
  Finset.univ.filter fun i => 3 ≤ a.val i

theorem cubeSites_nonempty {N : ℕ} (a : manuscriptRows N) : (cubeSites a).Nonempty := by
  have ha := (mem_manuscriptRows a.val).mp a.property
  rw [Finsupp.degree_eq_sum] at ha
  have he := exists_cube_in_degree a.val (by simpa [manuscriptRowDegree] using ha)
  obtain ⟨i, hi⟩ := he
  exact ⟨i, by simp [cubeSites, hi]⟩

def cubeIndex {N : ℕ} (a : manuscriptRows N) : Fin N :=
  (cubeSites a).min' (cubeSites_nonempty a)

theorem cubeIndex_ge_three {N : ℕ} (a : manuscriptRows N) :
    3 ≤ a.val (cubeIndex a) := by
  have h := Finset.min'_mem (cubeSites a) (cubeSites_nonempty a)
  simpa [cubeIndex, cubeSites] using h

def rowMultiplier {N : ℕ} (a : manuscriptRows N) : Fin N →₀ ℕ :=
  a.val - Finsupp.single (cubeIndex a) 3

theorem rowMultiplier_add_cube {N : ℕ} (a : manuscriptRows N) :
    rowMultiplier a + Finsupp.single (cubeIndex a) 3 = a.val := by
  apply tsub_add_cancel_of_le
  intro i
  by_cases hi : cubeIndex a = i
  · simpa [hi] using cubeIndex_ge_three a
  · simp [hi]

def radiusPoly (N : ℕ) : SpatialPoly N := ∑ i, X i ^ 2

def valueFactor (h C₀ : ℤ) : ValuePoly :=
  Polynomial.C (4*C₀) * (1 + Polynomial.C (h-1) * Polynomial.X)

/-- E_i with its diagonal t-cube term removed. -/
def stationarityBase {N : ℕ} (P : QuarticData N) (h C₀ : ℤ) (i : Fin N) : SpatialPoly N :=
  C (Polynomial.C h) * pderiv i (map Polynomial.C P) -
    C (valueFactor h C₀) * X i * radiusPoly N

def rowBase {N : ℕ} (P : QuarticData N) (h C₀ : ℤ) (a : manuscriptRows N) : SpatialPoly N :=
  monomial (rowMultiplier a) 1 * stationarityBase P h C₀ (cubeIndex a)

def baseCoefficientMatrix {N : ℕ} (P : QuarticData N) (h C₀ : ℤ) :
    Matrix (manuscriptRows N) (manuscriptRows N) ValuePoly :=
  fun a b => (rowBase P h C₀ a).coeff b.val

theorem rowCube_coefficient {N : ℕ} (a b : manuscriptRows N) (q : ValuePoly) :
    ((monomial (rowMultiplier a) 1 * (C q * X (cubeIndex a) ^ 3) : SpatialPoly N)).coeff b.val =
      if a = b then q else 0 := by
  classical
  rw [C_mul_X_pow_eq_monomial, monomial_mul_monomial, rowMultiplier_add_cube, one_mul,
    coeff_monomial]
  exact if_congr ⟨Subtype.ext, congrArg Subtype.val⟩ rfl rfl

/-- The exact matrix determinant J(t,z), with low term formed by the
coefficient rows of x^(α−3e_i) times the stationary cubic equation. -/
def manuscriptDeterminant {N : ℕ} (P : QuarticData N) (h C₀ : ℤ) : Polynomial ValuePoly :=
  perturbationDet (Polynomial.C (4*h)) (baseCoefficientMatrix P h C₀)

theorem manuscriptDeterminant_top {N : ℕ} (P : QuarticData N) (h C₀ : ℤ) (hN : 0 < N) :
    (manuscriptDeterminant P h C₀).coeff ((3*N).choose (N-1)) =
      Polynomial.C ((4*h)^((3*N).choose (N-1))) := by
  rw [← card_manuscriptRows N hN, manuscriptDeterminant, perturbationDet_top_coeff, map_pow]

theorem radiusPoly_homogeneous (N : ℕ) : (radiusPoly N).IsHomogeneous 2 :=
  IsHomogeneous.sum _ _ _ (fun i _ => isHomogeneous_X_pow i 2)

theorem stationarityBase_homogeneous {N : ℕ} (P : QuarticData N)
    (hP : P.IsHomogeneous 4) (h C₀ : ℤ) (i : Fin N) :
    (stationarityBase P h C₀ i).IsHomogeneous 3 := by
  apply IsHomogeneous.sub
  · exact ((hP.map Polynomial.C).pderiv (i := i)).C_mul _
  · exact ((isHomogeneous_C_mul_X _ i).mul (radiusPoly_homogeneous N))

theorem rowBase_homogeneous {N : ℕ} (P : QuarticData N)
    (hP : P.IsHomogeneous 4) (h C₀ : ℤ) (a : manuscriptRows N) :
    (rowBase P h C₀ a).IsHomogeneous (manuscriptRowDegree N) := by
  have hdeg : (rowMultiplier a).degree + 3 = manuscriptRowDegree N := by
    have he := congrArg (fun v : Fin N →₀ ℕ => v.degree) (rowMultiplier_add_cube a)
    simpa only [Finsupp.degree_single, map_add, (mem_manuscriptRows a.val).mp a.property] using he
  rw [← hdeg]
  exact (isHomogeneous_monomial _ rfl).mul (stationarityBase_homogeneous P hP h C₀ _)

def monomialValue {N : ℕ} (x : Fin N → ℝ) (a : Fin N →₀ ℕ) : ℝ :=
  a.prod fun i e => x i ^ e

theorem eval₂_homogeneous_rows {N : ℕ} (p : SpatialPoly N)
    (hp : p.IsHomogeneous (manuscriptRowDegree N)) (φ : ValuePoly →+* ℝ) (x : Fin N → ℝ) :
    p.eval₂ φ x = ∑ a : manuscriptRows N, φ (p.coeff a.val) * monomialValue x a.val := by
  conv_lhs => rw [p.as_sum]
  simp only [eval₂_sum, eval₂_monomial, monomialValue]
  have hsub : p.support ⊆ manuscriptRows N := fun a ha =>
    (mem_manuscriptRows a).mpr (by
      rw [Finsupp.degree_eq_weight_one]
      exact hp (mem_support_iff.mp ha))
  rw [Finset.sum_subset hsub]
  · exact (Finset.sum_attach (manuscriptRows N) _).symm
  · intro a _ ha
    simp [notMem_support_iff.mp ha]

theorem monomialValue_add_cube {N : ℕ} (x : Fin N → ℝ) (a : manuscriptRows N) :
    monomialValue x a.val = monomialValue x (rowMultiplier a) * x (cubeIndex a) ^ 3 := by
  conv_lhs => rw [← rowMultiplier_add_cube a]
  simp only [monomialValue]
  rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun i m n => pow_add (x i) m n),
    Finsupp.prod_single_index (h := fun i (e : ℕ) => x i ^ e)
      (a := cubeIndex a) (b := 3) (pow_zero _)]

theorem monomialVector_ne_zero {N : ℕ} (x : Fin N → ℝ) (hx : ∃ i, x i ≠ 0) :
    (fun a : manuscriptRows N => monomialValue x a.val) ≠ 0 := by
  obtain ⟨i, hi⟩ := hx
  let a : manuscriptRows N := ⟨Finsupp.single i (manuscriptRowDegree N),
    (mem_manuscriptRows _).mpr (Finsupp.degree_single _ _)⟩
  intro h
  have he := congrFun h a
  have hv : x i ^ manuscriptRowDegree N = 0 := by
    simpa [monomialValue, a, Finsupp.prod_single_index] using he
  exact (pow_ne_zero _ hi) hv

/-- If the manuscript stationary cubic equations hold, the evaluations
of degree-(2N+1) monomials form the determinant's nonzero kernel vector. -/
theorem manuscriptDeterminant_eval_zero {N : ℕ} (P : QuarticData N)
    (hP : P.IsHomogeneous 4) (h C₀ : ℤ) (t z : ℝ) (x : Fin N → ℝ)
    (hx : ∃ i, x i ≠ 0)
    (hE : ∀ i, (stationarityBase P h C₀ i).eval₂
        (Polynomial.eval₂RingHom (Int.castRingHom ℝ) z) x +
        (4 * (h : ℝ)) * t * x i ^ 3 = 0) :
    (manuscriptDeterminant P h C₀).eval₂
      (Polynomial.eval₂RingHom (Int.castRingHom ℝ) z) t = 0 := by
  let φ := Polynomial.eval₂RingHom (Int.castRingHom ℝ) z
  let w (a : manuscriptRows N) := monomialValue x a.val
  apply eval_perturbationDet_eq_zero _ _ φ t w (monomialVector_ne_zero x hx)
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  funext a
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
    Matrix.mulVec, dotProduct, Matrix.map_apply, baseCoefficientMatrix, w]
  rw [← eval₂_homogeneous_rows _ (rowBase_homogeneous P hP h C₀ a) φ x]
  rw [rowBase, eval₂_mul, eval₂_monomial, map_one, one_mul]
  change t * (φ (Polynomial.C (4*h)) * monomialValue x a.val) +
    monomialValue x (rowMultiplier a) * (stationarityBase P h C₀ (cubeIndex a)).eval₂ φ x = 0
  have hφ : φ (Polynomial.C (4*h)) = 4 * (h : ℝ) := by
    change (Polynomial.C (4*h)).eval₂ (Int.castRingHom ℝ) z = _
    rw [Polynomial.eval₂_C]
    rw [map_mul]
    norm_num
  rw [hφ, monomialValue_add_cube]
  linear_combination monomialValue x (rowMultiplier a) * hE (cubeIndex a)

#print axioms Vienna35.manuscriptDeterminant_eval_zero
#print axioms Vienna35.manuscriptDeterminant_top
#print axioms Vienna35.rowCube_coefficient
end
end Vienna35
