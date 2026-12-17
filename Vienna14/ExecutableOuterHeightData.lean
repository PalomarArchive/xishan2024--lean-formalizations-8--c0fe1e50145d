module
public import Vienna14.ExecutableOuterSpecialization
@[expose] public section
namespace Vienna14
open Polynomial

theorem polynomialInnerToOuter_monomial_rat (i : ℕ) (c : ℚ) :
    polynomialInnerToOuter (Polynomial.monomial i c) =
      Polynomial.monomial i (Polynomial.C c) := by
  simp [← Polynomial.C_mul_X_pow_eq_monomial,polynomialInnerToOuter,Polynomial.eval₂RingHom]

theorem swapPolynomial_monomial_monomial_rat (i j : ℕ) (c : ℚ) :
    swapPolynomial (Polynomial.monomial i (Polynomial.monomial j c)) =
      Polynomial.monomial j (Polynomial.monomial i c) := by
  have hC (x : ℚ[X]) : swapPolynomial (Polynomial.C x) = polynomialInnerToOuter x := by
    simp [swapPolynomial,Polynomial.eval₂RingHom]
  have hX : (swapPolynomial (R := ℚ)) Polynomial.X = Polynomial.C Polynomial.X := by
    simp [swapPolynomial,Polynomial.eval₂RingHom]
  rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul,map_pow,hC,hX,
    polynomialInnerToOuter_monomial_rat,← map_pow,Polynomial.monomial_mul_C,
    Polynomial.C_mul_X_pow_eq_monomial]

theorem swapPolynomial_double_coeff_rat (P : ℚ[X][X]) (i j : ℕ) :
    ((swapPolynomial P).coeff i).coeff j = (P.coeff j).coeff i := by
  induction P using Polynomial.induction_on' with
  | add P Q hp hq => simp [map_add,Polynomial.coeff_add,hp,hq]
  | monomial k a =>
    induction a using Polynomial.induction_on' with
    | add a b ha hb =>
      simp [map_add,Polynomial.coeff_add,ha,hb]
    | monomial l c =>
      rw [swapPolynomial_monomial_monomial_rat]
      simp only [Polynomial.coeff_monomial]
      by_cases hk : k=j <;> by_cases hl : l=i <;> simp [Polynomial.coeff_monomial,hk,hl]

def executableBiInnerDegree (P : RatBiTable) : ℕ :=
  (Finset.range P.count).sup fun i => (P.raw i).natDegree

theorem executableBiInnerDegree_eq (P : RatBiTable) :
    executableBiInnerDegree P = (swapPolynomial P.decode).natDegree := by
  apply le_antisymm
  · apply Finset.sup_le
    intro i hi
    have hi' := Finset.mem_range.mp hi
    by_cases h : P.raw i = 0
    · simp [h]
    apply Polynomial.le_natDegree_of_ne_zero
    intro hz
    have hc := congrArg (fun p : ℚ[X] => p.coeff i) hz
    simp only [Polynomial.coeff_zero,swapPolynomial_double_coeff_rat,
      RatBiTable.decode_coeff,RatBiTable.coeff,ite_eq_left hi'] at hc
    exact (Polynomial.leadingCoeff_ne_zero.mpr h) hc
  · apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
    intro r hr
    ext i
    rw [Polynomial.coeff_zero,swapPolynomial_double_coeff_rat,RatBiTable.decode_coeff]
    unfold RatBiTable.coeff
    split
    · rename_i hi
      apply Polynomial.coeff_eq_zero_of_natDegree_lt
      exact (Finset.le_sup (f := fun j => (P.raw j).natDegree) (Finset.mem_range.mpr hi)).trans_lt hr
    · simp

def executableBiSwapLeading (P : RatBiTable) : ℚ[X] :=
  rationalCoeffTrunc P.count (fun i => (P.raw i).coeff (executableBiInnerDegree P))

theorem executableBiSwapLeading_eq (P : RatBiTable) :
    executableBiSwapLeading P = (swapPolynomial P.decode).leadingCoeff := by
  ext i
  rw [executableBiSwapLeading,rationalCoeffTrunc_coeff,Polynomial.leadingCoeff,
    swapPolynomial_double_coeff_rat,RatBiTable.decode_coeff,← executableBiInnerDegree_eq]
  by_cases hi : i < P.count <;> simp [RatBiTable.coeff,hi]

def integerCoeffTrunc (n : ℕ) (f : ℕ → ℤ) : ℤ[X] :=
  ⟨⟨{
    support := (Finset.range n).filter (fun i => f i ≠ 0)
    toFun := fun i => if i < n then f i else 0
    mem_support_toFun := fun i => by by_cases h : i<n <;> simp [h]
  }⟩⟩

theorem integerCoeffTrunc_coeff (n i : ℕ) (f : ℕ → ℤ) :
    (integerCoeffTrunc n f).coeff i = if i<n then f i else 0 := rfl

def executableClearPolynomial (p : ℚ[X]) : ℤ[X] :=
  integerCoeffTrunc (p.natDegree+1) fun i =>
    if hi : i < p.natDegree+1 then
      clearCoordinateDenominators (fun j : Fin (p.natDegree+1) => p.coeff j.val) ⟨i,hi⟩
    else 0

theorem executableClearPolynomial_eq (p : ℚ[X]) :
    executableClearPolynomial p = integerClearedPolynomial p := by
  classical
  ext i
  rw [executableClearPolynomial,integerCoeffTrunc_coeff,integerClearedPolynomial,
    Polynomial.finsetSum_coeff]
  by_cases hi : i < p.natDegree+1
  · let j : Fin (p.natDegree+1) := ⟨i,hi⟩
    rw [ite_eq_left hi,dite_eq_left hi,Finset.sum_eq_single j]
    · simp [j]
    · intro l _ hlj
      have hl : l.val ≠ i := fun h => hlj (Fin.ext h)
      simp [Polynomial.coeff_monomial,hl]
    · simp
  · rw [ite_eq_right hi]
    symm
    apply Finset.sum_eq_zero
    intro j _
    have hj : j.val ≠ i := fun h => hi (h ▸ j.isLt)
    simp [Polynomial.coeff_monomial,hj]

def executableOuterHeightData {M : ℕ} (H : RatMvTable (Fin M))
    (d : ℕ) (hg : ∀ i, (executableSymbolicOuterRelation H d i).Bounded (d-1)) :
    ℤ[X] × ℕ :=
  let p := executableBiSwapLeading (executableOuterCharpolyTable H H d hg)
  (executableClearPolynomial p, polynomialDenominator p)

theorem executableOuterHeightData_spec {M : ℕ} {H : RatMvTable (Fin M)}
    {P : MvPolynomial (Fin M) ℚ}
    (hH : H.Agrees (MvPolynomial.map Polynomial.C P)) (d : ℕ) (hd : P.totalDegree < d-1)
    (hg : ∀ i, (executableSymbolicOuterRelation H d i).Bounded (d-1))
    (hr : (MvPolynomial.map (Rat.castHom ℝ) P).totalDegree < d-1) :
    let T := executableOuterHeightData H d hg
    T.1 ≠ 0 ∧ 0 < T.2 ∧
      T.1.map (Int.castRingHom ℝ) = Polynomial.C (T.2:ℝ) *
        (outerHeightPolynomial (MvPolynomial.map (Rat.castHom ℝ) P) d hr).leadingCoeff := by
  let p := executableBiSwapLeading (executableOuterCharpolyTable H H d hg)
  have hp : p = (ratOuterHeightPolynomial P d hd).leadingCoeff := by
    unfold p
    rw [executableBiSwapLeading_eq,executableOuterHeight_from_table hH d hd]
  let f := Rat.castHom ℝ
  let F := Polynomial.mapRingHom f
  have hlead : p.map f =
      (outerHeightPolynomial (MvPolynomial.map f P) d hr).leadingCoeff := by
    rw [hp,← ratOuterHeightPolynomial_cast P d hd hr,
      Polynomial.leadingCoeff_map_of_injective (Polynomial.map_injective f f.injective)]
    rfl
  have hpos : 0 < polynomialDenominator p := coordinatesDenominator_pos _
  have hcert : (executableClearPolynomial p).map (Int.castRingHom ℝ) =
      Polynomial.C (polynomialDenominator p:ℝ) *
        (outerHeightPolynomial (MvPolynomial.map f P) d hr).leadingCoeff := by
    rw [executableClearPolynomial_eq,integerClearedPolynomial_cast,hlead]
  refine ⟨?_,hpos,hcert⟩
  intro hz
  change executableClearPolynomial p = 0 at hz
  rw [hz,Polynomial.map_zero] at hcert
  have hden : (polynomialDenominator p:ℝ) ≠ 0 := by exact_mod_cast hpos.ne'
  have hnz := Polynomial.leadingCoeff_ne_zero.mpr
    (outerHeightPolynomial_ne_zero (MvPolynomial.map f P) d hr)
  exact (mul_ne_zero (Polynomial.C_ne_zero.mpr hden) hnz) hcert.symm

#print axioms executableOuterHeightData_spec
end Vienna14
