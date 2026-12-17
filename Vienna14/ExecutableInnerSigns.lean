module
public import Vienna14.ExecutableBiPolynomial
public import Vienna14.RationalInnerDecision
import all Vienna14.RationalInnerDecision
@[expose] public section
namespace Vienna14
open Polynomial Matrix

/-- Executable determinant over the coefficient-table bivariate ring,
using exact Laplace expansion and the verified executable operations. -/
def ratBiTableDet : (n : ℕ) → (Fin n → Fin n → RatBiTable) → RatBiTable
  | 0, _ => ratBiTableConst (ratPolyConst 1)
  | n+1, A => ratBiTableSum (List.ofFn (fun j : Fin (n+1) =>
      let term := ratBiTableMul (A 0 j) (ratBiTableDet n (fun r c => A r.succ (j.succAbove c)))
      if j.val % 2 = 0 then term else ratBiTableNeg term))

theorem ratBiTableDet_decode (n : ℕ) (A : Fin n → Fin n → RatBiTable) :
    (ratBiTableDet n A).decode = (Matrix.of (fun i j => (A i j).decode)).det := by
  induction n with
  | zero =>
    rw [Matrix.det_fin_zero]
    change (ratBiTableConst (ratPolyConst 1)).decode = _
    simp
  | succ n ih =>
    rw [Matrix.det_succ_row_zero]
    simp only [ratBiTableDet,ratBiTableSum_decode,List.map_ofFn,List.sum_ofFn]
    apply Finset.sum_congr rfl
    intro j _
    have h (f : RatBiTable) : (if j.val % 2 = 0 then f else ratBiTableNeg f).decode =
        (-1 : ℚ[X][X])^j.val * f.decode := by
      rcases Nat.even_or_odd j.val with he|ho
      · have he' : j.val % 2 = 0 := Nat.even_iff.mp he
        rw [ite_eq_left he',he.neg_one_pow (α := Polynomial (Polynomial ℚ)),one_mul]
      · have ho' : ¬ j.val % 2 = 0 := by have := Nat.odd_iff.mp ho; omega
        rw [ite_eq_right ho',ho.neg_one_pow (α := Polynomial (Polynomial ℚ)),ratBiTableNeg_decode,neg_one_mul]
    simp only [Function.comp_apply]
    rw [h,ratBiTableMul_decode,ih]
    rw [mul_assoc]
    rfl

def ratBiTableCharpoly (n : ℕ) (A : Fin n → Fin n → ℚ[X]) : RatBiTable :=
  ratBiTableDet n (fun i j =>
    let C := ratBiTableNeg (ratBiTableConst (A i j))
    if i=j then ratBiTableAdd ratBiTableX C else C)

theorem ratBiTableCharpoly_decode (n : ℕ) (A : Fin n → Fin n → ℚ[X]) :
    (ratBiTableCharpoly n A).decode = (Matrix.of A).charpoly := by
  unfold ratBiTableCharpoly Matrix.charpoly
  rw [ratBiTableDet_decode]
  congr 1
  ext i j
  by_cases h : i=j
  · subst j
    simp [Matrix.charmatrix_apply_eq,sub_eq_add_neg]
  · simp [h,Matrix.charmatrix_apply_ne]

def executableCharpolyVariations (n : ℕ) (A : Fin n → Fin n → ℚ[X]) : ℕ :=
  let C := ratBiTableCharpoly n A
  List.signVariations ((List.range (n+1)).reverse.map (fun i => (C.coeff i).leadingCoeff))

theorem executableCharpolyVariations_eq (n : ℕ) (A : Matrix (Fin n) (Fin n) ℚ[X]) :
    executableCharpolyVariations n A = rationalLeadingCharpolyVariations A := by
  unfold executableCharpolyVariations rationalLeadingCharpolyVariations
  simp only [Fintype.card_fin,← RatBiTable.decode_coeff]
  rw [ratBiTableCharpoly_decode n A]
  rfl

def executableTraceSignature (n : ℕ) (A : Fin n → Fin n → ℚ[X]) : ℤ :=
  (executableCharpolyVariations n A : ℤ) - (executableCharpolyVariations n
    (fun i j => ratPolyNeg (A i j)) : ℤ)

theorem executableTraceSignature_eq (n : ℕ) (A : Matrix (Fin n) (Fin n) ℚ[X]) :
    executableTraceSignature n A = rationalLeadingCoefficientSignature A := by
  change (executableCharpolyVariations n A : ℤ) - (executableCharpolyVariations n
    (Matrix.of (fun i j => ratPolyNeg (A i j))) : ℤ) = _
  rw [executableCharpolyVariations_eq,executableCharpolyVariations_eq]
  unfold rationalLeadingCoefficientSignature
  have h : Matrix.of (fun i j => ratPolyNeg (A i j)) = -A := by ext i j; simp
  rw [h]

/-- Exact binary coefficient criterion for two rational symbolic trace
matrices once their finite entry tables have been generated. -/
def executableTracePositive (n : ℕ) (T₂ T₁ : Fin n → Fin n → ℚ[X]) : Bool :=
  decide (0 < executableTraceSignature n T₂ + executableTraceSignature n T₁)

theorem executableTracePositive_iff (n : ℕ) (T₂ T₁ : Matrix (Fin n) (Fin n) ℚ[X]) :
    executableTracePositive n T₂ T₁ = true ↔
      0 < rationalLeadingCoefficientSignature T₂ + rationalLeadingCoefficientSignature T₁ := by
  unfold executableTracePositive
  rw [decide_eq_true_eq,executableTraceSignature_eq,executableTraceSignature_eq]

#print axioms executableTracePositive_iff
end Vienna14
