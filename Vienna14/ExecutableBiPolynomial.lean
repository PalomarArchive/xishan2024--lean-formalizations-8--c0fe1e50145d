module
public import Vienna14.ExecutableRatPolynomialOps
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
@[expose] public section
namespace Vienna14
open Polynomial

/-- Finite table of rational polynomials in the inner variable. The
untrusted executable representation stores no proof or ring instance. -/
structure RatBiTable where
  count : ℕ
  raw : ℕ → ℚ[X]

def RatBiTable.coeff (P : RatBiTable) (i : ℕ) : ℚ[X] :=
  if i < P.count then P.raw i else ratPolyZero

noncomputable def RatBiTable.decode (P : RatBiTable) : ℚ[X][X] :=
  ∑ i ∈ Finset.range P.count, Polynomial.monomial i (P.raw i)

theorem RatBiTable.decode_coeff (P : RatBiTable) (i : ℕ) :
    P.decode.coeff i = P.coeff i := by
  classical
  unfold RatBiTable.decode RatBiTable.coeff
  rw [Polynomial.finsetSum_coeff]
  by_cases h : i < P.count
  · rw [Finset.sum_eq_single i,ite_eq_left h]
    · simp
    · intro j _ hj
      simp [Polynomial.coeff_monomial,hj]
    · exact fun hi => (hi (Finset.mem_range.mpr h)).elim
  · rw [ite_eq_right h,ratPolyZero_eq]
    apply Finset.sum_eq_zero
    intro j hj
    have hji : j ≠ i := fun he => h (he ▸ Finset.mem_range.mp hj)
    simp [Polynomial.coeff_monomial,hji]

def ratBiTableZero : RatBiTable := ⟨0,fun _ => ratPolyZero⟩
def ratBiTableConst (p : ℚ[X]) : RatBiTable := ⟨1,fun _ => p⟩
def ratBiTableX : RatBiTable := ⟨2,fun i => if i = 1 then ratPolyConst 1 else ratPolyZero⟩
def ratBiTableAdd (P Q : RatBiTable) : RatBiTable :=
  ⟨max P.count Q.count,fun i => ratPolyAdd (P.coeff i) (Q.coeff i)⟩
def ratBiTableNeg (P : RatBiTable) : RatBiTable :=
  ⟨P.count,fun i => ratPolyNeg (P.coeff i)⟩
def ratBiTableMul (P Q : RatBiTable) : RatBiTable :=
  ⟨P.count+Q.count,fun n => ratPolySum (List.ofFn (n := n+1)
    (fun i => ratPolyMul (P.coeff i.val) (Q.coeff (n-i.val))))⟩

@[simp] theorem ratBiTableZero_decode : ratBiTableZero.decode = 0 := by
  simp [RatBiTable.decode,ratBiTableZero]

@[simp] theorem ratBiTableConst_decode (p : ℚ[X]) : (ratBiTableConst p).decode = Polynomial.C p := by
  simp [RatBiTable.decode,ratBiTableConst,Polynomial.monomial_zero_left]

@[simp] theorem ratBiTableX_decode : ratBiTableX.decode = Polynomial.X := by
  unfold RatBiTable.decode ratBiTableX
  rw [Finset.sum_range_succ,Finset.sum_range_one]
  simp [Polynomial.X]

@[simp] theorem ratBiTableAdd_decode (P Q : RatBiTable) :
    (ratBiTableAdd P Q).decode = P.decode + Q.decode := by
  ext i : 1
  rw [Polynomial.coeff_add, RatBiTable.decode_coeff,RatBiTable.decode_coeff,RatBiTable.decode_coeff]
  unfold ratBiTableAdd
  dsimp only [RatBiTable.coeff]
  split
  · simp
  · rename_i h
    have hP : ¬ i < P.count := by have := le_max_left P.count Q.count; omega
    have hQ : ¬ i < Q.count := by have := le_max_right P.count Q.count; omega
    simp [hP,hQ]

@[simp] theorem ratBiTableNeg_decode (P : RatBiTable) :
    (ratBiTableNeg P).decode = -P.decode := by
  ext i : 1
  rw [Polynomial.coeff_neg,RatBiTable.decode_coeff,RatBiTable.decode_coeff]
  unfold ratBiTableNeg
  by_cases hi : i < P.count <;> simp [RatBiTable.coeff,hi]

@[simp] theorem ratBiTableMul_decode (P Q : RatBiTable) :
    (ratBiTableMul P Q).decode = P.decode * Q.decode := by
  ext i : 1
  rw [Polynomial.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, RatBiTable.decode_coeff]
  simp only [RatBiTable.decode_coeff]
  unfold ratBiTableMul RatBiTable.coeff
  split
  · simp only [ratPolySum_eq, ratPolyMul_eq,List.sum_ofFn]
    exact Fin.sum_univ_eq_sum_range (fun j : ℕ => (if j < P.count then P.raw j else ratPolyZero) *
      (if i-j < Q.count then Q.raw (i-j) else ratPolyZero)) (i+1)
  · rename_i h
    change ¬ i < P.count+Q.count at h
    rw [ratPolyZero_eq]
    symm
    apply Finset.sum_eq_zero
    intro a ha
    have hai := Finset.mem_range.mp ha
    by_cases hP : a < P.count
    · have hQ : ¬ i-a < Q.count := by omega
      simp [hP,hQ]
    · simp [hP]

def ratBiTableSum (L : List RatBiTable) : RatBiTable := L.foldr ratBiTableAdd ratBiTableZero

@[simp] theorem ratBiTableSum_decode (L : List RatBiTable) :
    (ratBiTableSum L).decode = (L.map RatBiTable.decode).sum := by
  induction L with
  | nil => exact ratBiTableZero_decode
  | cons p ps ih =>
    change (ratBiTableAdd p (ratBiTableSum ps)).decode = p.decode + _
    rw [ratBiTableAdd_decode,ih]
    rfl

#print axioms ratBiTableMul_decode
end Vienna14
