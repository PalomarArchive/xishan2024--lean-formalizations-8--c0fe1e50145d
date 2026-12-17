module
public import Vienna14.ExecutableBezoutCheck
@[expose] public section
namespace Vienna14
open Polynomial

def ratPolyZero : ℚ[X] := rationalCoeffTrunc 0 (fun _ => 0)

def ratPolyConst (c : ℚ) : ℚ[X] := rationalCoeffTrunc 1 (fun _ => c)

def ratPolyAdd (p q : ℚ[X]) : ℚ[X] :=
  rationalCoeffTrunc (max p.natDegree q.natDegree+1) (fun i => p.coeff i+q.coeff i)

def ratPolyNeg (p : ℚ[X]) : ℚ[X] :=
  rationalCoeffTrunc (p.natDegree+1) (fun i => -p.coeff i)

def ratPolyMul (p q : ℚ[X]) : ℚ[X] :=
  rationalCoeffTrunc (p.natDegree+q.natDegree+1) (rationalProductCoeff p q)

@[simp] theorem ratPolyZero_eq : ratPolyZero = 0 := by
  ext i
  simp [ratPolyZero,rationalCoeffTrunc_coeff]

@[simp] theorem ratPolyConst_eq (c : ℚ) : ratPolyConst c = Polynomial.C c := by
  ext i
  cases i <;> simp [ratPolyConst,rationalCoeffTrunc_coeff,Polynomial.coeff_C]

@[simp] theorem ratPolyAdd_eq (p q : ℚ[X]) : ratPolyAdd p q = p+q := by
  ext i
  rw [ratPolyAdd,rationalCoeffTrunc_coeff,Polynomial.coeff_add]
  split
  · rfl
  · rename_i hn
    have hp : p.natDegree < i := by have := le_max_left p.natDegree q.natDegree; omega
    have hq : q.natDegree < i := by have := le_max_right p.natDegree q.natDegree; omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hp,Polynomial.coeff_eq_zero_of_natDegree_lt hq,zero_add]

@[simp] theorem ratPolyNeg_eq (p : ℚ[X]) : ratPolyNeg p = -p := by
  ext i
  rw [ratPolyNeg,rationalCoeffTrunc_coeff,Polynomial.coeff_neg]
  split
  · rfl
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega),neg_zero]

@[simp] theorem ratPolyMul_eq (p q : ℚ[X]) : ratPolyMul p q = p*q := by
  ext i
  rw [ratPolyMul,rationalCoeffTrunc_coeff]
  split
  · exact rationalProductCoeff_eq p q i
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((Polynomial.natDegree_mul_le
      (p := p) (q := q)).trans_lt (by omega))]

def ratPolySum (q : List ℚ[X]) : ℚ[X] :=
  q.foldr ratPolyAdd ratPolyZero

@[simp] theorem ratPolySum_eq (q : List ℚ[X]) : ratPolySum q = q.sum := by
  induction q with
  | nil => exact ratPolyZero_eq
  | cons p q ih =>
    change ratPolyAdd p (ratPolySum q) = p + q.sum
    rw [ratPolyAdd_eq,ih]

#print axioms ratPolyMul_eq
end Vienna14
