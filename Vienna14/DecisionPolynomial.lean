module
public import Vienna14.Objective
public import Mathlib.Algebra.MvPolynomial.Eval

@[expose] public section
noncomputable section
namespace Vienna14
open Matrix MvPolynomial
open scoped Matrix BigOperators

abbrev DecisionCoord (n k e : ℕ) :=
  (Fin e × Fin n × Fin n × Bool) ⊕ (Fin n × Fin k × Bool)
abbrev IntPolynomial (σ : Type*) := MvPolynomial σ ℤ
abbrev PolyMatrix (σ ι κ : Type*) := Matrix ι κ (IntPolynomial σ)
abbrev PolyParts (σ ι κ : Type*) := PolyMatrix σ ι κ × PolyMatrix σ ι κ

def polyMulParts {σ ι κ η : Type*} [Fintype κ] (A : PolyParts σ ι κ) (B : PolyParts σ κ η) :
    PolyParts σ ι η := (A.1*B.1-A.2*B.2, A.1*B.2+A.2*B.1)

def polyAdjointParts {σ ι κ : Type*} (A : PolyParts σ ι κ) : PolyParts σ κ ι :=
  (A.1.transpose, -A.2.transpose)

def evalIntPolynomial {σ : Type*} (v : σ → ℝ) : IntPolynomial σ →+* ℝ :=
  MvPolynomial.eval₂Hom (Int.castRingHom ℝ) v

noncomputable def evalPolyParts {σ ι κ : Type*} (v : σ → ℝ) (A : PolyParts σ ι κ) :
    Matrix ι κ ℂ :=
  fun i j => ⟨evalIntPolynomial v (A.1 i j), evalIntPolynomial v (A.2 i j)⟩

theorem evalPolyMulParts {σ ι κ η : Type*} [Fintype κ] (v : σ → ℝ)
    (A : PolyParts σ ι κ) (B : PolyParts σ κ η) :
    evalPolyParts v (polyMulParts A B) = evalPolyParts v A * evalPolyParts v B := by
  ext i j
  apply Complex.ext
  · change _ = Complex.reLm ((evalPolyParts v A * evalPolyParts v B) i j)
    rw [Matrix.mul_apply, map_sum]
    simp [evalPolyParts, polyMulParts, Matrix.mul_apply, map_sum] 
  · change _ = Complex.imLm ((evalPolyParts v A * evalPolyParts v B) i j)
    rw [Matrix.mul_apply, map_sum]
    simp [evalPolyParts, polyMulParts, Matrix.mul_apply, map_sum,
      Complex.mul_im, add_comm, Finset.sum_add_distrib]

theorem evalPolyAdjointParts {σ ι κ : Type*} (v : σ → ℝ) (A : PolyParts σ ι κ) :
    evalPolyParts v (polyAdjointParts A) = (evalPolyParts v A)ᴴ := by
  ext i j
  apply Complex.ext <;> simp [evalPolyParts, polyAdjointParts, Matrix.conjTranspose_apply]

def polySubtractIdentity {σ ι : Type*} [DecidableEq ι] (A : PolyParts σ ι ι) :
    PolyParts σ ι ι := (A.1-1, A.2)

theorem evalPolySubtractIdentity {σ ι : Type*} [DecidableEq ι] (v : σ → ℝ)
    (A : PolyParts σ ι ι) : evalPolyParts v (polySubtractIdentity A) =
      evalPolyParts v A - 1 := by
  ext i j
  by_cases h : i = j <;>
    (apply Complex.ext <;> simp [polySubtractIdentity, evalPolyParts, h])

def polyTraceResidual {σ : Type*} {k : ℕ} (A : PolyParts σ (Fin k) (Fin k)) :
    PolyParts σ (Fin k) (Fin k) :=
  ((k : IntPolynomial σ) • A.1 - A.1.trace • 1,
   (k : IntPolynomial σ) • A.2 - A.2.trace • 1)

theorem evalPolyTraceResidual {σ : Type*} {k : ℕ} (v : σ → ℝ)
    (A : PolyParts σ (Fin k) (Fin k)) : evalPolyParts v (polyTraceResidual A) =
      (k : ℂ) • evalPolyParts v A - (evalPolyParts v A).trace • 1 := by
  ext i j
  have hRe : (evalPolyParts v A).trace.re = evalIntPolynomial v A.1.trace := by
    change Complex.reLm (evalPolyParts v A).trace = _
    simp [Matrix.trace, Matrix.diag, map_sum, evalPolyParts]
  have hIm : (evalPolyParts v A).trace.im = evalIntPolynomial v A.2.trace := by
    change Complex.imLm (evalPolyParts v A).trace = _
    simp [Matrix.trace, Matrix.diag, map_sum, evalPolyParts]
  apply Complex.ext
  · change _ = ((k : ℂ) * (evalPolyParts v A i j) -
      (evalPolyParts v A).trace * (1 : Square k) i j).re
    by_cases h : i = j <;> simp [polyTraceResidual, evalPolyParts, Matrix.one_apply, h, ← hRe]
  · change _ = ((k : ℂ) * (evalPolyParts v A i j) -
      (evalPolyParts v A).trace * (1 : Square k) i j).im
    by_cases h : i = j <;> simp [polyTraceResidual, evalPolyParts, Matrix.one_apply, h, ← hIm]

def polyFrobeniusSq {σ ι κ : Type*} [Fintype ι] [Fintype κ]
    (A : PolyParts σ ι κ) : IntPolynomial σ :=
  ∑ i, ∑ j, ((A.1 i j)^2 + (A.2 i j)^2)

theorem evalPolyFrobeniusSq {σ : Type*} {k : ℕ} (v : σ → ℝ)
    (A : PolyParts σ (Fin k) (Fin k)) :
    evalIntPolynomial v (polyFrobeniusSq A) = frobeniusSq (evalPolyParts v A) := by
  simp [polyFrobeniusSq, frobeniusSq, evalPolyParts, Complex.normSq_apply, pow_two]

def polyFrameVars (n k e : ℕ) : PolyParts (DecisionCoord n k e) (Fin n) (Fin k) :=
  (fun i j => MvPolynomial.X (.inr (i,j,false)), fun i j => MvPolynomial.X (.inr (i,j,true)))

def polyErrorVars (n k e : ℕ) (a : Fin e) : PolyParts (DecisionCoord n k e) (Fin n) (Fin n) :=
  (fun i j => MvPolynomial.X (.inl (a,i,j,false)),
    fun i j => MvPolynomial.X (.inl (a,i,j,true)))

def decisionAssignment {n k e : ℕ} (X : Frame n k) (A : Fin e → Square n) : DecisionCoord n k e → ℝ
  | .inl (a,i,j,b) => if b then (A a i j).im else (A a i j).re
  | .inr (i,j,b) => if b then (X i j).im else (X i j).re

theorem evalFrameVars {n k e : ℕ} (X : Frame n k) (A : Fin e → Square n) :
    evalPolyParts (decisionAssignment X A) (polyFrameVars n k e) = X := by
  ext i j
  apply Complex.ext <;> simp [evalPolyParts, evalIntPolynomial, polyFrameVars, decisionAssignment]

theorem evalErrorVars {n k e : ℕ} (X : Frame n k) (A : Fin e → Square n) (a : Fin e) :
    evalPolyParts (decisionAssignment X A) (polyErrorVars n k e a) = A a := by
  ext i j
  apply Complex.ext <;> simp [evalPolyParts, evalIntPolynomial, polyErrorVars, decisionAssignment]

/-- The integer polynomial P_Y(x) used in the decision branch, with both
coordinates Y and x exposed as symbolic real inputs. -/
def codeDecisionPolynomial (n k e : ℕ) : IntPolynomial (DecisionCoord n k e) :=
  let X := polyFrameVars n k e
  let A := polyErrorVars n k e
  polyFrobeniusSq (polySubtractIdentity (polyMulParts (polyAdjointParts X) X)) +
    ∑ i, ∑ j, polyFrobeniusSq (polyTraceResidual (polyMulParts
      (polyMulParts (polyMulParts (polyAdjointParts X) (polyAdjointParts (A i))) (A j)) X))

theorem codeDecisionPolynomial_eval {n k e : ℕ} (X : Frame n k) (A : Fin e → Square n) :
    evalIntPolynomial (decisionAssignment X A) (codeDecisionPolynomial n k e) = objective X A := by
  simp [codeDecisionPolynomial, objective, evalPolyFrobeniusSq, evalPolySubtractIdentity,
    evalPolyMulParts, evalPolyAdjointParts, evalFrameVars, evalErrorVars, evalPolyTraceResidual,
    isometryResidual, pairResidual, compressedPair]

theorem codeDecisionPolynomial_zero_iff {n k e : ℕ} (hk : 0 < k)
    (X : Frame n k) (A : Fin e → Square n) :
    evalIntPolynomial (decisionAssignment X A) (codeDecisionPolynomial n k e) = 0 ↔
      Isometry X ∧ Corrects X (Submodule.span ℂ (Set.range A)) := by
  rw [codeDecisionPolynomial_eval, objective_zero_iff hk]

end Vienna14
#print axioms Vienna14.codeDecisionPolynomial_zero_iff

