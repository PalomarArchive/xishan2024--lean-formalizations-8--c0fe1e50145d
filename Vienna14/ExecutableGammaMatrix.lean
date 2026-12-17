module
public import Vienna14.ExecutableGammaSplit
@[expose] public section
namespace Vienna14
open Polynomial MvPolynomial
open scoped BigOperators

def gammaNormalize {κ : Type*} [DecidableEq κ] (t : RatMvTable κ) : RatMvTable κ :=
  normalizeRatMv t.support t.coeff

theorem gammaNormalize_agrees {κ : Type*} [DecidableEq κ] (t : RatMvTable κ) :
    (gammaNormalize t).Agrees (gammaTableValue t) := by
  have hc (u : κ →₀ ℕ) :
      (gammaTableValue t).coeff u = if u ∈ t.support then t.coeff u else 0 := by
    classical
    simp [gammaTableValue, MvPolynomial.coeff_monomial]
  apply normalizeRatMv_agrees
  · intro u hu
    by_contra h
    exact MvPolynomial.mem_support_iff.mp hu (by simp [hc,h])
  · intro u hu
    simp [hc,hu]

def gammaRingOps (κ : Type*) [Fintype κ] [DecidableEq κ] : GammaCoeffOps (RatMvTable κ) :=
  ⟨ratMvConst ratPolyZero, ratMvConst (ratPolyConst 1),
    fun x y => ratMvMul (gammaNormalize x) (gammaNormalize y),
    fun x y => ratMvAdd (gammaNormalize x) (gammaNormalize y)⟩

@[simp] theorem gammaRingOps_zero {κ : Type*} [Fintype κ] [DecidableEq κ] :
    gammaTableValue (gammaRingOps κ).zero = 0 := by
  apply gammaTableValue_agrees
  simpa [gammaRingOps] using (ratMvConst_agrees (ι := κ) ratPolyZero)

@[simp] theorem gammaRingOps_one {κ : Type*} [Fintype κ] [DecidableEq κ] :
    gammaTableValue (gammaRingOps κ).one = 1 := by
  apply gammaTableValue_agrees
  simpa [gammaRingOps] using (ratMvConst_agrees (ι := κ) (ratPolyConst 1))

@[simp] theorem gammaRingOps_add {κ : Type*} [Fintype κ] [DecidableEq κ]
    (x y : RatMvTable κ) :
    gammaTableValue ((gammaRingOps κ).add x y) = gammaTableValue x + gammaTableValue y :=
  gammaTableValue_agrees (ratMvAdd_agrees (gammaNormalize_agrees x) (gammaNormalize_agrees y))

@[simp] theorem gammaRingOps_mul {κ : Type*} [Fintype κ] [DecidableEq κ]
    (x y : RatMvTable κ) :
    gammaTableValue ((gammaRingOps κ).mul x y) = gammaTableValue x * gammaTableValue y :=
  gammaTableValue_agrees (ratMvMul_agrees (gammaNormalize_agrees x) (gammaNormalize_agrees y))

def gammaNeg {κ : Type*} [DecidableEq κ] (x : RatMvTable κ) : RatMvTable κ :=
  ratMvNeg (gammaNormalize x)

@[simp] theorem gammaNeg_value {κ : Type*} [DecidableEq κ] (x : RatMvTable κ) :
    gammaTableValue (gammaNeg x) = - gammaTableValue x :=
  gammaTableValue_agrees (ratMvNeg_agrees (gammaNormalize_agrees x))

def executableGammaMatrix {ι κ : Type*} [Fintype κ] [DecidableEq κ] [Fintype ι] [LinearOrder ι]
    (q : ℕ) (g : ι → GammaFrameTable ι (RatMvTable κ)) (hg : ∀ i, (g i).Bounded q)
    (W : GammaFrameTable ι (RatMvTable κ)) (a b : ι → Fin q) : RatMvTable κ :=
  letI := gammaExponentOrder (ι := ι)
  let O := gammaRingOps κ
  O.finSum W.support (fun u =>
    O.mul (W.coeff u) (executableGammaReduce O q g hg (executableExponentAdd (executableBoundedMonomial q a) u) b))

theorem executableGammaMatrix_value {ι κ : Type*} [Fintype κ] [DecidableEq κ]
    [Fintype ι] [LinearOrder ι]
    (q : ℕ) (g : ι → GammaFrameTable ι (RatMvTable κ)) (hg : ∀ i, (g i).Bounded q)
    (G : ι → MvPolynomial ι (MvPolynomial κ ℚ[X])) (hG : ∀ i, (G i).totalDegree < q)
    (hgg : ∀ i, (g i).Agrees gammaTableValue (G i))
    (W : GammaFrameTable ι (RatMvTable κ)) (P : MvPolynomial ι (MvPolynomial κ ℚ[X]))
    (hW : W.Agrees gammaTableValue P) (a b : ι → Fin q) :
    gammaTableValue (executableGammaMatrix q g hg W a b) = reductionMatrix q G hG P a b := by
  classical
  let := gammaExponentOrder (ι := ι)
  unfold executableGammaMatrix reductionMatrix
  rw [GammaCoeffOps.finSum_eq _ gammaTableValue gammaRingOps_zero gammaRingOps_add]
  rw [Finset.sum_subset hW.1 (fun u _ hu => by
    rw [MvPolynomial.notMem_support_iff.mp hu,zero_mul])]
  apply Finset.sum_congr rfl
  intro u hu
  rw [gammaRingOps_mul,hW.2 u hu,executableExponentAdd_eq,executableBoundedMonomial_eq,
    executableGammaReduce_eq _ gammaTableValue gammaRingOps_zero gammaRingOps_one gammaRingOps_add
      gammaRingOps_mul q g hg G hG hgg]

def executableGammaDet {κ : Type*} [Fintype κ] [DecidableEq κ] :
    (n : ℕ) → (Fin n → Fin n → RatMvTable κ) → RatMvTable κ
  | 0, _ => (gammaRingOps κ).one
  | n+1, A => (gammaRingOps κ).finSum Finset.univ (fun j : Fin (n+1) =>
      let term := (gammaRingOps κ).mul (A 0 j)
        (executableGammaDet n (fun r c => A r.succ (j.succAbove c)))
      if j.val % 2 = 0 then term else gammaNeg term)

theorem executableGammaDet_value {κ : Type*} [Fintype κ] [DecidableEq κ]
    (n : ℕ) (A : Fin n → Fin n → RatMvTable κ) :
    gammaTableValue (executableGammaDet n A) = (Matrix.of (fun i j => gammaTableValue (A i j))).det := by
  induction n with
  | zero => simp [executableGammaDet,Matrix.det_fin_zero]
  | succ n ih =>
    rw [Matrix.det_succ_row_zero]
    simp only [executableGammaDet,GammaCoeffOps.finSum_eq _ gammaTableValue gammaRingOps_zero gammaRingOps_add]
    apply Finset.sum_congr rfl
    intro j _
    have h (f : RatMvTable κ) : gammaTableValue (if j.val % 2 = 0 then f else gammaNeg f) =
        (-1 : MvPolynomial κ ℚ[X])^j.val * gammaTableValue f := by
      rcases Nat.even_or_odd j.val with he|ho
      · rw [ite_eq_left (Nat.even_iff.mp he),(he.neg_one_pow (α := MvPolynomial κ ℚ[X])),one_mul]
      · have ho' : ¬ j.val % 2 = 0 := by have := Nat.odd_iff.mp ho; omega
        rw [ite_eq_right ho',(ho.neg_one_pow (α := MvPolynomial κ ℚ[X])),gammaNeg_value,neg_one_mul]
    rw [h,gammaRingOps_mul,ih,mul_assoc]
    rfl

#print axioms executableGammaMatrix_value
#print axioms executableGammaDet_value
end Vienna14
