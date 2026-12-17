module
public import Vienna14.ExecutableTraceReduction
@[expose] public section
namespace Vienna14
open Polynomial MvPolynomial

def ratMvRead {ι : Type*} [DecidableEq ι] (P : RatMvTable ι)
    (u : ι →₀ ℕ) : ℚ[X] :=
  if u ∈ P.support then P.coeff u else ratPolyZero

theorem ratMvRead_eq {ι : Type*} [DecidableEq ι] {P : RatMvTable ι}
    {p : MvPolynomial ι ℚ[X]} (h : P.Agrees p) (u : ι →₀ ℕ) :
    ratMvRead P u = p.coeff u := by
  unfold ratMvRead
  split
  · exact h.2 _ (by assumption)
  · rename_i hu
    rw [ratPolyZero_eq]
    exact (MvPolynomial.notMem_support_iff.mp (h.1 ▸ hu)).symm

def normalizeRatMv {ι : Type*} [DecidableEq ι]
    (s : Finset (ι →₀ ℕ)) (f : (ι →₀ ℕ) → ℚ[X]) : RatMvTable ι :=
  ⟨s.filter (fun u => f u ≠ ratPolyZero), f⟩

theorem normalizeRatMv_agrees {ι : Type*} [DecidableEq ι]
    (s : Finset (ι →₀ ℕ)) (f : (ι →₀ ℕ) → ℚ[X]) (P : MvPolynomial ι ℚ[X])
    (hs : P.support ⊆ s) (hf : ∀ u ∈ s, f u = P.coeff u) :
    (normalizeRatMv s f).Agrees P := by
  constructor
  · ext u
    change u ∈ s.filter (fun u => f u ≠ ratPolyZero) ↔ u ∈ P.support
    simp only [ratPolyZero_eq]
    constructor
    · intro h
      obtain ⟨hu,hn⟩ := Finset.mem_filter.mp h
      exact MvPolynomial.mem_support_iff.mpr (hf u hu ▸ hn)
    · intro h
      exact Finset.mem_filter.mpr ⟨hs h, (hf u (hs h)) ▸ MvPolynomial.mem_support_iff.mp h⟩
  · intro u hu
    exact hf u (Finset.mem_filter.mp hu).1

def ratMvMonomial {ι : Type*} [DecidableEq ι] (u : ι →₀ ℕ) (c : ℚ[X]) : RatMvTable ι :=
  normalizeRatMv {u} (fun _ => c)

theorem ratMvMonomial_agrees {ι : Type*} [DecidableEq ι] (u : ι →₀ ℕ) (c : ℚ[X]) :
    (ratMvMonomial u c).Agrees (MvPolynomial.monomial u c) := by
  apply normalizeRatMv_agrees
  · exact support_monomial_subset
  · intro v hv
    obtain rfl := Finset.mem_singleton.mp hv
    simp

def ratMvConst {ι : Type*} [DecidableEq ι] (c : ℚ[X]) : RatMvTable ι :=
  ratMvMonomial 0 c

theorem ratMvConst_agrees {ι : Type*} [DecidableEq ι] (c : ℚ[X]) :
    (ratMvConst (ι := ι) c).Agrees (MvPolynomial.C c) :=
  ratMvMonomial_agrees _ _

def executableSingle {ι : Type*} [DecidableEq ι] (i : ι) (d : ℕ) : ι →₀ ℕ :=
  ⟨(if d=0 then ∅ else {i}), fun j => if i=j then d else 0, fun j => by
    by_cases hd : d=0 <;> by_cases hij : i=j <;> simp [hd,hij,eq_comm]⟩

theorem executableSingle_eq {ι : Type*} [DecidableEq ι] (i : ι) (d : ℕ) :
    executableSingle i d = Finsupp.single i d := by
  ext j
  change (if i=j then d else 0) = _
  rw [Finsupp.single_apply]

def ratMvX {ι : Type*} [DecidableEq ι] (i : ι) : RatMvTable ι :=
  ratMvMonomial (executableSingle i 1) (ratPolyConst 1)

theorem ratMvX_agrees {ι : Type*} [DecidableEq ι] (i : ι) :
    (ratMvX i).Agrees (MvPolynomial.X i) := by
  unfold ratMvX
  simp only [ratPolyConst_eq,Polynomial.C_1,executableSingle_eq]
  exact ratMvMonomial_agrees _ _

def ratMvAdd {ι : Type*} [DecidableEq ι] (P Q : RatMvTable ι) : RatMvTable ι :=
  normalizeRatMv (P.support ∪ Q.support) (fun u => ratPolyAdd (ratMvRead P u) (ratMvRead Q u))

theorem ratMvAdd_agrees {ι : Type*} [DecidableEq ι] {P Q : RatMvTable ι}
    {p q : MvPolynomial ι ℚ[X]} (hP : P.Agrees p) (hQ : Q.Agrees q) :
    (ratMvAdd P Q).Agrees (p+q) := by
  unfold ratMvAdd
  apply normalizeRatMv_agrees
  · rw [hP.1,hQ.1]
    exact MvPolynomial.support_add
  · intro u _
    rw [ratPolyAdd_eq,ratMvRead_eq hP,ratMvRead_eq hQ,AddMonoidAlgebra.coeff_add,Finsupp.add_apply]

def ratMvNeg {ι : Type*} [DecidableEq ι] (P : RatMvTable ι) : RatMvTable ι :=
  normalizeRatMv P.support (fun u => ratPolyNeg (P.coeff u))

theorem ratMvNeg_agrees {ι : Type*} [DecidableEq ι] {P : RatMvTable ι}
    {p : MvPolynomial ι ℚ[X]} (hP : P.Agrees p) :
    (ratMvNeg P).Agrees (-p) := by
  unfold ratMvNeg
  apply normalizeRatMv_agrees
  · rw [hP.1, MvPolynomial.support_neg]
  · intro u hu
    rw [ratPolyNeg_eq,hP.2 _ hu,AddMonoidAlgebra.coeff_neg,Finsupp.neg_apply]

def ratMvMul {ι : Type*} [Fintype ι] [DecidableEq ι] (P Q : RatMvTable ι) : RatMvTable ι :=
  let S := P.support.product Q.support
  normalizeRatMv (S.image (fun u => executableExponentAdd u.1 u.2)) (fun v =>
    ratPolyFinsetSum (S.filter (fun u => executableExponentAdd u.1 u.2 = v))
      (fun u => ratPolyMul (P.coeff u.1) (Q.coeff u.2)))

theorem ratMvMul_agrees {ι : Type*} [Fintype ι] [DecidableEq ι] {P Q : RatMvTable ι}
    {p q : MvPolynomial ι ℚ[X]} (hP : P.Agrees p) (hQ : Q.Agrees q) :
    (ratMvMul P Q).Agrees (p*q) := by
  unfold ratMvMul
  apply normalizeRatMv_agrees
  · intro u hu
    simp_rw [executableExponentAdd_eq]
    obtain ⟨a,ha,b,hb,he⟩ := Finset.mem_add.mp (MvPolynomial.support_mul p q hu)
    exact Finset.mem_image.mpr ⟨(a,b),Finset.mem_product.mpr ⟨hP.1 ▸ ha,hQ.1 ▸ hb⟩,he⟩
  · intro u _
    rw [ratPolyFinsetSum_eq,MvPolynomial.coeff_mul]
    have hs : ((P.support.product Q.support).filter (fun w =>
        executableExponentAdd w.1 w.2 = u)) ⊆ Finset.antidiagonal u := by
      intro w hw
      rw [Finset.mem_antidiagonal]
      simpa only [executableExponentAdd_eq] using (Finset.mem_filter.mp hw).2
    trans (∑ w ∈ (P.support.product Q.support).filter (fun w =>
        executableExponentAdd w.1 w.2 = u), p.coeff w.1*q.coeff w.2)
    · apply Finset.sum_congr rfl
      intro w hw
      obtain ⟨ha,hb⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hw).1
      rw [ratPolyMul_eq,hP.2 _ ha,hQ.2 _ hb]
    · apply Finset.sum_subset hs
      intro w hw hnot
      by_cases hp : w.1 ∈ P.support
      · have hq : w.2 ∉ Q.support := by
          intro hq
          apply hnot
          exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp,hq⟩,
            by rw [executableExponentAdd_eq]; exact Finset.mem_antidiagonal.mp hw⟩
        have hz : q.coeff w.2 = 0 := MvPolynomial.notMem_support_iff.mp (hQ.1 ▸ hq)
        rw [hz,mul_zero]
      · have hz : p.coeff w.1 = 0 := MvPolynomial.notMem_support_iff.mp (hP.1 ▸ hp)
        rw [hz,zero_mul]

def ratMvDerivative {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : RatMvTable ι) (i : ι) : RatMvTable ι :=
  normalizeRatMv (P.support.image (fun u => executableExponentSub u i 1))
    (fun u => ratPolyMul (ratPolyConst ((u i+1:ℕ):ℚ))
      (ratMvRead P (executableExponentAdd u (executableSingle i 1))))

theorem ratMvDerivative_agrees {ι : Type*} [Fintype ι] [DecidableEq ι] {P : RatMvTable ι}
    {p : MvPolynomial ι ℚ[X]} (hP : P.Agrees p) (i : ι) :
    (ratMvDerivative P i).Agrees (pderiv i p) := by
  unfold ratMvDerivative
  apply normalizeRatMv_agrees
  · intro u hu
    rw [MvPolynomial.mem_support_iff,MvPolynomial.coeff_pderiv] at hu
    have hs : u+Finsupp.single i 1 ∈ P.support := by
      by_contra h
      rw [MvPolynomial.notMem_support_iff.mp (hP.1 ▸ h),zero_mul] at hu
      exact hu rfl
    exact Finset.mem_image.mpr ⟨u+Finsupp.single i 1,hs,
      by rw [executableExponentSub_eq,add_tsub_cancel_right]⟩
  · intro u _
    rw [ratPolyMul_eq,ratPolyConst_eq,executableExponentAdd_eq,executableSingle_eq,ratMvRead_eq hP,MvPolynomial.coeff_pderiv,
      map_natCast,Nat.cast_add,Nat.cast_one,mul_comm]

def ratMvSub {ι : Type*} [DecidableEq ι] (P Q : RatMvTable ι) : RatMvTable ι :=
  ratMvAdd P (ratMvNeg Q)

theorem ratMvSub_agrees {ι : Type*} [DecidableEq ι] {P Q : RatMvTable ι}
    {p q : MvPolynomial ι ℚ[X]} (hP : P.Agrees p) (hQ : Q.Agrees q) :
    (ratMvSub P Q).Agrees (p-q) := by
  rw [sub_eq_add_neg]
  exact ratMvAdd_agrees hP (ratMvNeg_agrees hQ)

def ratMvPow {ι : Type*} [Fintype ι] [DecidableEq ι]
    (P : RatMvTable ι) : ℕ → RatMvTable ι
  | 0 => ratMvConst (ratPolyConst 1)
  | k+1 => ratMvMul (ratMvPow P k) P

theorem ratMvPow_agrees {ι : Type*} [Fintype ι] [DecidableEq ι] {P : RatMvTable ι}
    {p : MvPolynomial ι ℚ[X]} (hP : P.Agrees p) (k : ℕ) :
    (ratMvPow P k).Agrees (p^k) := by
  induction k with
  | zero =>
    change (ratMvConst (ratPolyConst 1)).Agrees (p^0)
    simpa using (ratMvConst_agrees (ι := ι) (ratPolyConst 1))
  | succ k ih =>
    rw [ratMvPow,pow_succ]
    exact ratMvMul_agrees ih hP

def ratMvSum {ι : Type*} [DecidableEq ι] (L : List (RatMvTable ι)) : RatMvTable ι :=
  L.foldr ratMvAdd (ratMvConst ratPolyZero)

theorem ratMvSum_agrees {ι α : Type*} [DecidableEq ι] (L : List α) (F : α → RatMvTable ι)
    (f : α → MvPolynomial ι ℚ[X]) (h : ∀ i ∈ L, (F i).Agrees (f i)) :
    (ratMvSum (L.map F)).Agrees (L.map f).sum := by
  induction L with
  | nil =>
    change (ratMvConst ratPolyZero).Agrees 0
    simpa using (ratMvConst_agrees (ι := ι) ratPolyZero)
  | cons i L ih =>
    change (ratMvAdd (F i) (ratMvSum (L.map F))).Agrees (f i+(L.map f).sum)
    exact ratMvAdd_agrees (h i (List.mem_cons_self)) (ih (fun j hj => h j (List.mem_cons_of_mem _ hj)))

#print axioms ratMvDerivative_agrees
#print axioms ratMvMul_agrees
end Vienna14
