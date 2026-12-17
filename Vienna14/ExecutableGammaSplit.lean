module
public import Vienna14.ExecutableGammaReduction
@[expose] public section
namespace Vienna14
open Polynomial MvPolynomial
open scoped BigOperators

/-- Semantics of a sparse table, including tables carrying redundant zero entries. -/
noncomputable def gammaTableValue {κ : Type*} (t : RatMvTable κ) : MvPolynomial κ ℚ[X] :=
  ∑ u ∈ t.support, MvPolynomial.monomial u (t.coeff u)

theorem gammaTableValue_agrees {κ : Type*} {t : RatMvTable κ}
    {p : MvPolynomial κ ℚ[X]} (h : t.Agrees p) : gammaTableValue t = p := by
  unfold gammaTableValue
  calc
    _ = ∑ u ∈ t.support, MvPolynomial.monomial u (p.coeff u) :=
      Finset.sum_congr rfl (fun u hu => by rw [h.2 u hu])
    _ = p := by rw [h.1, support_sum_monomial_coeff]

def gammaTableOps (κ : Type*) [Fintype κ] [DecidableEq κ] : GammaCoeffOps (RatMvTable κ) :=
  ⟨ratMvConst ratPolyZero, ratMvConst (ratPolyConst 1), ratMvMul, ratMvAdd⟩

theorem gammaTableValue_self {κ : Type*} [DecidableEq κ] (t : RatMvTable κ)
    (ht : ∀ u ∈ t.support, t.coeff u ≠ 0) : t.Agrees (gammaTableValue t) := by
  have hc (u : κ →₀ ℕ) :
      (gammaTableValue t).coeff u = if u ∈ t.support then t.coeff u else 0 := by
    classical
    simp [gammaTableValue, MvPolynomial.coeff_monomial]
  refine ⟨?_, fun u hu => by simp [hc,hu]⟩
  ext u
  by_cases hu : u ∈ t.support
  · simp [hu,MvPolynomial.mem_support_iff,hc,ht u hu]
  · simp [hu,MvPolynomial.mem_support_iff,hc]

def gammaProjectFrame {κ ι : Type*} [Fintype ι] [DecidableEq ι]
    (u : κ ⊕ ι →₀ ℕ) : ι →₀ ℕ :=
  executableExponent fun i => u (.inr i)

def gammaProjectError {κ ι : Type*} [Fintype κ] [DecidableEq κ]
    (u : κ ⊕ ι →₀ ℕ) : κ →₀ ℕ :=
  executableExponent fun i => u (.inl i)

def gammaMerge {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
    (a : ι →₀ ℕ) (b : κ →₀ ℕ) : κ ⊕ ι →₀ ℕ :=
  executableExponent (Sum.elim b a)

def gammaSplit {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
    (t : RatMvTable (κ ⊕ ι)) : GammaFrameTable ι (RatMvTable κ) :=
  ⟨t.support.image gammaProjectFrame, fun a =>
    ⟨(t.support.filter (fun u => gammaProjectFrame u = a)).image gammaProjectError,
      fun b => t.coeff (gammaMerge a b)⟩⟩

noncomputable def gammaNestHom (κ ι : Type*) (R : Type*) [CommRing R] :
    MvPolynomial (κ ⊕ ι) R →+* MvPolynomial ι (MvPolynomial κ R) :=
  (sumRingEquiv R ι κ).toRingHom.comp (MvPolynomial.rename Sum.swap).toRingHom

theorem gammaNestHom_monomial {κ ι R : Type*} [CommRing R]
    [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
    (u : κ ⊕ ι →₀ ℕ) (c : R) :
    gammaNestHom κ ι R (MvPolynomial.monomial u c) =
      MvPolynomial.monomial (gammaProjectFrame u) (MvPolynomial.monomial (gammaProjectError u) c) := by
  classical
  change sumRingEquiv R ι κ (rename Sum.swap (MvPolynomial.monomial u c)) = _
  rw [rename_monomial]
  change AddMonoidAlgebra.curryRingEquiv
    (AddMonoidAlgebra.mapDomainRingEquiv R Finsupp.sumFinsuppAddEquivProdFinsupp
      (AddMonoidAlgebra.single (Finsupp.mapDomain Sum.swap u) c)) =
    AddMonoidAlgebra.single (gammaProjectFrame u) (AddMonoidAlgebra.single (gammaProjectError u) c)
  rw [AddMonoidAlgebra.mapDomainRingEquiv_single]
  rw [show (Finsupp.sumFinsuppAddEquivProdFinsupp (Finsupp.mapDomain Sum.swap u)) =
      (gammaProjectFrame u,gammaProjectError u) by
    apply Prod.ext
    · ext i; simp [gammaProjectFrame,executableExponent]; exact Finsupp.mapDomain_equiv_apply (f := Equiv.sumComm κ ι) u (.inl i)
    · ext i; simp [gammaProjectError,executableExponent]; exact Finsupp.mapDomain_equiv_apply (f := Equiv.sumComm κ ι) u (.inr i)]
  simp

section
variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

@[simp] theorem gammaMerge_proj (u : κ ⊕ ι →₀ ℕ) :
    gammaMerge (gammaProjectFrame u) (gammaProjectError u) = u := by
  ext i
  cases i <;> rfl

@[simp] theorem gammaProjectFrame_merge (a : ι →₀ ℕ) (b : κ →₀ ℕ) :
    gammaProjectFrame (gammaMerge a b) = a := by ext i; rfl

@[simp] theorem gammaProjectError_merge (a : ι →₀ ℕ) (b : κ →₀ ℕ) :
    gammaProjectError (gammaMerge a b) = b := by ext i; rfl

theorem gammaProjection_pair (u : κ ⊕ ι →₀ ℕ) (a : ι →₀ ℕ) (b : κ →₀ ℕ) :
    gammaProjectFrame u = a ∧ gammaProjectError u = b ↔ u = gammaMerge a b := by
  constructor
  · rintro ⟨ha,hb⟩
    rw [← ha,← hb,gammaMerge_proj]
  · rintro rfl
    simp

theorem gammaNestHom_coeff {R : Type*} [CommRing R]
    (p : MvPolynomial (κ ⊕ ι) R) (a : ι →₀ ℕ) (b : κ →₀ ℕ) :
    ((gammaNestHom κ ι R p).coeff a).coeff b = p.coeff (gammaMerge a b) := by
  classical
  conv_lhs => rw [← support_sum_monomial_coeff p]
  simp only [map_sum,gammaNestHom_monomial, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
  trans ∑ x ∈ p.support, if x = gammaMerge a b then p.coeff x else 0
  · apply Finset.sum_congr rfl
    intro x _
    by_cases h : x = gammaMerge a b
    · simp [h,MvPolynomial.coeff_monomial]
    · rcases not_and_or.mp ((gammaProjection_pair x a b).not.mpr h) with ha|hb
      · simp [ha,h]
      · by_cases ha : gammaProjectFrame x = a
        · simp [ha,hb,h,MvPolynomial.coeff_monomial]
        · simp [ha,h]
  · rw [Finset.sum_ite_eq']
    split
    · rfl
    · rename_i h
      symm
      exact MvPolynomial.notMem_support_iff.mp h

theorem gammaSplit_agrees {t : RatMvTable (κ ⊕ ι)}
    {p : MvPolynomial (κ ⊕ ι) ℚ[X]} (h : t.Agrees p) :
    (gammaSplit t).Agrees gammaTableValue (gammaNestHom κ ι ℚ[X] p) := by
  classical
  have hf (a : ι →₀ ℕ) (b : κ →₀ ℕ) :
      b ∈ ((gammaSplit t).coeff a).support ↔ gammaMerge a b ∈ t.support := by
    change b ∈ (t.support.filter (fun u => gammaProjectFrame u = a)).image gammaProjectError ↔ _
    simp only [Finset.mem_image,Finset.mem_filter]
    constructor
    · rintro ⟨u,⟨hu,ha⟩,hb⟩
      exact (gammaProjection_pair u a b).mp ⟨ha,hb⟩ ▸ hu
    · intro hu
      exact ⟨gammaMerge a b,⟨hu,gammaProjectFrame_merge a b⟩,gammaProjectError_merge a b⟩
  have hc (a : ι →₀ ℕ) :
      gammaTableValue ((gammaSplit t).coeff a) = (gammaNestHom κ ι ℚ[X] p).coeff a := by
    ext b j
    have he : (gammaTableValue ((gammaSplit t).coeff a)).coeff b =
        if b ∈ ((gammaSplit t).coeff a).support then t.coeff (gammaMerge a b) else 0 := by
      simp [gammaTableValue,MvPolynomial.coeff_monomial,gammaSplit]
    rw [he,gammaNestHom_coeff]
    by_cases hb : gammaMerge a b ∈ t.support
    · rw [ite_eq_left ((hf a b).mpr hb),h.2 _ hb]
    · rw [ite_eq_right ((hf a b).not.mpr hb),MvPolynomial.notMem_support_iff.mp (h.1 ▸ hb)]
  refine ⟨?_,fun a _ => hc a⟩
  intro a ha
  by_contra hn
  apply MvPolynomial.mem_support_iff.mp ha
  rw [← hc]
  apply Finset.sum_eq_zero
  intro b hb
  exact False.elim (hn (Finset.mem_image.mpr
    ⟨gammaMerge a b,(hf a b).mp hb,gammaProjectFrame_merge a b⟩))
end

#print axioms gammaSplit_agrees
end Vienna14
