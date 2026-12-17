module
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.RingTheory.Trace.Defs
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Vienna14.ReductionAtZero
@[expose] public section
noncomputable section
namespace Vienna14
open scoped BigOperators

abbrev maximalPowerFactor {A : Type*} [CommRing A] (N : ℕ) (I : MaximalSpectrum A) :=
  A ⧸ (I.asIdeal^N)

def maximalPowerFactorMap {A : Type*} [CommRing A] [Algebra ℝ A]
    (N : ℕ) (I : MaximalSpectrum A) : A →ₐ[ℝ] maximalPowerFactor N I :=
  Ideal.Quotient.mkₐ ℝ (I.asIdeal^N)

/-- CRT decomposition of a finite real algebra into the maximal-ideal power
quotients. Unlike modding out the radical, this retains all nilpotents. -/
theorem finite_real_algebra_maximal_power_decomp {A : Type*}
    [CommRing A] [Algebra ℝ A] [Module.Finite ℝ A] :
    ∃ N : ℕ, 0 < N ∧ ∃ E : A ≃ₐ[ℝ] (∀ I : MaximalSpectrum A, maximalPowerFactor N I),
      ∀ a I, E a I = maximalPowerFactorMap N I a := by
  classical
  let _ : IsArtinianRing A := isArtinian_of_tower ℝ (inferInstance : IsArtinian ℝ A)
  obtain ⟨n,hn⟩ := IsArtinianRing.isNilpotent_nilradical (R := A)
  let N := n+1
  have hN : nilradical A ^ N = 0 := by rw [show N=n+1 from rfl,pow_succ,hn,zero_mul]
  let J (I : MaximalSpectrum A) := I.asIdeal ^ N
  have hJ : (⨅ I, J I) = ⊥ := by
    change (⨅ I : MaximalSpectrum A, I.asIdeal^N) = _
    rw [← IsArtinianRing.nilradical_pow_eq_iInf, hN]
    rfl
  let f : A →ₐ[ℝ] (∀ I : MaximalSpectrum A, maximalPowerFactor N I) :=
    AlgHom.pi (fun I : MaximalSpectrum A => maximalPowerFactorMap N I)
  have hf_inj : Function.Injective f := by
    apply (RingHom.injective_iff_ker_eq_bot f.toRingHom).mpr
    apply le_antisymm _ bot_le
    intro a ha
    have ha' : f a = 0 := ha
    rw [← hJ,Ideal.mem_iInf]
    intro i
    have h := congrFun ha' i
    exact Ideal.Quotient.eq_zero_iff_mem.mp h
  have hf_surj : Function.Surjective f := by
    intro y
    have hC : Pairwise (Function.onFun IsCoprime J) :=
      fun i j hij => (MaximalSpectrum.isCoprime_of_ne hij).pow
    obtain ⟨z,hz⟩ := Ideal.quotientInfToPiQuotient_surj hC y
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective z
    refine ⟨a,?_⟩
    rw [Ideal.quotientInfToPiQuotient_mk] at hz
    exact hz
  exact ⟨N,by dsimp [N]; omega, AlgEquiv.ofBijective f ⟨hf_inj,hf_surj⟩,fun a i => rfl⟩

def maximalPowerResidueMap {A : Type*} [CommRing A] [Algebra ℝ A]
    (N : ℕ) (hN : N ≠ 0) (I : MaximalSpectrum A) :
    maximalPowerFactor N I →ₐ[ℝ] (A ⧸ I.asIdeal) :=
  Ideal.Quotient.factorₐ ℝ (Ideal.pow_le_self hN)

theorem maximalPowerResidueMap_surjective {A : Type*} [CommRing A] [Algebra ℝ A]
    (N : ℕ) (hN : N ≠ 0) (I : MaximalSpectrum A) :
    Function.Surjective (maximalPowerResidueMap N hN I) :=
  Ideal.Quotient.factor_surjective (Ideal.pow_le_self hN)

theorem maximalPowerResidueMap_kernel_nilpotent {A : Type*} [CommRing A] [Algebra ℝ A]
    (N : ℕ) (hN : N ≠ 0) (I : MaximalSpectrum A) (x : maximalPowerFactor N I)
    (hx : maximalPowerResidueMap N hN I x = 0) : IsNilpotent x := by
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [maximalPowerResidueMap, Ideal.Quotient.factorₐ_apply_mk] at hx
  refine ⟨N,?_⟩
  rw [← map_pow]
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_mem_pow (Ideal.Quotient.eq_zero_iff_mem.mp hx) N)

theorem finite_real_residue_is_real_or_complex {A : Type*} [CommRing A] [Algebra ℝ A]
    [Module.Finite ℝ A] (I : MaximalSpectrum A) :
    Nonempty ((A ⧸ I.asIdeal) ≃ₐ[ℝ] ℝ) ∨ Nonempty ((A ⧸ I.asIdeal) ≃ₐ[ℝ] ℂ) := by
  let _ := Ideal.Quotient.field I.asIdeal
  let _ : Module.Finite ℝ (A ⧸ I.asIdeal) :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ ℝ I.asIdeal).toLinearMap Ideal.Quotient.mk_surjective
  exact Real.nonempty_algEquiv_or _

end Vienna14
#print axioms Vienna14.finite_real_algebra_maximal_power_decomp
#print axioms Vienna14.finite_real_residue_is_real_or_complex

