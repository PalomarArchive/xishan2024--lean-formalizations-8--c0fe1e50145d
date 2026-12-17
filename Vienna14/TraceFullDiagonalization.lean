module
public import Vienna14.TraceArtinianFactors
public import Vienna14.TracePi
public import Vienna14.ComplexResidueLift
public import Vienna14.TraceDiagonalBlocks
@[expose] public section
noncomputable section
namespace Vienna14
open scoped BigOperators
structure RealTraceDecomposition (A : Type*) [CommRing A] [Algebra ℝ A] where
  tag : MaximalSpectrum A → Bool
  m : MaximalSpectrum A → ℕ
  positive : ∀ i, 0 < m i
  residue : A →ₐ[ℝ] ∀ i, RealResidueCarrier (tag i)
  surj : Function.Surjective residue
  ker_coord : ∀ i a, residue a i = 0 ↔ a ∈ i.asIdeal
  trace_eq : ∀ Q u v : A, ∀ [Fintype (MaximalSpectrum A)],
    Algebra.trace ℝ A (Q*u*v) = ∑ i,
      residueBilinearBlock (tag i) (m i) (residue Q i) (residue u i) (residue v i)

theorem finite_real_algebra_has_trace_decomposition {A : Type*}
    [CommRing A] [Algebra ℝ A] [Module.Finite ℝ A] :
    Nonempty (RealTraceDecomposition A) := by
  classical
  let _ : IsArtinianRing A := isArtinian_of_tower ℝ (inferInstance : IsArtinian ℝ A)
  obtain ⟨N,hN,E,hE⟩ := finite_real_algebra_maximal_power_decomp (A := A)
  let f (i : MaximalSpectrum A) := maximalPowerFactorMap N i
  let g (i : MaximalSpectrum A) := maximalPowerResidueMap N hN.ne' i
  let _ (i : MaximalSpectrum A) : Module.Finite ℝ (maximalPowerFactor N i) :=
    Module.Finite.of_surjective (f i).toLinearMap Ideal.Quotient.mk_surjective
  have hchoice (i : MaximalSpectrum A) :
      ∃ b : Bool, ∃ χ : maximalPowerFactor N i →ₐ[ℝ] RealResidueCarrier b,
        ∃ m : ℕ, 0 < m ∧ Function.Surjective χ ∧
          (∀ a, χ (f i a) = 0 ↔ a ∈ i.asIdeal) ∧
          ∀ Q u v : maximalPowerFactor N i,
            Algebra.trace ℝ (maximalPowerFactor N i) (Q*u*v) =
              residueBilinearBlock b m (χ Q) (χ u) (χ v) := by
    have hgf (a : A) : g i (f i a) = Ideal.Quotient.mk i.asIdeal a :=
      Ideal.Quotient.factorₐ_apply_mk ℝ (Ideal.pow_le_self hN.ne') a
    rcases finite_real_residue_is_real_or_complex i with hr|hc
    · obtain ⟨e⟩ := hr
      let χ : maximalPowerFactor N i →ₐ[ℝ] ℝ := e.toAlgHom.comp (g i)
      have hker (a) (ha : χ a = 0) : IsNilpotent a := by
        apply maximalPowerResidueMap_kernel_nilpotent N hN.ne' i a
        change g i a = 0
        apply e.injective
        rw [map_zero]
        exact ha
      obtain ⟨m,hm,ht⟩ := trace_real_residue_with_nilpotents χ hker
      refine ⟨false,χ,m,hm,e.surjective.comp (maximalPowerResidueMap_surjective N hN.ne' i),?_,ht⟩
      intro a
      change (e (g i (f i a)) = 0) ↔ a ∈ i.asIdeal
      rw [hgf]
      constructor
      · intro he
        apply Ideal.Quotient.eq_zero_iff_mem.mp
        apply e.injective
        rwa [map_zero]
      · intro ha
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha,map_zero]
    · obtain ⟨e⟩ := hc
      let χ : maximalPowerFactor N i →ₐ[ℝ] ℂ := e.toAlgHom.comp (g i)
      have hker (a) (ha : χ a = 0) : IsNilpotent a := by
        apply maximalPowerResidueMap_kernel_nilpotent N hN.ne' i a
        change g i a = 0
        apply e.injective
        rw [map_zero]
        exact ha
      have hs : Function.Surjective χ := e.surjective.comp (maximalPowerResidueMap_surjective N hN.ne' i)
      obtain ⟨m,hm,ht⟩ := trace_complex_residue_with_nilpotents χ hs hker
      refine ⟨true,χ,m,hm,hs,?_,ht⟩
      intro a
      change (e (g i (f i a)) = 0) ↔ a ∈ i.asIdeal
      rw [hgf]
      constructor
      · intro he
        apply Ideal.Quotient.eq_zero_iff_mem.mp
        apply e.injective
        rwa [map_zero]
      · intro ha
        rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha,map_zero]
  choose tag χ m hm hχ hker htrace using hchoice
  let π : A →ₐ[ℝ] (∀ i, RealResidueCarrier (tag i)) := AlgHom.pi (fun i => (χ i).comp (f i))
  have hπ : Function.Surjective π := by
    intro y
    choose a ha using fun i => hχ i (y i)
    obtain ⟨z,hz⟩ := E.surjective a
    refine ⟨z,?_⟩
    funext i
    change χ i (f i z) = y i
    rw [← hE, hz,ha]
  refine ⟨⟨tag,m,hm,π,hπ,hker,?_⟩⟩
  intro Q u v _
  rw [← Algebra.trace_eq_of_algEquiv E (Q*u*v), algebraTrace_finitePi]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hE]
  change Algebra.trace ℝ (maximalPowerFactor N i) (f i (Q*u*v)) = _
  simp only [map_mul]
  exact htrace i (f i Q) (f i u) (f i v)

theorem split_surjective_linearMap {A B : Type*} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup B] [Module ℝ B] (f : A →ₗ[ℝ] B) (hf : Function.Surjective f) :
    ∃ E : (B × f.ker) ≃ₗ[ℝ] A, ∀ z, f (E z) = z.1 := by
  obtain ⟨s,hs⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)
  have h (b : B) : f (s b) = b := LinearMap.congr_fun hs b
  let L : B × f.ker →ₗ[ℝ] A := s.coprod f.ker.subtype
  have hL (z : B × f.ker) : f (L z) = z.1 := by
    rw [show L z = s z.1 + (z.2:A) from rfl,map_add,h,LinearMap.mem_ker.mp z.2.2,add_zero]
  have hLinj : Function.Injective L := by
    intro x y he
    have h₁ : x.1 = y.1 := by rw [← hL x,← hL y,he]
    have h₂ : x.2 = y.2 := by
      apply Subtype.ext
      change s x.1 + (x.2:A) = s y.1 + (y.2:A) at he
      rw [h₁] at he
      exact add_left_cancel he
    exact Prod.ext h₁ h₂
  have hLsurj : Function.Surjective L := by
    intro x
    have hx : x - s (f x) ∈ f.ker := LinearMap.mem_ker.mpr (by rw [map_sub,h,sub_self])
    refine ⟨(f x,⟨x - s (f x),hx⟩),?_⟩
    change s (f x) + (x - s (f x)) = x
    abel
  exact ⟨LinearEquiv.ofBijective L ⟨hLinj,hLsurj⟩,hL⟩

/-- The full nonreduced trace form splits into supported residue coordinates
and a zero block. Each real residue contributes one scalar weight, and a
complex residue contributes a canceling positive/negative pair. -/
theorem RealTraceDecomposition.diagonalize {A : Type*} [CommRing A] [Algebra ℝ A]
    [Fintype (MaximalSpectrum A)] (D : RealTraceDecomposition A) (Q : A) :
    ∃ E : (((Sigma fun i : MaximalSpectrum A => Fin (RealResidueDim (D.tag i))) → ℝ) ×
        D.residue.toLinearMap.ker) ≃ₗ[ℝ] A,
      ∀ u v, Algebra.trace ℝ A (Q*E u*E v) =
        ∑ j : Sigma (fun i : MaximalSpectrum A => Fin (RealResidueDim (D.tag i))),
          residueWeights (D.tag j.1) (D.m j.1) (D.residue Q j.1) j.2 * u.1 j*v.1 j := by
  classical
  let J (i : MaximalSpectrum A) := Fin (RealResidueDim (D.tag i))
  let B := (∀ i : MaximalSpectrum A, RealResidueCarrier (D.tag i))
  choose e he using fun i : MaximalSpectrum A =>
    residueBilinearBlock_diagonalize (D.tag i) (D.m i) (D.residue Q i)
  let C : ((Sigma J) → ℝ) ≃ₗ[ℝ] B :=
    (LinearEquiv.piCurry ℝ (fun (i : MaximalSpectrum A) (_ : J i) => ℝ)).trans
      (LinearEquiv.piCongrRight e)
  obtain ⟨L,hL⟩ := split_surjective_linearMap D.residue.toLinearMap D.surj
  let E := (C.prodCongr (LinearEquiv.refl ℝ _)).trans L
  refine ⟨E,fun u v => ?_⟩
  have hE (z : ((Sigma J) → ℝ) × D.residue.toLinearMap.ker) (i : MaximalSpectrum A) :
      D.residue (E z) i = e i (fun j => z.1 ⟨i,j⟩) := by
    exact congrFun (hL (C z.1,z.2)) i
  rw [D.trace_eq,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i hi
  rw [hE,hE,he]

end Vienna14

#print axioms Vienna14.finite_real_algebra_has_trace_decomposition
#print axioms Vienna14.RealTraceDecomposition.diagonalize
