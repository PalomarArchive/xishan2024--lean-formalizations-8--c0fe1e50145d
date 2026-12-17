module
public import Vienna14.LocalTraceBlocks
@[expose] public section
noncomputable section
namespace Vienna14
/-- Newton correction of a lift whose squared error is nilpotent. Each step
squares the error and leaves its complex residue unchanged. -/
theorem complex_unit_lift_of_nilpotent_kernel {A : Type*} [CommRing A] [Algebra ℝ A]
    (χ : A →ₐ[ℝ] ℂ) (a : A) (ha : χ a = Complex.I)
    (hnil : IsNilpotent (a^2+1)) :
    ∃ b : A, b^2 = -1 ∧ χ b = Complex.I := by
  obtain ⟨n,hn⟩ := hnil
  induction n generalizing a with
  | zero =>
      have h10 : (1:A) = 0 := by simpa using hn
      let _ : Subsingleton A := subsingleton_of_zero_eq_one h10.symm
      exact ⟨a,Subsingleton.elim _ _,ha⟩
  | succ n ih =>
      cases n with
      | zero =>
          refine ⟨a, ?_, ha⟩
          simpa [pow_one,add_eq_zero_iff_neg_eq] using (neg_eq_of_add_eq_zero_left
            (show a^2+1 = 0 by simpa using hn)).symm
      | succ n =>
          let t := a^2+1
          let c := algebraMap ℝ A (1/2)
          have hc : c+c = 1 := by rw [← map_add]; norm_num
          let b := a*(1+c*t)
          have hb : χ b = Complex.I := by
            simp [b,t,ha,Complex.I_sq]
          have hrew : b^2+1 = t^2*(1+c*c*(t-1)) := by
            have ha' : a^2 = t-1 := by simp [t]
            calc
              b^2+1 = (t-1)*(1+c*t)^2+1 := by simp only [b,mul_pow]; rw [ha']
              _ = t^2*(1+c*c*(t-1)) := by
                linear_combination (t*(t-1))*hc
          apply ih b hb
          rw [hrew,mul_pow,← pow_mul]
          have H : t^(2*(n+1)) = 0 := pow_eq_zero_of_le (by omega) hn
          rw [H,zero_mul]

theorem complex_residue_has_algebra_section {A : Type*} [CommRing A] [Algebra ℝ A]
    (χ : A →ₐ[ℝ] ℂ) (hs : Function.Surjective χ)
    (hχ : ∀ a, χ a = 0 → IsNilpotent a) :
    ∃ j : ℂ →ₐ[ℝ] A, χ.comp j = AlgHom.id ℝ ℂ := by
  obtain ⟨a,ha⟩ := hs Complex.I
  obtain ⟨b,hb,hχb⟩ := complex_unit_lift_of_nilpotent_kernel χ a ha
    (hχ _ (by simp [ha, Complex.I_sq]))
  have hb' : b*b = -1 := by simpa [pow_two] using hb
  let j := Complex.lift ⟨b,hb'⟩
  refine ⟨j,Complex.algHom_ext ?_⟩
  change χ (Complex.liftAux b hb' Complex.I) = Complex.I
  rw [Complex.liftAux_apply_I,hχb]

attribute [-instance] Module.complexToReal IsScalarTower.complexToReal in
/-- A complex residue of a finite real algebra with nilpotent kernel has
a positive integer local trace weight; no separability of the local algebra
itself is required. -/
theorem trace_complex_residue_with_nilpotents {A : Type*} [CommRing A] [Algebra ℝ A]
    [Module.Finite ℝ A] (χ : A →ₐ[ℝ] ℂ) (hs : Function.Surjective χ)
    (hχ : ∀ a, χ a = 0 → IsNilpotent a) :
    ∃ m : ℕ, 0 < m ∧ ∀ Q u v : A,
      Algebra.trace ℝ A (Q*u*v) = 2*(m:ℝ)*(χ Q*χ u*χ v).re := by
  have hfin : Module.Finite ℝ A := inferInstance
  obtain ⟨j,hj⟩ := complex_residue_has_algebra_section χ hs hχ
  let _ : Algebra ℂ A := j.toRingHom.toAlgebra
  let _ : IsScalarTower ℝ ℂ A := IsScalarTower.of_algebraMap_eq (fun r => (j.commutes r).symm)
  let _ : Module.Finite ℂ A := Module.Finite.of_restrictScalars_finite ℝ ℂ A (hM := hfin)
  have hm (z : ℂ) : χ ((algebraMap ℂ A) z) = z := congrArg (fun f : ℂ →ₐ[ℝ] ℂ => f z) hj
  let χ' : A →ₐ[ℂ] ℂ :=
    { χ.toRingHom with
      commutes' := by intro z; exact hm z }
  let _ : Nontrivial A := Function.Surjective.nontrivial hs
  refine ⟨Module.finrank ℂ A,Module.finrank_pos,fun Q u v => ?_⟩
  exact trace_complex_local_form χ' hχ Q u v

theorem trace_real_residue_with_nilpotents {A : Type*} [CommRing A] [Algebra ℝ A]
    [Module.Finite ℝ A] (χ : A →ₐ[ℝ] ℝ) (hχ : ∀ a, χ a = 0 → IsNilpotent a) :
    ∃ m : ℕ, 0 < m ∧ ∀ Q u v : A,
      Algebra.trace ℝ A (Q*u*v) = (m:ℝ)*χ Q*χ u*χ v := by
  have hs : Function.Surjective χ := fun r => ⟨algebraMap ℝ A r,by simp⟩
  let _ : Nontrivial A := Function.Surjective.nontrivial hs
  exact ⟨Module.finrank ℝ A,Module.finrank_pos,trace_real_local_form χ hχ⟩

end Vienna14
#print axioms Vienna14.trace_complex_residue_with_nilpotents

