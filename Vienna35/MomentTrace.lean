module
public import Vienna35.PermutationTrace
public import Vienna35.SymmetricAverage

@[expose] public section
namespace Vienna35
open scoped BigOperators Classical
variable {ι S A : Type*} [Fintype S] [Fintype ι] [Fintype A]

noncomputable def complexSitePerm (ps : S → Equiv.Perm ι) :
    Matrix (S → ι → A) (S → ι → A) ℂ :=
  (sitePermMatrix ps).map (Int.castRingHom ℂ)

theorem complexSitePerm_apply (ps : S → Equiv.Perm ι) (w v : S → ι → A) :
    complexSitePerm ps w v = if v = (fun s i => w s (ps s i)) then 1 else 0 := by
  have he : (∀ s i, w s (ps s i) = v s i) ↔ v = (fun s i => w s (ps s i)) := by
    constructor
    · intro h; funext s i; exact (h s i).symm
    · rintro rfl; exact fun _ _ => rfl
  simp [complexSitePerm, sitePermMatrix, he, apply_ite]

theorem complexSitePerm_mulVec (ps : S → Equiv.Perm ι) (f : (S → ι → A) → ℂ)
    (w : S → ι → A) :
    (complexSitePerm ps).mulVec f w = f (fun s i => w s (ps s i)) := by
  simp [Matrix.mulVec, dotProduct, complexSitePerm_apply, ite_mul]

/-- The symmetric projector as the group average of replica matrices. -/
noncomputable def symmetricMatrix : Matrix (S → ι → A) (S → ι → A) ℂ :=
  (Fintype.card (Equiv.Perm ι) : ℂ)⁻¹ •
    ∑ p : Equiv.Perm ι, complexSitePerm (fun _ => p)

theorem symmetricMatrix_mulVec (f : (S → ι → A) → ℂ) :
    (symmetricMatrix : Matrix (S → ι → A) (S → ι → A) ℂ).mulVec f =
      symmetricAverage f := by
  funext w
  rw [symmetricMatrix, Matrix.smul_mulVec, Matrix.sum_mulVec]
  simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, complexSitePerm_mulVec,
    symmetricAverage, orbitAverage]
  congr 1
  exact Equiv.sum_comp (Equiv.inv (Equiv.Perm ι)) (fun p => f (replicaAct p w))

theorem complexSitePerm_mul (ps qs : S → Equiv.Perm ι) :
    complexSitePerm (A := A) ps * complexSitePerm qs =
      complexSitePerm (fun s => ps s * qs s) := by
  simp only [complexSitePerm, ← Matrix.map_mul]
  rw [sitePermMatrix_mul]

theorem trace_complexSitePerm (ps : S → Equiv.Perm ι) :
    (complexSitePerm (A := A) ps).trace =
      ∏ s, (Fintype.card A : ℂ) ^ cycleCount (ps s) := by
  have h := congrArg (Int.castRingHom ℂ) (trace_sitePermMatrix (A := A) ps)
  simpa only [complexSitePerm, Matrix.trace, Matrix.diag, Matrix.map_apply, map_sum,
    map_prod, map_pow, Int.coe_castRingHom, Int.cast_natCast] using h

/-- Trace of the symmetrizer times an already-expanded weighted sum of local
replica permutations. No commutation assumption is used. -/
theorem trace_symmetric_weighted {U : Type*} [Fintype U]
    (σ : U → S → Equiv.Perm ι) (weight : U → ℂ) :
    ((symmetricMatrix : Matrix (S → ι → A) (S → ι → A) ℂ) *
      ∑ u, weight u • complexSitePerm (σ u)).trace =
    (Fintype.card (Equiv.Perm ι) : ℂ)⁻¹ *
      ∑ p : Equiv.Perm ι, ∑ u, weight u *
        ∏ s, (Fintype.card A : ℂ) ^ cycleCount (p * σ u s) := by
  simp only [symmetricMatrix, Matrix.smul_mul, Matrix.sum_mul, Matrix.mul_sum,
    Matrix.mul_smul, complexSitePerm_mul, Matrix.trace_smul, Matrix.trace_sum,
    trace_complexSitePerm, smul_eq_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro u _
  ring

/-- Factorial and combined cycle exponent in the manuscript's normalization. -/
theorem trace_symmetric_weighted_factorial {U : Type*} [Fintype U]
    (σ : U → S → Equiv.Perm ι) (weight : U → ℂ) :
    ((symmetricMatrix : Matrix (S → ι → A) (S → ι → A) ℂ) *
      ∑ u, weight u • complexSitePerm (σ u)).trace =
    ((Fintype.card ι).factorial : ℂ)⁻¹ *
      ∑ p : Equiv.Perm ι, ∑ u, weight u *
        (Fintype.card A : ℂ) ^ (∑ s, cycleCount (p * σ u s)) := by
  have hh := trace_symmetric_weighted (A := A) σ weight
  calc
    _ = (Fintype.card (Equiv.Perm ι) : ℂ)⁻¹ *
      ∑ p : Equiv.Perm ι, ∑ u, weight u *
        ∏ s, (Fintype.card A : ℂ) ^ cycleCount (p * σ u s) := hh
    _ = _ := by
      rw [Fintype.card_perm]
      congr 1
      apply Finset.sum_congr rfl
      intro p _
      apply Finset.sum_congr rfl
      intro u _
      rw [Finset.prod_pow_eq_pow_sum]


#print axioms Vienna35.trace_symmetric_weighted_factorial
#print axioms Vienna35.symmetricMatrix_mulVec
#print axioms Vienna35.trace_symmetric_weighted
end Vienna35
