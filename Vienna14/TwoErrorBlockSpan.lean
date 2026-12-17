module
public import Vienna14.TwoErrorBlocks

@[expose] public section
namespace Vienna14
open scoped BigOperators Matrix
open Matrix

noncomputable def twoErrorProduct {n : ℕ} (g : Fin n → Fin 5) (a b : Fin 2) : Square n :=
  (twoErrorA g a)ᴴ * twoErrorA g b

theorem twoErrorProduct_apply {n : ℕ} (g : Fin n → Fin 5) (a b : Fin 2) (i j : Fin n) :
    twoErrorProduct g a b i j = if i = j then
      star (if a = 0 then (twoErrorLabel (g i)).1 else (twoErrorLabel (g i)).2) *
      (if b = 0 then (twoErrorLabel (g i)).1 else (twoErrorLabel (g i)).2) else 0 := by
  by_cases hij : i = j
  · subst j
    simp [twoErrorProduct,twoErrorA,Matrix.diagonal_conjTranspose,Matrix.diagonal_apply]
  · simp [twoErrorProduct,twoErrorA,Matrix.diagonal_conjTranspose,Matrix.diagonal_apply,hij]

theorem twoError_proj_three {n : ℕ} (g : Fin n → Fin 5) :
    twoErrorProj g 3 = (1/2 : ℂ) • (twoErrorProduct g 0 1 + twoErrorProduct g 1 0) := by
  ext i j
  by_cases hij : i = j
  · subst j
    generalize he : g i = b
    fin_cases b <;> simp [twoErrorProj,twoErrorProduct_apply,twoErrorLabel,he,smul_eq_mul] <;> ring
  · simp [twoErrorProj,twoErrorProduct_apply,hij]

theorem twoError_proj_four {n : ℕ} (g : Fin n → Fin 5) :
    twoErrorProj g 4 = (-(1/2 : ℂ) * Complex.I) •
      (twoErrorProduct g 0 1 - twoErrorProduct g 1 0) := by
  ext i j
  by_cases hij : i = j
  · subst j
    generalize he : g i = b
    fin_cases b <;> simp [twoErrorProj,twoErrorProduct_apply,twoErrorLabel,he,smul_eq_mul] <;>
      ring_nf; simp [Complex.I_sq]
  · simp [twoErrorProj,twoErrorProduct_apply,hij]

theorem twoError_prod_diag_zero {n : ℕ} (g : Fin n → Fin 5) :
    twoErrorProduct g 0 0 = twoErrorProj g 1 + twoErrorProj g 3 + twoErrorProj g 4 := by
  ext i j
  by_cases hij : i = j
  · subst j
    generalize he : g i = b
    fin_cases b <;> simp [twoErrorProj,twoErrorProduct_apply,twoErrorLabel,he]
  · simp [twoErrorProj,twoErrorProduct_apply,hij]

theorem twoError_prod_diag_one {n : ℕ} (g : Fin n → Fin 5) :
    twoErrorProduct g 1 1 = twoErrorProj g 2 + twoErrorProj g 3 + twoErrorProj g 4 := by
  ext i j
  by_cases hij : i = j
  · subst j
    generalize he : g i = b
    fin_cases b <;> simp [twoErrorProj,twoErrorProduct_apply,twoErrorLabel,he,← pow_two]
  · simp [twoErrorProj,twoErrorProduct_apply,hij]

theorem twoError_proj_mem {n : ℕ} (g : Fin n → Fin 5) (b : Fin 5) :
    twoErrorProj g b ∈ productWithIdentitySpan (Submodule.span ℂ (Set.range (twoErrorA g))) := by
  let E := Submodule.span ℂ (Set.range (twoErrorA g))
  let S := productWithIdentitySpan E
  let P := twoErrorProj g
  have hm (i j : Fin 2) : twoErrorProduct g i j ∈ S :=
    Submodule.subset_span (Or.inr ⟨twoErrorA g i,
      Submodule.subset_span (Set.mem_range_self i),twoErrorA g j,
      Submodule.subset_span (Set.mem_range_self j),rfl⟩)
  have h3 : P 3 ∈ S := by dsimp [P]; rw [twoError_proj_three]; exact S.smul_mem _ (S.add_mem (hm _ _) (hm _ _))
  have h4 : P 4 ∈ S := by dsimp [P]; rw [twoError_proj_four]; exact S.smul_mem _ (S.sub_mem (hm _ _) (hm _ _))
  have h1 : P 1 ∈ S := by
    have he : P 1 = twoErrorProduct g 0 0 - P 3 - P 4 := by rw [twoError_prod_diag_zero]; abel
    rw [he]
    exact S.sub_mem (S.sub_mem (hm _ _) h3) h4
  have h2 : P 2 ∈ S := by
    have he : P 2 = twoErrorProduct g 1 1 - P 3 - P 4 := by rw [twoError_prod_diag_one]; abel
    rw [he]
    exact S.sub_mem (S.sub_mem (hm _ _) h3) h4
  have h0 : P 0 ∈ S := by
    have hunit : (1 : Square n) ∈ S := Submodule.subset_span (Or.inl (by simp))
    have h := twoErrorProj_sum g
    change ∑ b, P b = 1 at h
    rw [Fin.sum_univ_five] at h
    have he : P 0 = 1-P 1-P 2-P 3-P 4 := by rw [← h]; abel
    rw [he]
    exact S.sub_mem (S.sub_mem (S.sub_mem (S.sub_mem hunit h1) h2) h3) h4
  fin_cases b
  exacts [h0,h1,h2,h3,h4]

#print axioms twoError_proj_mem
end Vienna14
