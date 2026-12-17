module
public import Vienna14.TwoErrorExactExamples
public import Mathlib.LinearAlgebra.Matrix.StdBasis

@[expose] public section
namespace Vienna14
open Matrix
open scoped BigOperators Matrix

noncomputable def coordProj {n : ℕ} (i : Fin n) : Square n := Matrix.single i i 1

theorem coordProj_eq_diagonal {n : ℕ} (i : Fin n) :
    coordProj i = Matrix.diagonal (Pi.single i (1 : ℂ)) := by
  ext a b
  by_cases hab : a = b
  · subst b
    by_cases h : a = i
    · simp [coordProj,Matrix.single,h]
    · simp [coordProj,Matrix.single,h,Ne.symm h]
  · simp [coordProj,Matrix.single,Matrix.diagonal_apply,Pi.single_apply,hab,eq_comm]
    rintro rfl rfl
    exact hab rfl

theorem coordProj_sum (n : ℕ) : (∑ i, coordProj i) = (1 : Square n) := by
  ext a b
  by_cases h : a = b
  · subst b
    simp [coordProj_eq_diagonal,Matrix.sum_apply,Pi.single_apply]
  · simp [coordProj_eq_diagonal,Matrix.sum_apply,Matrix.one_apply,Matrix.diagonal_apply,h]

theorem coordProj_rank_le_one {n : ℕ} (i : Fin n) : (coordProj i).rank ≤ 1 := by
  classical
  rw [coordProj_eq_diagonal, Matrix.rank_diagonal]
  let f : {a : Fin n // (Pi.single (M := fun _ : Fin n => ℂ) i (1 : ℂ)) a ≠ 0} → Unit := fun _ => ()
  have hf : Function.Injective f := by
    intro x y _
    apply Subtype.ext
    have hx : x.val = i := by simpa [Pi.single_apply] using x.2
    have hy : y.val = i := by simpa [Pi.single_apply] using y.2
    exact hx.trans hy.symm
  simpa using Fintype.card_le_of_injective f hf

theorem coordProj_idempotent {n : ℕ} (i : Fin n) : (coordProj i)ᴴ * coordProj i = coordProj i := by
  simp [coordProj_eq_diagonal,Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal,
    Pi.single_apply, apply_ite (star : ℂ → ℂ)]

theorem exists_manyErrorUnits {n e : ℕ} (hn : n ≤ e) (he : e ≤ n*n) :
    ∃ A : Fin e → Square n, LinearIndependent ℂ A ∧ ∀ i, coordProj i ∈ Set.range A := by
  classical
  let f : Fin n ↪ (Fin n × Fin n) := ⟨fun i => (i,i),fun _ _ h => congrArg Prod.fst h⟩
  let s := Finset.univ.map f
  have hs : s.card ≤ e := by simpa [s] using hn
  have ht : e ≤ (Finset.univ : Finset (Fin n × Fin n)).card := by simpa using he
  obtain ⟨u,hsu,_,huc⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ s) hs ht
  let j : Fin e ≃ u := Fintype.equivOfCardEq (by rw [Fintype.card_fin,Fintype.card_coe,huc])
  let A : Fin e → Square n := fun a => Matrix.stdBasis ℂ (Fin n) (Fin n) (j a).val
  refine ⟨A,(Matrix.stdBasis ℂ (Fin n) (Fin n)).linearIndependent.comp _
    (Subtype.val_injective.comp j.injective),?_⟩
  intro i
  have hi : (i,i) ∈ u := hsu (Finset.mem_map.mpr ⟨i,Finset.mem_univ i,rfl⟩)
  refine ⟨j.symm ⟨(i,i),hi⟩,?_⟩
  simp [A,Matrix.stdBasis_eq_single,coordProj]

theorem exactGuaranteedCode_manyErrors {n e : ℕ} (hn0 : 0 < n) (hn : n ≤ e) (he : e ≤ n*n) :
    ExactGuaranteedCode n e 1 := by
  constructor
  · intro A
    let i : Fin n := ⟨0,hn0⟩
    let X : Frame n 1 := fun a _ => if a = i then 1 else 0
    refine ⟨X,?_,rankOneFrame_corrects X _⟩
    unfold Isometry
    ext a b
    fin_cases a
    fin_cases b
    change (∑ k : Fin n, star (if k = i then (1 : ℂ) else 0) * (if k = i then 1 else 0)) = 1
    simp [mul_ite, apply_ite (star : ℂ → ℂ)]
  · obtain ⟨A,hA,hP⟩ := exists_manyErrorUnits hn he
    refine ⟨A,hA,?_⟩
    intro j X hX hCX
    refine block_upper_rank coordProj (coordProj_sum n) ?_ coordProj_rank_le_one hX hCX
    intro i
    have hi : coordProj i ∈ Submodule.span ℂ (Set.range A) := Submodule.subset_span (hP i)
    exact Submodule.subset_span (Or.inr ⟨coordProj i,hi,coordProj i,hi,(coordProj_idempotent i).symm⟩)

#print axioms exactGuaranteedCode_manyErrors
end Vienna14
