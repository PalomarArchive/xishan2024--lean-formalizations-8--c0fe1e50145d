module
public import Vienna14.BlockUpperRank

@[expose] public section
namespace Vienna14
open scoped BigOperators Matrix
open Matrix

noncomputable def twoErrorLabel (b : Fin 5) : ℂ × ℂ :=
  if b = 0 then (0,0) else if b = 1 then (1,0) else if b = 2 then (0,1)
  else if b = 3 then (1,1) else (1,Complex.I)

noncomputable def twoErrorA {n : ℕ} (g : Fin n → Fin 5) : Fin 2 → Square n :=
  fun a => diagonal (fun i => if a = 0 then (twoErrorLabel (g i)).1 else (twoErrorLabel (g i)).2)

noncomputable def twoErrorProj {n : ℕ} (g : Fin n → Fin 5) (b : Fin 5) : Square n :=
  diagonal (fun i => if g i = b then 1 else 0)

theorem twoErrorProj_sum {n : ℕ} (g : Fin n → Fin 5) : ∑ b, twoErrorProj g b = 1 := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [twoErrorProj,Matrix.sum_apply,Finset.sum_ite_eq,eq_comm]
  · simp [twoErrorProj,Matrix.sum_apply,Matrix.diagonal_apply,Matrix.one_apply,hij]

theorem twoErrorProj_rank {n : ℕ} (g : Fin n → Fin 5) (b : Fin 5) :
    (twoErrorProj g b).rank = Fintype.card {i // g i = b} := by
  classical
  rw [twoErrorProj, Matrix.rank_diagonal]
  let e : {i : Fin n // (if g i = b then (1 : ℂ) else 0) ≠ 0} ≃ {i // g i = b} :=
    { toFun := fun i => ⟨i.1,by simpa using i.2⟩
      invFun := fun i => ⟨i.1,by simp [i.2]⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Fintype.card_congr e

theorem twoErrorA_linearIndependent {n : ℕ} (g : Fin n → Fin 5)
    (h1 : ∃ i, g i = 1) (h2 : ∃ i, g i = 2) :
    LinearIndependent ℂ (twoErrorA g) := by
  obtain ⟨i,hi⟩ := h1
  obtain ⟨j,hj⟩ := h2
  rw [Fintype.linearIndependent_iff]
  intro v hv a
  have h0 := congrArg (fun M : Square n => M i i) hv
  have h1 := congrArg (fun M : Square n => M j j) hv
  fin_cases a
  · simpa [Fin.sum_univ_two, twoErrorA, twoErrorLabel, hi, smul_eq_mul] using h0
  · simpa [Fin.sum_univ_two, twoErrorA, twoErrorLabel, hj, smul_eq_mul] using h1

end Vienna14
