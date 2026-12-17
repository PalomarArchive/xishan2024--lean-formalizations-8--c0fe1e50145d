module
public import Vienna35.Swap

@[expose] public section
namespace Vienna35
noncomputable section
open scoped BigOperators Classical

/-- The partial trace of the cross term between two bipartite vectors. -/
def crossReduction {A B : Type*} [Fintype B] (u v : A × B → ℂ) (a a' : A) : ℂ :=
  ∑ b : B, u (a,b) * star (v (a',b))

/-- Tensor corresponding retained and traced systems before superposing matched branches. -/
def coupledVector {J A B C D : Type*} [Fintype J]
    (w : J → ℂ) (u : J → A × B → ℂ) (v : J → C × D → ℂ) :
    (A × C) × (B × D) → ℂ :=
  fun x => ∑ j, w j * u j (x.1.1,x.2.1) * v j (x.1.2,x.2.2)

theorem crossReduction_coupledVector {J A B C D : Type*}
    [Fintype J] [Fintype B] [Fintype D]
    (w : J → ℂ) (u : J → A × B → ℂ) (v : J → C × D → ℂ) (a a' : A × C) :
    crossReduction (coupledVector w u v) (coupledVector w u v) a a' =
      ∑ j, ∑ k, (w j * star (w k)) *
        crossReduction (u j) (u k) a.1 a'.1 *
        crossReduction (v j) (v k) a.2 a'.2 := by
  let f (b : B) (d : D) (j k : J) :=
    w j * u j (a.1,b) * v j (a.2,d) *
      (star (v k (a'.2,d)) * (star (u k (a'.1,b)) * star (w k)))
  have hleft : crossReduction (coupledVector w u v) (coupledVector w u v) a a' =
      ∑ b : B, ∑ d : D, ∑ j : J, ∑ k : J, f b d j k := by
    simp only [crossReduction, coupledVector, Fintype.sum_prod_type, star_sum, star_mul, f]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [hleft]
  have hswap : (∑ b : B, ∑ d : D, ∑ j : J, ∑ k : J, f b d j k) =
      ∑ j : J, ∑ k : J, ∑ b : B, ∑ d : D, f b d j k := by
    simpa only [Fintype.sum_prod_type, Equiv.prodComm_apply, Prod.swap] using
      (Equiv.sum_comp (Equiv.prodComm (B × D) (J × J))
        (fun x : (J × J) × (B × D) => f x.2.1 x.2.2 x.1.1 x.1.2))
  rw [hswap]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro k _
  simp only [crossReduction]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro d _
  dsimp [f]
  ring

theorem crossReduction_coupling_eliminate {J A B C D : Type*}
    [Fintype J] [Fintype B] [Fintype D]
    (w : J → ℂ) (u : J → A × B → ℂ) (v : J → C × D → ℂ)
    (Q : C → C → ℂ)
    (hv : ∀ j k c c', crossReduction (v j) (v k) c c' = if j = k then Q c c' else 0)
    (a a' : A × C) :
    crossReduction (coupledVector w u v) (coupledVector w u v) a a' =
      (∑ j, w j * star (w j) * crossReduction (u j) (u j) a.1 a'.1) * Q a.2 a'.2 := by
  rw [crossReduction_coupledVector, Finset.sum_mul]
  simp [hv, mul_ite]

#print axioms Vienna35.crossReduction_coupling_eliminate
end
end Vienna35
