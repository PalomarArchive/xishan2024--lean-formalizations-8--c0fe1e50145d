module
public import Vienna35.FifteenBinaryDensity
public import Vienna35.OddCoupling

@[expose] public section
namespace Vienna35.Fifteen
noncomputable section
open Matrix
open scoped Matrix BigOperators

def branchCut15 (u : Fin 4 → BinaryConfig 15 → ℂ) (S : Finset (Fin 15))
    (x y : BinaryLocal S) : ℂ :=
  (1/4 : ℂ) * ∑ j, cutCross (u j) (u j) S x y

theorem binaryPartialTrace_outer {n : Nat} (u : BinaryConfig n → ℂ) (S : Finset (Fin n))
    (x y : BinaryLocal S) :
    binaryPartialTrace S x y (Matrix.of fun i j => u i * star (u j)) =
      cutCross u u S x y := by
  rfl

theorem branchCut15_eq (u : Fin 4 → BinaryConfig 15 → ℂ)
    (A : Matrix (BinaryConfig 15) (BinaryConfig 15) ℂ)
    (hA : ∀ x y, A x y = (1/4 : ℂ) * ∑ j, u j x * star (u j y))
    (S : Finset (Fin 15)) (x y : BinaryLocal S) :
    branchCut15 u S x y = binaryPartialTrace S x y A := by
  have he : A = (1/4 : ℂ) • ∑ j : Fin 4, Matrix.of (fun x y => u j x * star (u j y)) := by
    ext x y
    change A x y = (1/4 : ℂ) * (∑ j : Fin 4,
      (Matrix.of (fun x y => u j x * star (u j y)) : Matrix (BinaryConfig 15) (BinaryConfig 15) ℂ)) x y
    simpa only [Matrix.sum_apply,Matrix.of_apply] using hA x y
  rw [he,map_smul,map_sum,branchCut15,smul_eq_mul]
  simp only [binaryPartialTrace_outer]

/-- The manuscript's binary branch: averaging the two rank-four ensembles
is seven-uniform at every cut; each ensemble separately is seven-uniform
off the checked logical-coset exceptional set. -/
theorem binary15_actual_branches :
    ∃ u v : Fin 4 → BinaryConfig 15 → ℂ,
      (∀ S : Finset (Fin 15), S.card = 7 → ∀ x y : BinaryLocal S,
        (1/2 : ℂ) * (branchCut15 u S x y + branchCut15 v S x y) =
          if x=y then (1/128 : ℂ) else 0) ∧
      (∀ S : Finset (Fin 15), S.card = 7 → outsideEveryLogicalSupport S →
        ∀ x y : BinaryLocal S,
          branchCut15 u S x y = (if x=y then (1/128 : ℂ) else 0) ∧
          branchCut15 v S x y = (if x=y then (1/128 : ℂ) else 0)) := by
  obtain ⟨u,v,hu,hv⟩ := sigma15_rank_four_outerProducts
  refine ⟨u,v,?_,?_⟩
  · intro S hS x y
    rw [branchCut15_eq _ _ hu,branchCut15_eq _ _ hv,← map_add]
    rw [show (1/2 : ℂ) * _ = (1/2 : ℂ) • _ by rfl,← map_smul,
      sigma15_mean,sigma15_uniform S hS]
  · intro S hS ho x y
    rw [branchCut15_eq _ _ hu,branchCut15_eq _ _ hv]
    have hh := sigma15_split_uniform S hS ho x y
    rw [sigma15_uniform S hS] at hh
    exact hh

#print axioms Vienna35.Fifteen.binary15_actual_branches
end
end Vienna35.Fifteen
