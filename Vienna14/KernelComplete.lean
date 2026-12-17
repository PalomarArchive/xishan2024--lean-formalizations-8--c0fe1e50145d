module
public import Vienna14.DescentStack
public import Mathlib.LinearAlgebra.Basis.VectorSpace

@[expose] public section
namespace Vienna14
open Matrix
open scoped BigOperators Matrix InnerProductSpace

/-- Complete an independent prefix using a basis of a complementary
subspace. Its number of added columns is the exact rank difference. -/
theorem exists_span_complement_family {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] {s : ℕ} (x : Fin s → V)
    (hx : LinearIndependent ℂ x) :
    ∃ y : Fin (Module.finrank ℂ V - s) → V,
      Submodule.span ℂ (Set.range x ∪ Set.range y) = ⊤ := by
  let U := Submodule.span ℂ (Set.range x)
  obtain ⟨W,hW⟩ := U.exists_isCompl
  have hdim := Submodule.finrank_add_eq_of_isCompl hW
  have hd : Module.finrank ℂ U = s := by simpa [U] using finrank_span_eq_card hx
  have hdW : Module.finrank ℂ W = Module.finrank ℂ V - s := by omega
  let b := (Module.finBasis ℂ W).reindex (finCongr hdW)
  let y := W.subtype ∘ b
  have hy : Submodule.span ℂ (Set.range y) = W := by
    rw [show Set.range y = W.subtype '' Set.range b from Set.range_comp _ _,
      ← Submodule.map_span, b.span_eq, Submodule.map_top, Submodule.range_subtype]
  exact ⟨y, by rw [Submodule.span_union, hy]; exact hW.sup_eq_top⟩

/-- Kernel completion in the exact block layout needed by the descent proof. -/
theorem exists_descent_C {p m k s h : ℕ}
    (R : Fin m → Frame p k) (B : Fin m → Frame k s)
    (hd : Module.finrank ℂ (Matrix.toEuclideanLin (stackR R)).ker = h)
    (hm : ∀ i, euclideanColumn (rowStack B) i ∈
      (Matrix.toEuclideanLin (stackR R)).ker)
    (hi : LinearIndependent ℂ (euclideanColumn (rowStack B))) :
    ∃ C : Fin m → Frame k (h-s),
      (Matrix.toEuclideanLin (stackR R)).ker = Submodule.span ℂ
        (Set.range (euclideanColumn (rowStack B)) ∪ Set.range (euclideanColumn (rowStack C))) := by
  let K := (Matrix.toEuclideanLin (stackR R)).ker
  let x (i : Fin s) : K := ⟨euclideanColumn (rowStack B) i, hm i⟩
  have hx : LinearIndependent ℂ x := by
    rw [Fintype.linearIndependent_iff] at hi ⊢
    intro a he i
    apply hi a _ i
    have hE := congrArg K.subtype he
    rw [map_sum, map_zero] at hE
    simp_rw [map_smul] at hE
    exact hE
  obtain ⟨y, hy⟩ := exists_span_complement_family x hx
  have hdK : Module.finrank ℂ K = h := hd
  let z (i : Fin (h-s)) : K := y ((finCongr (congrArg (fun n => n - s) hdK)).symm i)
  have hz : Set.range z = Set.range y := by
    ext q
    constructor
    · rintro ⟨i,rfl⟩
      exact ⟨_,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨(finCongr (congrArg (fun n => n - s) hdK)) i, by simp [z]⟩
  let C (j : Fin m) (i : Fin k) (l : Fin (h-s)) : ℂ := (z l).val (j,i)
  have he (i : Fin (h-s)) : euclideanColumn (rowStack C) i = (z i).val := by
    rfl
  have hC : Set.range (euclideanColumn (rowStack C)) = K.subtype '' Set.range z := by
    rw [← Set.range_comp]
    rfl
  have hB : Set.range (euclideanColumn (rowStack B)) = K.subtype '' Set.range x := by
    rw [← Set.range_comp]
    rfl
  refine ⟨C, ?_⟩
  rw [hB, hC, hz, ← Set.image_union, ← Submodule.map_span, hy, Submodule.map_top,
    Submodule.range_subtype]

end Vienna14
#print axioms Vienna14.exists_span_complement_family
#print axioms Vienna14.exists_descent_C

