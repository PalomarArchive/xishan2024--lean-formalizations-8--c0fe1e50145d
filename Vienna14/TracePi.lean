module
public import Mathlib.RingTheory.Trace.Defs
public import Mathlib.Algebra.DirectSum.LinearMap
public import Vienna14.ReductionAtZero
@[expose] public section
noncomputable section
namespace Vienna14
open scoped BigOperators
def finitePiBasis {κ : Type*} [Fintype κ] {A : κ → Type*}
    [∀ i, AddCommGroup (A i)] [∀ i, Module ℝ (A i)] {I : κ → Type*}
    (b : ∀ i, Module.Basis (I i) ℝ (A i)) :
    Module.Basis (Sigma I) ℝ (∀ i, A i) :=
  (DFinsupp.basis b).map DFinsupp.linearEquivFunOnFintype

theorem finitePiBasis_repr {κ : Type*} [Fintype κ] {A : κ → Type*}
    [∀ i, AddCommGroup (A i)] [∀ i, Module ℝ (A i)] {I : κ → Type*}
    (b : ∀ i, Module.Basis (I i) ℝ (A i)) (x : ∀ i, A i)
    (i : κ) (j : I i) :
    (finitePiBasis b).repr x ⟨i,j⟩ = (b i).repr (x i) j := by
  simp [finitePiBasis,Module.Basis.map_repr,DFinsupp.basis]
  rfl

theorem finitePiBasis_apply {κ : Type*} [Fintype κ] [DecidableEq κ] {A : κ → Type*}
    [∀ i, AddCommGroup (A i)] [∀ i, Module ℝ (A i)] {I : κ → Type*}
    (b : ∀ i, Module.Basis (I i) ℝ (A i))
    (i : κ) (j : I i) : finitePiBasis b ⟨i,j⟩ = Pi.single i (b i j) := by
  classical
  apply (finitePiBasis b).repr.injective
  ext ⟨i',j'⟩
  rw [Module.Basis.repr_self,finitePiBasis_repr]
  by_cases hi : i' = i
  · subst i'
    simp [Finsupp.single_apply,Module.Basis.repr_self]
  · simp [hi]

theorem algebraTrace_finitePi {κ : Type*} [Fintype κ] {A : κ → Type*}
    [∀ i, CommRing (A i)] [∀ i, Algebra ℝ (A i)] [∀ i, Module.Finite ℝ (A i)]
    (x : ∀ i, A i) : Algebra.trace ℝ (∀ i, A i) x = ∑ i, Algebra.trace ℝ (A i) (x i) := by
  classical
  let b (i : κ) := Module.Free.chooseBasis ℝ (A i)
  let pb := finitePiBasis b
  rw [Algebra.trace_apply,LinearMap.trace_eq_matrix_trace ℝ pb,Matrix.trace,Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Algebra.trace_apply,LinearMap.trace_eq_matrix_trace ℝ (b i),Matrix.trace]
  apply Finset.sum_congr rfl
  intro j hj
  change (LinearMap.toMatrix (finitePiBasis b) (finitePiBasis b) ((Algebra.lmul ℝ _) x))
    ⟨i,j⟩ ⟨i,j⟩ = _
  simp only [Matrix.diag_apply,LinearMap.toMatrix_apply,finitePiBasis_repr,finitePiBasis_apply]
  simp [Algebra.lmul]

end Vienna14
#print axioms Vienna14.algebraTrace_finitePi

