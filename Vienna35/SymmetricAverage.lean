module
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Perm

@[expose] public section
namespace Vienna35

open scoped BigOperators

variable {G X : Type*} [Group G] [Fintype G]

/-- Average a function over the changes of coordinates given by a finite group. -/
noncomputable def orbitAverage (act : G → X → X) (f : X → ℂ) (x : X) : ℂ :=
  (Fintype.card G : ℂ)⁻¹ * ∑ g : G, f (act g x)

theorem orbitAverage_fixed (act : G → X → X) (f : X → ℂ)
    (hf : ∀ g x, f (act g x) = f x) : orbitAverage act f = f := by
  classical
  have hn : (Fintype.card G : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  funext x
  simp only [orbitAverage, hf, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀ hn, one_mul]

theorem orbitAverage_invariant (act : G → X → X)
    (hmul : ∀ g h x, act g (act h x) = act (g * h) x)
    (f : X → ℂ) (h : G) (x : X) :
    orbitAverage act f (act h x) = orbitAverage act f x := by
  classical
  simp only [orbitAverage, hmul]
  congr 1
  exact Equiv.sum_comp (Equiv.mulRight h) (fun g => f (act g x))

theorem orbitAverage_idempotent (act : G → X → X)
    (hmul : ∀ g h x, act g (act h x) = act (g * h) x) (f : X → ℂ) :
    orbitAverage act (orbitAverage act f) = orbitAverage act f :=
  orbitAverage_fixed act _ (orbitAverage_invariant act hmul f)

theorem exists_orbitAverage_eq_iff (act : G → X → X)
    (hmul : ∀ g h x, act g (act h x) = act (g * h) x) (v : X → ℂ) :
    (∃ f, orbitAverage act f = v) ↔ ∀ g x, v (act g x) = v x := by
  constructor
  · rintro ⟨f, rfl⟩
    exact orbitAverage_invariant act hmul f
  · intro hv
    exact ⟨v, orbitAverage_fixed act v hv⟩

/-- The finite-group average is self-adjoint for the counting pairing. -/
theorem orbitAverage_pair [Fintype X] (act : G → X → X)
    (hone : ∀ x, act 1 x = x)
    (hmul : ∀ g h x, act g (act h x) = act (g * h) x)
    (f b : X → ℂ) :
    (∑ x, orbitAverage act f x * b x) = ∑ x, f x * orbitAverage act b x := by
  classical
  let e (g : G) : X ≃ X :=
    ⟨act g, act g⁻¹,
      fun x => by rw [hmul, inv_mul_cancel, hone],
      fun x => by rw [hmul, mul_inv_cancel, hone]⟩
  have swap (g : G) :
      (∑ x, f (act g x) * b x) = ∑ x, f x * b (act g⁻¹ x) := by
    have h := Equiv.sum_comp (e g) (fun x => f x * b (act g⁻¹ x))
    change (∑ x, f (act g x) * b (act g⁻¹ (act g x))) =
      ∑ x, f x * b (act g⁻¹ x) at h
    simpa only [hmul, inv_mul_cancel, hone] using h
  calc
    _ = (Fintype.card G : ℂ)⁻¹ * ∑ g : G, ∑ x, f (act g x) * b x := by
      simp only [orbitAverage, mul_assoc, Finset.sum_mul, ← Finset.mul_sum]
      congr 1
      exact Finset.sum_comm
    _ = (Fintype.card G : ℂ)⁻¹ * ∑ g : G, ∑ x, f x * b (act g x) := by
      simp_rw [swap]
      congr 1
      exact Equiv.sum_comp (Equiv.inv G) (fun g => ∑ x, f x * b (act g x))
    _ = _ := by
      simp only [orbitAverage, mul_left_comm (f _) ((Fintype.card G : ℂ)⁻¹), ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]

variable {ι S A : Type*}

/-- Global replica permutation, applied identically on every site. -/
def replicaAct (p : Equiv.Perm ι) (w : S → ι → A) : S → ι → A :=
  fun s i => w s (p.symm i)

theorem replicaAct_mul (p q : Equiv.Perm ι) (w : S → ι → A) :
    replicaAct p (replicaAct q w) = replicaAct (p * q) w := rfl

noncomputable def symmetricAverage [Fintype ι] (f : (S → ι → A) → ℂ) :
    (S → ι → A) → ℂ := by
  classical
  exact orbitAverage replicaAct f

open scoped Classical in
theorem range_symmetricAverage [Fintype ι] (v : (S → ι → A) → ℂ) :
    (∃ f, symmetricAverage f = v) ↔
      ∀ (p : Equiv.Perm ι) w, v (replicaAct p w) = v w :=
  exists_orbitAverage_eq_iff replicaAct replicaAct_mul v

#print axioms Vienna35.orbitAverage_pair
#print axioms Vienna35.range_symmetricAverage
end Vienna35
