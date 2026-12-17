module
public import Vienna35.OddCouplingTheorem
public import Vienna35.ThirteenLabelSchedule
public import Mathlib.LinearAlgebra.Matrix.Rank

@[expose] public section
namespace Vienna35
noncomputable section
open scoped BigOperators Classical

def branchSupport {T L : Type*} [Fintype T] [DecidableEq L] (lab : T → L) : Finset L :=
  Finset.univ.image lab

def branchMass {T L : Type*} [Fintype T] [DecidableEq L] (lab : T → L) (p : T → ℝ) (l : L) : ℝ :=
  ∑ t ∈ Finset.univ.filter (fun t => lab t = l), p t

theorem branchMass_nonneg {T L : Type*} [Fintype T] [DecidableEq L] (lab : T → L)
    {p : T → ℝ} (hp : ∀ t, 0 ≤ p t) (l : L) : 0 ≤ branchMass lab p l :=
  Finset.sum_nonneg fun t _ => hp t

theorem branch_sum {T L : Type*} [Fintype T] [DecidableEq L] (lab : T → L) (p : T → ℝ) (F : L → ℂ) :
    (∑ l : ↥(branchSupport lab), (branchMass lab p l : ℂ) * F l) =
    ∑ t, (p t : ℂ) * F (lab t) := by
  rw [← Finset.sum_subtype (branchSupport lab) (fun _ => Iff.rfl)
    (fun l => (branchMass lab p l : ℂ) * F l)]
  have h : ∀ t ∈ (Finset.univ : Finset T), lab t ∈ branchSupport lab :=
    fun t ht => Finset.mem_image.mpr ⟨t,ht,rfl⟩
  rw [← Finset.sum_fiberwise_of_maps_to h (f := fun t => (p t : ℂ) * F (lab t))]
  refine Finset.sum_congr rfl ?_
  intro l hl
  simp only [branchMass, Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl ?_
  intro t ht
  rw [(Finset.mem_filter.mp ht).2]

def sqrtMass (r : ℝ) : ℂ := (Real.sqrt r : ℂ)

theorem sqrtMass_sq (r : ℝ) (hr : 0 ≤ r) :
    sqrtMass r * star (sqrtMass r) = (r : ℂ) := by
  rw [sqrtMass, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul]
  congr 1
  nlinarith [Real.sq_sqrt hr]

/-- When multiple sample times choose an identical pure branch, combine
their probabilities before assigning orthogonal mother-state labels. -/
theorem compress_repeated_coupling_branches {T L : Type*} [Fintype T] [DecidableEq L] {n a : ℕ}
    (lab : T → L) (p : T → ℝ) (hp : ∀ t, 0 ≤ p t) (u : L → Config n a → ℂ)
    (h : CouplingEnsemble (u ∘ lab) (fun t => sqrtMass (p t))) :
    CouplingEnsemble (fun l : ↥(branchSupport lab) => u l)
      (fun l => sqrtMass (branchMass lab p l)) := by
  intro S hS x y
  specialize h S hS x y
  simp_rw [sqrtMass_sq _ (hp _), Function.comp_apply] at h
  simp_rw [sqrtMass_sq _ (branchMass_nonneg lab hp _)]
  rw [branch_sum lab p (fun l => cutCross (u l) (u l) S x y)]
  exact h

theorem exists_ame_from_repeated_branches {T L : Type*} [Fintype T] [DecidableEq L] {n a q : ℕ}
    (hn : Odd n) (ha : 0 < a) (hq : 0 < q) (lab : T → L) (p : T → ℝ)
    (hp : ∀ t, 0 ≤ p t) (u : L → Config n a → ℂ)
    (h : CouplingEnsemble (u ∘ lab) (fun t => sqrtMass (p t)))
    (hR : (branchSupport lab).card ≤ q)
    (hmother : ∃ v : Config (n+1) q → ℂ, AME v) :
    ∃ v : Config n (a*q) → ℂ, AME v := by
  obtain ⟨v,hv⟩ := hmother
  let e : ↥(branchSupport lab) ↪ Fin q :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe _)).toEmbedding.trans (Fin.castLEEmb hR)
  exact ⟨_, groupedCoupling_ame ha hq (joinedLastSite v)
    (lastSiteUniform_of_even_ame hn hv) e _ _ (compress_repeated_coupling_branches lab p hp u h)⟩

theorem manuscript_label6_support : (branchSupport Thirteen.label6).card = 24 :=
  Thirteen.label6_joint_branch_count

theorem manuscript_label12_support : (branchSupport Thirteen.label12).card = 12 :=
  Thirteen.label12_joint_branch_count

/-- The physical density matrix uses one outer product per distinct label,
even when the manuscript's implementation samples the same label repeatedly. -/
def branchDensity {T L X : Type*} [Fintype T]
    (lab : T → L) (p : T → ℝ) (u : L → X → ℂ) : Matrix X X ℂ :=
  fun x y => ∑ t, (p t : ℂ) * (u (lab t) x * star (u (lab t) y))

theorem branchDensity_rank {T L X : Type*} [Fintype T] [DecidableEq L] [Fintype X]
    (lab : T → L) (p : T → ℝ) (u : L → X → ℂ) :
    (branchDensity lab p u).rank ≤ (branchSupport lab).card := by
  let A : Matrix X ↥(branchSupport lab) ℂ :=
    fun x l => (branchMass lab p l : ℂ) * u l x
  let B : Matrix ↥(branchSupport lab) X ℂ := fun l y => star (u l y)
  have he : branchDensity lab p u = A * B := by
    ext x y
    rw [Matrix.mul_apply, branchDensity, ← branch_sum lab p (fun l => u l x * star (u l y))]
    apply Finset.sum_congr rfl
    intro l _
    simp only [A, B, mul_assoc]
  rw [he, ← Fintype.card_coe]
  exact (Matrix.rank_mul_le_left A B).trans (Matrix.rank_le_card_width A)

theorem exists_ame_from_label12 {q : ℕ} (hq : 12 ≤ q)
    (u : Nat × Nat → Config 13 12 → ℂ)
    (h : CouplingEnsemble (u ∘ Thirteen.label12) (fun _ => sqrtMass ((36 : ℝ)⁻¹)))
    (hmother : ∃ v : Config 14 q → ℂ, AME v) :
    ∃ v : Config 13 (12*q) → ℂ, AME v :=
  exists_ame_from_repeated_branches (by decide) (by decide) (by omega)
    Thirteen.label12 (fun _ => (36 : ℝ)⁻¹) (by norm_num) u h
    (by rw [manuscript_label12_support]; exact hq) hmother

theorem exists_ame_from_label6 {q : ℕ} (hq : 24 ≤ q)
    (u : Nat × Nat → Config 13 6 → ℂ)
    (h : CouplingEnsemble (u ∘ Thirteen.label6) (fun _ => sqrtMass ((144 : ℝ)⁻¹)))
    (hmother : ∃ v : Config 14 q → ℂ, AME v) :
    ∃ v : Config 13 (6*q) → ℂ, AME v :=
  exists_ame_from_repeated_branches (by decide) (by decide) (by omega)
    Thirteen.label6 (fun _ => (144 : ℝ)⁻¹) (by norm_num) u h
    (by rw [manuscript_label6_support]; exact hq) hmother

#print axioms Vienna35.exists_ame_from_label6
#print axioms Vienna35.branchDensity_rank
#print axioms Vienna35.exists_ame_from_label12
#print axioms Vienna35.compress_repeated_coupling_branches
#print axioms Vienna35.exists_ame_from_repeated_branches
end
end Vienna35
