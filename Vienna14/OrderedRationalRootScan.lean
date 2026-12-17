module
public import Vienna14.ExecutableRationalRootIsolation
public import Mathlib.Data.Finset.Max
@[expose] public section
namespace Vienna14
open Polynomial

/-- A single grid step from a certified Bézout pair. Taking an exact maximum
of the finitely many certified candidates avoids choosing among proofs or
merging several overlapping grids. -/
def executableSingleGridStep (p : ℚ[X]) (hp : p.Separable) (ε : ℚ) : ℚ :=
  let C := executableBezoutCandidates p (executableBezoutBudget p hp)
  let steps := C.image (fun q => rationalBezoutStep p q.2 ε)
  steps.max' ((executableBezoutBudget_spec p hp).image _)

theorem executableSingleGridStep_spec (p : ℚ[X]) (hp : p.Separable) (ε : ℚ) :
    ∃ S B : ℚ[X], S*p+B*p.derivative = 1 ∧
      executableSingleGridStep p hp ε = rationalBezoutStep p B ε := by
  unfold executableSingleGridStep
  have h := Finset.max'_mem ((executableBezoutCandidates p (executableBezoutBudget p hp)).image
      (fun q => rationalBezoutStep p q.2 ε)) ((executableBezoutBudget_spec p hp).image _)
  obtain ⟨⟨S,B⟩,hmem,heq⟩ := Finset.mem_image.mp h
  exact ⟨S,B,(executableBezoutCheck_spec p S B).mp
    ((Finset.mem_filter.mp hmem).2),heq.symm⟩

def gridCellBracket (p : ℚ[X]) (d : ℚ) (N : ℕ) (k : ℤ) : Option (ℚ × ℚ) :=
  let a := (k:ℚ)*d
  let b := ((k:ℚ)+1)*d
  if p.eval a = 0 then some (a,a)
  else if k < (N:ℤ) ∧ p.eval a*p.eval b < 0 then some (a,b)
  else none

/-- Enumerate exactly one candidate bracket per grid index, in increasing
order. Both index arithmetic and sign comparison are executable. -/
def orderedGridScan (p : ℚ[X]) (d : ℚ) (N : ℕ) : List (ℚ × ℚ) :=
  ((List.range (2*N+1)).map Int.ofNat).filterMap (fun j => gridCellBracket p d N (j-(N:ℤ)))

theorem range_to_grid_index (N : ℕ) (k : ℤ) :
    (∃ j ∈ List.range (2*N+1), (j:ℤ)-(N:ℤ) = k) ↔ -(N:ℤ) ≤ k ∧ k ≤ N := by
  constructor
  · rintro ⟨j,hj,rfl⟩
    rw [List.mem_range] at hj
    omega
  · rintro ⟨hlo,hhi⟩
    let j := (k+(N:ℤ)).toNat
    have he : (j:ℤ) = k+(N:ℤ) := by exact Int.toNat_of_nonneg (by omega)
    refine ⟨j, List.mem_range.mpr (by omega), by omega⟩

theorem orderedGridScan_mem_iff (p : ℚ[X]) (d : ℚ) (N : ℕ) (b : ℚ × ℚ) :
    b ∈ orderedGridScan p d N ↔ b ∈ separationGridScan p d N := by
  unfold orderedGridScan
  rw [List.mem_filterMap]
  have heq : (∃ a ∈ (List.range (2*N+1)).map Int.ofNat, gridCellBracket p d N (a-(N:ℤ)) = some b) ↔
      ∃ k : ℤ, (-(N:ℤ) ≤ k ∧ k ≤ N) ∧ gridCellBracket p d N k = some b := by
    constructor
    · rintro ⟨a,ha,hb⟩
      obtain ⟨a',ha',rfl⟩ := List.mem_map.mp ha
      exact ⟨_,(range_to_grid_index N _).mp ⟨a',ha',rfl⟩,hb⟩
    · rintro ⟨k,hk,hb⟩
      obtain ⟨a,ha,he⟩ := (range_to_grid_index N _).mpr hk
      exact ⟨a,List.mem_map.mpr ⟨a,ha,rfl⟩,by rwa [he]⟩
  rw [heq]
  unfold separationGridScan
  constructor
  · rintro ⟨k,hk,he⟩
    dsimp only [gridCellBracket] at he
    split at he
    · rename_i hroot
      apply Finset.mem_union_left
      exact Finset.mem_image.mpr ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr hk,hroot⟩,
        Option.some.inj he⟩
    · split at he
      · rename_i hsign
        apply Finset.mem_union_right
        exact Finset.mem_image.mpr ⟨k,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
          ⟨hk.1,by omega⟩,hsign.2⟩,Option.some.inj he⟩
      · contradiction
  · intro hb
    rcases Finset.mem_union.mp hb with hpoint|hsegment
    · obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hpoint
      obtain ⟨hI,hroot⟩ := Finset.mem_filter.mp hk
      exact ⟨k,Finset.mem_Icc.mp hI,by simp [gridCellBracket,hroot]⟩
    · obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hsegment
      obtain ⟨hI,hsign⟩ := Finset.mem_filter.mp hk
      obtain ⟨hlo,hhi⟩ := Finset.mem_Icc.mp hI
      have hroot : p.eval ((k:ℚ)*d) ≠ 0 := by
        intro h
        rw [h,zero_mul] at hsign
        exact (lt_irrefl _ hsign)
      exact ⟨k,⟨hlo,by omega⟩,by simp [gridCellBracket,hroot,hsign,show k < (N:ℤ) by omega]⟩

/-- Exact signed-rational root brackets in increasing grid order. The
bounded grid scan is valid without numerical root estimation. -/
def executableOrderedRootIsolation (p : ℚ[X]) (hp : p.Separable) (ε : ℚ) : List (ℚ × ℚ) :=
  let d := executableSingleGridStep p hp ε
  orderedGridScan p d (⌈rationalMonicRadius p / d⌉ : ℤ).toNat

theorem executableOrderedRootIsolation_eq_certified (p : ℚ[X]) (hp : p.Separable) (ε : ℚ) :
    ∃ S B : ℚ[X], S*p+B*p.derivative=1 ∧ ∀ b,
      b ∈ executableOrderedRootIsolation p hp ε ↔ b ∈ rationalBezoutRootScan p B ε := by
  obtain ⟨S,B,hB,heq⟩ := executableSingleGridStep_spec p hp ε
  refine ⟨S,B,hB,fun b => ?_⟩
  unfold executableOrderedRootIsolation
  rw [heq,orderedGridScan_mem_iff]
  rfl

theorem executableOrderedRootIsolation_covers (p : ℚ[X]) (hp : p.Separable)
    (hm : p.Monic) (ε : ℚ) (hε : 0 < ε) :
    ∀ x : ℝ, (p.map (Rat.castHom ℝ)).eval x = 0 →
      ∃ b ∈ executableOrderedRootIsolation p hp ε,
        x ∈ Set.Icc (b.1:ℝ) (b.2:ℝ) ∧ b.2-b.1 ≤ ε ∧
        ∀ y ∈ Set.Icc (b.1:ℝ) (b.2:ℝ), (p.map (Rat.castHom ℝ)).eval y = 0 → y=x := by
  obtain ⟨S,B,hB,he⟩ := executableOrderedRootIsolation_eq_certified p hp ε
  intro x hx
  obtain ⟨b,hb,hrest⟩ := rationalBezoutRootScan_covers p S B ε hε hm hp.map hB x hx
  exact ⟨b,(he b).mpr hb,hrest⟩

#print axioms executableOrderedRootIsolation_covers
end Vienna14
