module
public import Vienna35.FifteenShareSound
public import Vienna35.FifteenSharedTensor
public import Vienna35.RepeatedBranchCompression

@[expose] public section
namespace Vienna35.Fifteen
noncomputable section
open scoped BigOperators Matrix Classical

def scheduleLabel (l : List SharedLabel) (f : SharedLabel → Nat) (n : Nat) (hn : n ≠ 0)
    (j : Fin l.length) : Fin n :=
  ⟨f (l.get j) % n,Nat.mod_lt _ (Nat.pos_of_ne_zero hn)⟩

def scheduleMass (l : List SharedLabel) (N : Nat) (j : Fin l.length) : ℝ :=
  (l.get j).2.2.2 / (N : ℝ)

def scheduleAmplitude (l : List SharedLabel) (N : Nat) (j : Fin l.length) : ℂ :=
  sqrtMass (scheduleMass l N j)

theorem schedule_expected_fin (l : List SharedLabel) (f : SharedLabel → Nat)
    {N n : Nat} (hN : N ≠ 0) (hn : n ≠ 0)
    (hb : ∀ row ∈ l, f row < n)
    (hw : ∀ j < n, shareMarginal l f j * n = N)
    (v : Fin n → ℂ) :
    (∑ j, scheduleAmplitude l N j * star (scheduleAmplitude l N j) *
      v (scheduleLabel l f n hn j)) = (n : ℂ)⁻¹ * ∑ j, v j := by
  have hnonneg (j : Fin l.length) : 0 ≤ scheduleMass l N j := by
    unfold scheduleMass
    positivity
  simp_rw [scheduleAmplitude,sqrtMass_sq _ (hnonneg _)]
  simp only [scheduleMass,Complex.ofReal_div,Complex.ofReal_natCast]
  have he := schedule_expected_factor l f hN hn hb hw v
  rw [← List.ofFn_getElem_eq_map, List.sum_ofFn] at he
  exact he

structure ScheduleLaw (l : List SharedLabel) (N n : Nat) (f : SharedLabel → Nat) : Prop where
  hN : N ≠ 0
  hn : n ≠ 0
  bound : ∀ row ∈ l, f row < n
  marg : ∀ j < n, shareMarginal l f j * n = N

theorem laws_of_verifyShare {l : List SharedLabel} {N nx ny nz : Nat}
    (h : verifyShare l N nx ny nz = true) (hN : N ≠ 0)
    (hx : nx ≠ 0) (hy : ny ≠ 0) (hz : nz ≠ 0) :
    ScheduleLaw l N nx Prod.fst ∧ ScheduleLaw l N ny (fun p => p.2.1) ∧
    ScheduleLaw l N nz (fun p => p.2.2.1) := by
  simp only [verifyShare,Bool.and_eq_true,beq_iff_eq] at h
  have hrow (p : SharedLabel) (hp : p ∈ l) :=
    List.all_eq_true.mp h.1.1.1.2 p hp
  refine ⟨⟨hN,hx,?_,?_⟩,⟨hN,hy,?_,?_⟩,⟨hN,hz,?_,?_⟩⟩
  · intro p hp
    have hh := hrow p hp
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hh
    exact hh.1.1.1
  · intro j hj
    exact beq_iff_eq.mp (List.all_eq_true.mp h.1.1.2 j (List.mem_range.mpr hj))
  · intro p hp
    have hh := hrow p hp
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hh
    exact hh.1.1.2
  · intro j hj
    exact beq_iff_eq.mp (List.all_eq_true.mp h.1.2 j (List.mem_range.mpr hj))
  · intro p hp
    have hh := hrow p hp
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hh
    exact hh.1.2
  · intro j hj
    exact beq_iff_eq.mp (List.all_eq_true.mp h.2 j (List.mem_range.mpr hj))

def scheduledFactor {a n N : Nat} {l : List SharedLabel} {f : SharedLabel → Nat}
    (h : ScheduleLaw l N n f) (u : Fin n → Config 15 a → ℂ) :
    Fin l.length → Config 15 a → ℂ := fun j => u (scheduleLabel l f n h.hn j)

theorem scheduledFactor_uniform {a n N : Nat} {l : List SharedLabel} {f : SharedLabel → Nat}
    (h : ScheduleLaw l N n f) (u : Fin n → Config 15 a → ℂ)
    (hu : ∀ S : Finset (Fin 15), S.card = 7 → ∀ x y : LocalConfig a S,
      ((n : ℂ)⁻¹ * ∑ j, cutCross (u j) (u j) S x y) = uniformCutEntry S x y) :
    CouplingEnsemble (scheduledFactor h u) (scheduleAmplitude l N) := by
  intro S hS x y
  have hq : S.card = 7 := hS
  exact (schedule_expected_fin l f h.hN h.hn h.bound h.marg
    (fun j => cutCross (u j) (u j) S x y)).trans
    (by simpa [uniformCutEntry,hq] using hu S hq x y)

theorem scheduledFactor_pointwise {a n N : Nat} {l : List SharedLabel} {f : SharedLabel → Nat}
    (h : ScheduleLaw l N n f) (u : Fin n → Config 15 a → ℂ)
    {S : Finset (Fin 15)} (hu : BranchCutUniform u S) :
    BranchCutUniform (scheduledFactor h u) S :=
  fun j => hu _

theorem threeShared_ensemble {a b c : Nat} {J : Type*} [Fintype J]
    (u : J → Config 15 a → ℂ) (v : J → Config 15 b → ℂ) (z : J → Config 15 c → ℂ)
    (w : J → ℂ) (hu : CouplingEnsemble u w) (hv : CouplingEnsemble v w)
    (hz : CouplingEnsemble z w)
    (hs : ∀ S : Finset (Fin 15), S.card = 7 →
      (BranchCutUniform u S ∧ BranchCutUniform v S) ∨
      (BranchCutUniform u S ∧ BranchCutUniform z S) ∨
      (BranchCutUniform v S ∧ BranchCutUniform z S)) :
    CouplingEnsemble (tensorShared (tensorShared u v) z) w := by
  have huv := tensorShared_ensemble u v w hu hv (by
    intro S h
    rcases hs S h with h|h|h
    · exact Or.inl h.1
    · exact Or.inl h.1
    · exact Or.inr h.1)
  apply tensorShared_ensemble _ _ _ huv hz
  intro S h
  rcases hs S h with h|h|h
  · exact Or.inl (tensorShared_branch_uniform u v S h.1 h.2)
  · exact Or.inr h.2
  · exact Or.inr h.2

theorem mainSchedule_ensemble {a b c N nx ny nz : Nat} {l : List SharedLabel}
    (h : verifyShare l N nx ny nz = true) (hN : N ≠ 0) (hx : nx ≠ 0) (hy : ny ≠ 0) (hz : nz ≠ 0)
    (u : Fin nx → Config 15 a → ℂ) (v : Fin ny → Config 15 b → ℂ) (z : Fin nz → Config 15 c → ℂ)
    (hu : ∀ S : Finset (Fin 15), S.card = 7 → ∀ x y : LocalConfig a S,
      ((nx : ℂ)⁻¹ * ∑ j, cutCross (u j) (u j) S x y) = uniformCutEntry S x y)
    (hv : ∀ S : Finset (Fin 15), S.card = 7 → ∀ x y : LocalConfig b S,
      ((ny : ℂ)⁻¹ * ∑ j, cutCross (v j) (v j) S x y) = uniformCutEntry S x y)
    (hw : ∀ S : Finset (Fin 15), S.card = 7 → ∀ x y : LocalConfig c S,
      ((nz : ℂ)⁻¹ * ∑ j, cutCross (z j) (z j) S x y) = uniformCutEntry S x y)
    (hs : ∀ S : Finset (Fin 15), S.card = 7 →
      (BranchCutUniform u S ∧ BranchCutUniform v S) ∨
      (BranchCutUniform u S ∧ BranchCutUniform z S) ∨
      (BranchCutUniform v S ∧ BranchCutUniform z S)) :
    ∃ t : Fin l.length → Config 15 (a*b*c) → ℂ, CouplingEnsemble t (scheduleAmplitude l N) := by
  obtain ⟨H1,H2,H3⟩ := laws_of_verifyShare h hN hx hy hz
  refine ⟨_,threeShared_ensemble
    (scheduledFactor H1 u) (scheduledFactor H2 v) (scheduledFactor H3 z) _
    (scheduledFactor_uniform H1 u hu) (scheduledFactor_uniform H2 v hv)
    (scheduledFactor_uniform H3 z hw) ?_⟩
  intro S hS
  rcases hs S hS with h|h|h
  · exact Or.inl ⟨scheduledFactor_pointwise H1 u h.1,scheduledFactor_pointwise H2 v h.2⟩
  · exact Or.inr (Or.inl ⟨scheduledFactor_pointwise H1 u h.1,scheduledFactor_pointwise H3 z h.2⟩)
  · exact Or.inr (Or.inr ⟨scheduledFactor_pointwise H2 v h.1,scheduledFactor_pointwise H3 z h.2⟩)

#print axioms Vienna35.Fifteen.mainSchedule_ensemble
end
end Vienna35.Fifteen
