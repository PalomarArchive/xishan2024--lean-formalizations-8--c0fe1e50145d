module
public import Vienna35.GraphCutSampling
public import Vienna35.KernelAverage

@[expose] public section
namespace Vienna35
noncomputable section
open scoped BigOperators Classical

theorem average_graphCutSamples {X E F : Type*} [Fintype X] [Fintype E] [Fintype F]
    [Nonempty F] (e : X ↪ E) (f : (X → F) → ℝ) :
    (∑ g : E → F, f (g ∘ e)) / Fintype.card (E → F) =
      (∑ m : X → F, f m) / Fintype.card (X → F) := by
  rw [sum_graphCutSamples, Fintype.card_congr (graphRestrictionEquiv (F := F) e), Fintype.card_prod]
  have h : (0 : ℝ) < Fintype.card ({a : E // a ∉ Set.range e} → F) := by exact_mod_cast Fintype.card_pos
  push_cast
  rw [nsmul_eq_mul]
  field_simp

def cutSampleEntry {n : ℕ} {F : Type*} (S : Finset (Fin n))
    (g : StrictEdge n → F) (b : {i : Fin n // i ∉ S}) (a : ↥S) : F :=
  g (cutEdge S (a,b))

set_option maxHeartbeats 80000 in
/-- Exact average kernel size over actual uniformly sampled symmetric graphs,
rather than a separately postulated independent cross matrix. -/
theorem average_graphCut_kernel {n : ℕ} {F : Type*} [Field F] [fF : Fintype F]
    {k : ℕ} (hk : 0 < k) (hn : n = 2*k+1) (S : Finset (Fin n)) (hS : S.card = k) :
    (∑ g : StrictEdge n → F, (Fintype.card {x : ↥S → F //
        ∀ b, rowDot x (cutSampleEntry S g b) = 0} : ℝ)) /
        Fintype.card (StrictEdge n → F) =
      1 + ((Fintype.card F : ℝ)^k - 1) / ((Fintype.card F : ℝ)^(k+1)) := by
  let B := {i : Fin n // i ∉ S}
  let A := ↥S
  let : DecidableEq A := fun x y => Classical.propDecidable (x=y)
  let : DecidableEq B := fun x y => Classical.propDecidable (x=y)
  let T (g : A × B → F) := (Fintype.card {x : A → F //
    ∀ b, rowDot x (fun a => g (a,b)) = 0} : ℝ)
  have hs := average_graphCutSamples (cutEdge S) T
  have hfin : @Pi.instFintype (StrictEdge n) (fun _ => F)
      (fun a b => Classical.propDecidable (a=b)) inferInstance (fun _ => fF) =
      @Pi.instFintype (StrictEdge n) (fun _ => F)
        (fun a b => Subtype.instDecidableEq a b) inferInstance (fun _ => fF) := Subsingleton.elim _ _
  rw [hfin] at hs
  refine Eq.trans ?_ (hs.trans ?_)
  · apply congrArg₂ (· / ·) _ rfl
    apply Finset.sum_congr rfl
    intro g _
    dsimp only [T, Function.comp_apply, cutSampleEntry]
    exact congrArg (fun t : ℕ => (t : ℝ)) (congrArg (@Fintype.card _) (Subsingleton.elim _ _))
  let e : (A × B → F) ≃ (B → A → F) :=
    ⟨fun g b a => g (a,b), fun M x => M x.2 x.1,
      fun g => by funext x; cases x; rfl, fun _ => rfl⟩
  let fAB : Fintype (A × B → F) :=
    @Pi.instFintype (A × B) (fun _ => F) (fun a b => Classical.propDecidable (a=b))
      inferInstance (fun _ => fF)
  have hsum := @Equiv.sum_comp (A × B → F) (B → A → F) ℝ fAB inferInstance inferInstance e
    (fun M : B → A → F =>
    (Fintype.card {x : A → F // ∀ b, rowDot x (M b) = 0} : ℝ))
  change (∑ m ∈ @Finset.univ (A × B → F) fAB, T m) = _ at hsum
  rw [hsum, @Fintype.card_congr (A × B → F) (B → A → F) fAB inferInstance e]
  have hA : Fintype.card A = k := by simp [A,hS]
  have hB : Fintype.card B = k+1 := by simp [B,Fintype.card_subtype_compl,hS,hn]; omega
  exact average_card_matrixKernels (A := A) (B := B) (F := F) hk hA hB

#print axioms Vienna35.average_graphCut_kernel
end
end Vienna35
