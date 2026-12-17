module
public import Vienna35.AMERawTrace
public import Vienna35.AMEGap
public import Vienna35.Cutoff

@[expose] public section
namespace Vienna35
noncomputable section
open MeasureTheory
open scoped BigOperators Classical Matrix
set_option maxHeartbeats 800000

def cutWeightInt (C : ℕ) {T : Type*} : Option T → ℤ
  | none => C
  | some _ => -1

def integerMomentSum {S Cut I : Type*} [Fintype S] [Fintype Cut] [Fintype I]
    (n C d : ℕ) (left right : Fin n → I) (inCut : Cut → S → Prop) : ℤ :=
  ∑ p : Equiv.Perm I, ∑ x : Fin n → Option Cut,
    (∏ j, cutWeightInt C (x j)) *
      (d : ℤ) ^ (∑ k, cycleCount (p * orderedProduct n (fun j =>
         blockPerm (left j) (right j) inCut (x j) k)))

theorem integerMomentSum_cast {S A Cut I : Type*} [Fintype S] [Fintype A] [Fintype Cut]
    [Fintype I] (n C : ℕ) (left right : Fin n → I) (inCut : Cut → S → Prop) :
    (integerMomentSum n C (Fintype.card A) left right inCut : ℂ) =
      momentPermSum (A := A) n (C : ℂ) left right inCut := by
  have hw (x : Option Cut) : (cutWeightInt C x : ℂ) = blockWeight (C : ℂ) x := by
    cases x <;> simp [cutWeightInt, blockWeight]
  simp only [integerMomentSum, momentPermSum, Int.cast_sum, Int.cast_mul,
    Int.cast_pow, Int.cast_natCast, Int.cast_prod, hw]

local instance (priority := 10000) instLocalAMEFiniteCriterionFin {n : ℕ} : DecidableEq (Fin n) := Classical.decEq _
local instance (priority := 10000) instLocalAMEFiniteCriterionReplica {s : ℕ} : DecidableEq (Fin s × Bool) := Classical.decEq _
def AMEnumerationInt (n d s : ℕ) : ℤ :=
  integerMomentSum s (n.choose (n/2)) d (fun j => (j,false)) (fun j => (j,true))
    (fun (T : halfCuts n) i => i ∈ T.1)

theorem AMeNumerator_cast (n d s : ℕ) :
    (AMEnumerationInt n d s : ℂ) = AMEnumeration n d s := by
  simpa only [AMEnumerationInt, AMEnumeration, Fintype.card_fin, cutCount, Complex.ofReal_natCast]
    using integerMomentSum_cast (S := Fin n) (A := Fin d) (Cut := halfCuts n) (I := Replica s)
      s (n.choose (n/2)) (fun j => (j,false)) (fun j => (j,true))
      (fun (T : halfCuts n) i => i ∈ T.1)

theorem AMEtrace_int_inequality {n d : ℕ} (hn : 2 ≤ n) (hd : 2 ≤ d) (s : ℕ) :
    1 ≤ (AMEtrace n d s).re ↔
      ((d^(n/2) : ℕ) : ℤ)^s * AMEnumerationInt n d s ≥
      (((2*s).factorial : ℕ) : ℤ) * (((n.choose (n/2) : ℕ) : ℤ) * (((d^(n/2) : ℕ) : ℤ)-1))^s := by
  have hH := localDim_gt_one hn hd
  have hC := cutCount_pos n
  have hp : 0 < cutCount n * (localDim n d - 1) := by positivity
  have hfac : (0 : ℝ) < (2*s).factorial := by exact_mod_cast Nat.factorial_pos _
  have hp' : 0 < (2*s).factorial * (cutCount n * (localDim n d - 1))^s := by positivity
  rw [AMEtrace_formula, ← AMeNumerator_cast]
  have hr :
      (((localDim n d / (cutCount n * (localDim n d - 1))) : ℝ) : ℂ)^s *
      ((((2*s).factorial : ℕ) : ℂ)⁻¹ * (AMEnumerationInt n d s : ℂ)) =
        (((localDim n d ^ s * (AMEnumerationInt n d s : ℝ)) /
        ((2*s).factorial * (cutCount n * (localDim n d - 1))^s) : ℝ) : ℂ) := by
    push_cast
    rw [div_pow]
    field_simp
  rw [hr, Complex.ofReal_re, le_div_iff₀ hp', one_mul]
  simp only [localDim, cutCount]
  exact_mod_cast (Iff.rfl : _ ↔ _)

#print axioms Vienna35.AMEtrace_int_inequality
end
end Vienna35
