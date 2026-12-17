module
public import Vienna35.FifteenGraphInput
public import Vienna35.FifteenPauliSupportSound

@[expose] public section
namespace Vienna35.Fifteen
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

def maskCut (m : Nat) : List (Fin 15) :=
  (List.finRange 15).filter (fun i => m.testBit i.val)

def checkGraphPair (p : Nat × Nat × Nat) : Bool :=
  Eleven.checkLeft (Eleven.packedMat 3 (fun k => (k : ZMod 3)) p.2.1)
    (graphCut graph3binary (fun k => (k : ZMod 3)) (maskCut p.1)) &&
  Eleven.checkLeft (Eleven.packedMat 5 (fun k => (k : ZMod 5)) p.2.2)
    (graphCut graph5binary (fun k => (k : ZMod 5)) (maskCut p.1))

theorem checkGraphPair_sound {p : Nat × Nat × Nat} (h : checkGraphPair p = true) :
    Function.Injective (graphCut graph3binary (fun k => (k : ZMod 3)) (maskCut p.1)).mulVec ∧
    Function.Injective (graphCut graph5binary (fun k => (k : ZMod 5)) (maskCut p.1)).mulVec := by
  simp only [checkGraphPair, Bool.and_eq_true] at h
  obtain ⟨h3,h5⟩ := h
  exact ⟨Eleven.injective_of_left_inverse (Eleven.checkLeft_sound h3),
    Eleven.injective_of_left_inverse (Eleven.checkLeft_sound h5)⟩

#print axioms Vienna35.Fifteen.checkGraphPair_sound
end Vienna35.Fifteen
