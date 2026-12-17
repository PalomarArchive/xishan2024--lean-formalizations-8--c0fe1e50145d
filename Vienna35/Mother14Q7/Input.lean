module
public import Vienna35.PureCutCertificate
@[expose] public section
namespace Vienna35.PureCuts.Mother14Q7
local instance : Fact (Nat.Prime 7) := ⟨by decide⟩
def E : FieldEncoding (ZMod 7) := modularEncoding 7
def rawRows : List ℕ := [291103439466, 560742289903, 193410074460, 424350257667, 65763675221, 293061895821, 373769943525, 479620447702, 218557886706, 38168104495, 35692374474, 499650156943, 390190448655, 65267011120]
def G (i j : Fin 14) : ℕ := digitsAt 7 (rawRows[i.val]?.getD 0) j.val
theorem G_symm : ∀ i j, G i j = G j i := by decide +kernel
def checkCut (p : List (Fin 14) × ℕ) : Bool := check 7 7 E.add E.mul G p.1 p.2
end Vienna35.PureCuts.Mother14Q7
