module
public import Vienna35.PureCutCertificate
@[expose] public section
namespace Vienna35.PureCuts.Mother14Q5
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
def E : FieldEncoding (ZMod 5) := modularEncoding 5
def rawRows : List ℕ := [607315780, 4138372626, 5574282251, 5052898831, 428356655, 5853252771, 3713840103, 641442133, 3859575649, 4424474740, 1617202142, 275264872, 1285322557, 260997490]
def G (i j : Fin 14) : ℕ := digitsAt 5 (rawRows[i.val]?.getD 0) j.val
theorem G_symm : ∀ i j, G i j = G j i := by decide +kernel
def checkCut (p : List (Fin 14) × ℕ) : Bool := check 5 7 E.add E.mul G p.1 p.2
end Vienna35.PureCuts.Mother14Q5
