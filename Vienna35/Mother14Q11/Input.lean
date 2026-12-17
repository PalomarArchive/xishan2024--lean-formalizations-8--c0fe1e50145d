module
public import Vienna35.PureCutCertificate
@[expose] public section
namespace Vienna35.PureCuts.Mother14Q11
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
def E : FieldEncoding (ZMod 11) := modularEncoding 11
def rawRows : List ℕ := [53013326574329, 43533953580904, 287071461430273, 179029120729980, 260386133632215, 90242739845827, 197319747829015, 374250460108250, 264599631250150, 210431601639070, 139532559682502, 326526937732554, 208566878504528, 21517977354281]
def G (i j : Fin 14) : ℕ := digitsAt 11 (rawRows[i.val]?.getD 0) j.val
theorem G_symm : ∀ i j, G i j = G j i := by decide +kernel
def checkCut (p : List (Fin 14) × ℕ) : Bool := check 11 7 E.add E.mul G p.1 p.2
end Vienna35.PureCuts.Mother14Q11
