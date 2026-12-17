module
public import Vienna35.FifteenPureCert00
public import Vienna35.FifteenPureCert01
public import Vienna35.FifteenPureCert02
public import Vienna35.FifteenPureCert03
public import Vienna35.FifteenPureCert04

public import Vienna35.FifteenOrbitCoverage
@[expose] public section
namespace Vienna35.Fifteen
local instance pureAggregatePrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩
set_option maxRecDepth 15000
set_option maxHeartbeats 18000000
def pureRectCerts := pureRows00 ++ pureRows01 ++ pureRows02 ++ pureRows03 ++ pureRows04 ++ pureRows05 ++ pureRows06 ++ pureRows07 ++ pureRows08 ++ pureRows09 ++ pureRows10 ++ pureRows11 ++ pureRows12 ++ pureRows13 ++ pureRows14 ++ pureRows15 ++ pureRows16 ++ pureRows17 ++ pureRows18 ++ pureRows19 ++ pureRows20 ++ pureRows21 ++ pureRows22 ++ pureRows23 ++ pureRows24 ++ pureRows25 ++ pureRows26 ++ pureRows27 ++ pureRows28 ++ pureRows29 ++ pureRows30 ++ pureRows31 ++ pureRows32 ++ pureRows33 ++ pureRows34 ++ pureRows35 ++ pureRows36 ++ pureRows37 ++ pureRows38 ++ pureRows39 ++ pureRows40 ++ pureRows41 ++ pureRows42
theorem pureRectCerts_ok :
    pureRectCerts.all (fun p => checkPure7 (p.1,p.2.1) && checkPure8 (p.1,p.2.2)) = true := by
  simp only [pureRectCerts,List.all_append, pureRows00_ok, pureRows01_ok, pureRows02_ok, pureRows03_ok, pureRows04_ok, pureRows05_ok, pureRows06_ok, pureRows07_ok, pureRows08_ok, pureRows09_ok, pureRows10_ok, pureRows11_ok, pureRows12_ok, pureRows13_ok, pureRows14_ok, pureRows15_ok, pureRows16_ok, pureRows17_ok, pureRows18_ok, pureRows19_ok, pureRows20_ok, pureRows21_ok, pureRows22_ok, pureRows23_ok, pureRows24_ok, pureRows25_ok, pureRows26_ok, pureRows27_ok, pureRows28_ok, pureRows29_ok, pureRows30_ok, pureRows31_ok, pureRows32_ok, pureRows33_ok, pureRows34_ok, pureRows35_ok, pureRows36_ok, pureRows37_ok, pureRows38_ok, pureRows39_ok, pureRows40_ok, pureRows41_ok, pureRows42_ok, Bool.and_self]

theorem pureRectCerts_repr : pureRectCerts.map Prod.fst = orbitRepresentatives := by
  rfl

theorem pure_rectangles_at_rep {m : Nat} (hm : m ∈ orbitRepresentatives) :
    Function.Injective (graphCut graph7 pure7Encoding.decode (maskCut m)).mulVec ∧
    Function.Injective (graphCut graph8 pure8Encoding.decode (maskCut m)).mulVec := by
  rw [← pureRectCerts_repr, List.mem_map] at hm
  obtain ⟨p,hp,rfl⟩ := hm
  have hh := List.all_eq_true.mp pureRectCerts_ok p hp
  simp only [Bool.and_eq_true] at hh
  exact ⟨checkPureRect_sound pure7Encoding hh.1,checkPureRect_sound pure8Encoding hh.2⟩

#print axioms Vienna35.Fifteen.pure_rectangles_at_rep
end Vienna35.Fifteen
