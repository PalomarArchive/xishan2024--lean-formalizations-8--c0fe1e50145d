module
public import Vienna35.FifteenMixQ4Full00

@[expose] public section
namespace Vienna35.Fifteen

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
set_option maxRecDepth 10000
set_option maxHeartbeats 25000000


def certQ4Full040 : List (Nat × GraphCutCert) :=
  [(5451,⟨634159994924983097616132595068212,7,0⟩), (5453,⟨1607956527396382661648468664074960,7,0⟩), (5459,⟨1246588115547529354324660942084893,7,0⟩), (5461,⟨967151713938023063041802343492266,7,0⟩)]
theorem certQ4Full040_ok : certQ4Full040.all checkQ4 = true := by decide +kernel

end Vienna35.Fifteen
