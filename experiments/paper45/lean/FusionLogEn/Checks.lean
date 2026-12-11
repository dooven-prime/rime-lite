import FusionLogEn.Far

/-! Small kernel-checked sanity examples tying the definitions to the
manuscript's concrete objects (n = 4). -/

namespace FusionLogEn
open RegisteredAbsorptionChains FusionLogCompression FusionLogAllR

/-- `V_4 = d p d p d p p p`. -/
example : vWord 4 = [.d, .p, .d, .p, .d, .p, .p, .p] := by decide

/-- The far log for `n = 4`: `({1},{2}), ({1,2},{3}), ({1,2,3},{0})`. -/
example : (farLog 4).map (fun r => (r.left, r.right)) =
    [({1}, {2}), ({1, 2}, {3}), ({1, 2, 3}, {0})] := by decide

/-- `p^3 W_4` has length `20 = (3·4-4)(4+1)/2`. -/
example : (farWord 4).length = 20 := by decide

end FusionLogEn
