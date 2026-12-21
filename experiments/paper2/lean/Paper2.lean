import Paper2.Projectors
import Paper2.DirectGraph
import Paper2.CommutatorSupport
import Paper2.Interface

/-!
# Paper II v3.0 Lean companion

Dependency chain: `RubikSpectralCert` (Paper I v3.0) → `Paper2.Hermitian` → `Paper2.Joint`
→ `Paper2.Projectors` → `Paper2.DirectGraph` → `Paper2.CommutatorSupport` → `Paper2.Interface`.
No module depends on a `Paper4` namespace.

* `Paper2.Hermitian`: exact Hermiticity of `QT` and `HT`, conjugate transpose of `rho`.
* `Paper2.Joint`: exact commutativity, `P₉` labels `p9`, dimensions `p9dim`, sectors `E i`,
  orthogonal joint decomposition.
* `Paper2.Projectors`: exact nine QH spectral projectors `Q 0 … Q 8` and Proposition 5.1.
* `Paper2.DirectGraph`: exact 10-edge direct transport graph `K`, block locality,
  degree sequence `(0,2,2,2,2,5,3,1,3)`, unique degree-5 hub `S6`, exact `G`-invariance of `S1`.
* `Paper2.CommutatorSupport`: per-axis quarter-turn averages, block commutators,
  physical block supports, the registered `Supp_nc` table, the 15-pair overlap decomposition,
  and the Type I / Type II classification, together with the exact table of the
  sector-restricted action support.
* `Paper2.Interface`: stable API surface for downstream packages (Paper IV v3.0, Paper III v3.0,
  Transport Coarse-Graining).
-/
