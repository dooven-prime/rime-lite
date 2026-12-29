import Paper22
import Paper22.PositiveFarey
import Paper22.Stabilization
import Paper22.SharpStabilization
import Paper22.Catalan

/-!
# Paper XXII v2.0: Lean 4 companion

This entry point re-exports:
- `Paper22.Arithmetic`: inherited continuant/Fibonacci envelope.
- `Paper22.TypedBridges`: inherited exact integer bridge matrices and
  bilinear determinant table (Appendix A).
- `Paper22.PositiveFarey`: positive Farey ray recursion, Fibonacci corner
  domination, all typed and single-path determinant bounds (Lemmas 5.1–5.3),
  and Theorem 4 exact Fibonacci extrema (`H_k = F_{k+1}`,
  `M_k^{internal} = F_k`, `M_k^{global} = F_{2k}`, `M_k^{guard} = F_{2k+1}`).
- `Paper22.Stabilization`: intrinsic defect transitions over any field `K`,
  deficit monotonicity, determinant collision criterion, and the earlier
  guarded stabilization isomorphism for `p > F_{2k+1}`.
- `Paper22.SharpStabilization`: unconditional projective reduction `redHat`,
  hatted reduction commutation, suffix-orbit representation, same-level
  reroot, local-to-state injectivity, and the local stabilization
  equivalence. The Fibonacci corollary is proved under an internal
  determinant bound.
- `Paper22.Catalan`: positive Farey path recurrence, triple Catalan
  convolution, and Corollary 3 (`|C_k| = Cat_k + Cat_{k-1}`).

The Section 3 Farey-tessellation planar geometric classification (Theorem 2,
Lemmas 3.1–3.4), the identification of internal determinants with positive
Farey coordinates, and finite Python enumeration certificates remain
manuscript/Python obligations outside this Lean package.
-/
