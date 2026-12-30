# Raw-to-Typed Transfer Contract

The transfer interface is shared by Papers XXVII, XXVIII, and XXIX.
The code here specifies the contract; it does not identify the raw and
typed domains or prove their correspondence at arbitrary ambient size.

## Imports and Responsibilities

| Layer | Lean entry | Responsibility |
| --- | --- | --- |
| XXVII | [`Paper27.TypedTransfer`](lean/Paper27/TypedTransfer.lean) | Atom-addressed replay, actual-to-canonical handoff, declared transfer fibers, and typed projectability evidence |
| XXVII to XXIX | [`Paper27.RawToTypedBridge`](lean/Paper27/RawToTypedBridge.lean) | First exits, raw incidence and supply, faithful lift, and the conditional projection to POS |
| XXVIII v2 | Import `Paper27.TypedTransfer` | Fix the typed domain and prove which typed transfers meet recursive return, composition, and credit conditions |
| XXIX | Import `Paper27.RawToTypedBridge` | Define the raw incidence, prove coverage of the inherited domain, and relate each used raw witness to its declared typed fiber |

The dependency chain is `Mass`, `Corridor`, `TypedTransfer`, then
`RawToTypedBridge`. The first three suffice for the typed consumer.
These four modules depend only on Lean and Std. A downstream package can
pin just this source closure without importing `Paper27.lean`, a finite
carrier, or `vendor/paper28/`. The XXVIII v1 credit and alignment adapters
remain in `CreditBridge.lean` and `CanonicalAlignment.lean`.

## Fixed Domains

Take a tagged inherited pair `z = (canonicalTarget, retTag)`.
`Sec4Inh`, `DeclaredTransfer`, and `ProjISE` are specified by the typed
problem before testing success. `TransferFiber DeclaredTransfer z rec`
requires membership in the declared relation and equality of both the
canonical target and return tag. For XXVIII, an inherited pair is an
admitted section pair whose declared fiber is nonempty; projectability is
not part of that definition. A
predicate like `rec.sourceAuthorized` is a requirement on the record,
not proof of authorization; the concrete relation must tie it to the
actual typed source and roles.

The raw producer specifies `RawIncidence z raw`. A `RawStrictExit`
contains a nonempty literal word ending in `d`, rank-preserving proper
prefixes, a unit rank drop, and atomwise replay to the actual target.
It does not impose endpoint minimality or projectability. A restricted
raw relation is sufficient if XXIX verifies that it lies in the intended
frontier and proves `RawOriginSupply`: every inherited `z` has an
incident raw witness in that relation.

## What the Same Witness Preserves

For a given incidence, `RawToTypedBridge.lift_complete` provides one
`rec` satisfying both `TypedTransferLift` and
`SameWitnessProjectability`:

1. The defect, literal word, source packet state, and actual target packet
   state agree in the same atom coordinates. A matching mass endpoint is
   insufficient. If the domains use different coordinates, first prove a
   replay-compatible change of coordinates.
2. The actual-to-canonical handoff preserves packet coordinates and the
   distinguished packet. The source, actual target, and canonical target
   have correct section-rank labels. The canonical target and its tag
   match `z`.
3. Authorization and `ProjISE` are proved on that very record. Any
   endpoint-normalization, entry-provenance, and role conditions of the
   declared fiber must be proved, not inferred from raw replay.

The optional `DistinguishedPacketTransported` condition concerns transport
from the raw source to the raw target. It is distinct from preservation by
the actual-to-canonical handoff. The contract allows a target role to be
reassigned before that handoff.

## Output and Non-Implications

`RawToTypedBridge.projectable_origin` combines coverage with the faithful
lift. It returns the incident raw witness and the same typed record with
`ProjectableUnitTransfer`: declared-fiber membership, well-typed endpoints,
unit drop of the section rank, authorization, and projectability.
`rawToTypedBridge_implies_POS` forgets the extra evidence to obtain the
existential projectable origin. Neither result makes all transfers
projectable, selects a computable origin, nor supplies a recursive return.
XXVIII must still establish the next tagged state, the required admissibility
and budget inequalities, and compatibility of successive transfers.

The concrete instance is `N7.ExtBridge` on 35 selected contexts at `n = 7`.
It uses its own declared relation and projection predicate; it does not
equate the XXVIII and XXIX general domains. In particular, the XXVIII v1
tagged examples use kernels `{0,6}` or `{0,2}`, whereas the canonical XXIX
example at `n = 7` uses `{0,1}`. One must prove coverage and domain alignment
before applying the interface there. Replacing a raw word by a chosen
endpoint-shortest representative need not preserve the fused packet
(Paper XXVII, Theorem 4.3).
