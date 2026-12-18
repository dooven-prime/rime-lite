"""Generate RubikSpectralCert/CoreSpectra.lean statements from the data in Certificates.lean."""
import re
from fractions import Fraction as F
from collections import Counter
cert=open('RubikSpectralCert/Certificates.lean').read()
def vec(name):
    m=re.search(rf"def {name} : Fin \d+ → ℤ := !\[([^\]]*)\]",cert); return [int(x) for x in m.group(1).split(',')]
head=open('RubikSpectralCert/CoreSpectra.lean').read()
head=head[:head.index("section Test")]
def fr(x):
    x=F(x); return f"{x.numerator}" if x.denominator==1 else f"{x.numerator}/{x.denominator}"
out=[head]
for b in ['cp','ep','eo','co']:
    dq,dh=vec(f'{b}DQ'),vec(f'{b}DH'); n=len(dq)
    co=(b=='co')
    K='ℂ' if co else 'K'; Kp='' if co else ' K'
    R='(ℤ√(-3))' if co else 'ℤ'
    phi='toC' if co else '(Int.castRingHom K)'
    S='coSumOver2' if co else f'{b}SumOver'
    SK='coSumOver' if co else f'{b}SumOver'
    cA,cQ,cH=(F(1,36),F(1,24),F(1,12)) if co else (F(1,18),F(1,12),F(1,6))
    M=f"Matrix (Fin {n}) (Fin {n})"
    za=[q+h for q,h in zip(dq,dh)]
    cntA=sorted(Counter(za).items(),key=lambda t:-t[0])
    cntJ=sorted(Counter(zip(dq,dh)).items(),key=lambda t:(-t[0][0],-t[0][1]))
    inv=f"{b}_inv"
    if co:
        out.append(f"""/-! ### Block `co` (over `ℂ`, via `ℤ√(-3)`) -/

noncomputable def coA : {M} ℂ := (1/18 : ℂ) • coSumOver allG
noncomputable def coQ : {M} ℂ := (1/12 : ℂ) • coSumOver quarterG
noncomputable def coH : {M} ℂ := (1/6 : ℂ) • coSumOver halfG

theorem coA_eq : coA = (1/36 : ℂ) • (coSumOver2 quarterG + coSumOver2 halfG).map toC := by
  have h : coSumOver2 allG = coSumOver2 quarterG + coSumOver2 halfG := sum_all_split _
  rw [coA, coSumOver_eq, h]; norm_num
theorem coQ_eq : coQ = (1/24 : ℂ) • (coSumOver2 quarterG).map toC := by
  rw [coQ, coSumOver_eq]; norm_num
theorem coH_eq : coH = (1/12 : ℂ) • (coSumOver2 halfG).map toC := by
  rw [coH, coSumOver_eq]; norm_num
""")
    else:
        out.append(f"""/-! ### Block `{b}` -/

section {b}
variable (K : Type*) [Field K] [CharZero K]

/-- `A_{b} = (1/18) Σ_g core(g)` -/
noncomputable def {b}A : {M} K := (1/18 : K) • {b}SumOver allG
/-- `Q_{b} = (1/12) Σ_quarter core(g)` -/
noncomputable def {b}Q : {M} K := (1/12 : K) • {b}SumOver quarterG
/-- `H_{b} = (1/6) Σ_half core(g)` -/
noncomputable def {b}H : {M} K := (1/6 : K) • {b}SumOver halfG

omit [CharZero K] in
theorem {b}A_eq : {b}A K = (1/18 : K) •
    ({b}SumOver quarterG + {b}SumOver halfG : {M} ℤ).map (Int.castRingHom K) := by
  have h : ({b}SumOver allG : {M} K) = {b}SumOver quarterG + {b}SumOver halfG :=
    sum_all_split _
  rw [{b}A, h, ← {b}SumOver_map (Int.castRingHom K) quarterG,
    ← {b}SumOver_map (Int.castRingHom K) halfG]
  congr 1; ext i j; simp
omit [CharZero K] in
theorem {b}Q_eq : {b}Q K = (1/12 : K) • ({b}SumOver quarterG : {M} ℤ).map (Int.castRingHom K) := by
  rw [{b}Q, {b}SumOver_map]
omit [CharZero K] in
theorem {b}H_eq : {b}H K = (1/6 : K) • ({b}SumOver halfG : {M} ℤ).map (Int.castRingHom K) := by
  rw [{b}H, {b}SumOver_map]
""")
    NA=f"({S} quarterG + {S} halfG : {M} {R})"
    out.append(f"""theorem {b}_A_eig : {NA} * {b}B
    = {b}B * diagonal (fun i => (({b}DQ i + {b}DH i : ℤ) : {R})) :=
  add_cert _ _ _ _ _ {b}_Q_eig {b}_H_eig
""")
    # spectrum
    stmts=[]; proofs=[]
    for z,m in cntA:
        r=cA*z
        stmts.append(f"finrank {K} ↥(LinearMap.ker (toLin' ({b}A{Kp} - ({fr(r)} : {K}) • 1))) = {m}")
        proofs.append(f"""  · rw [{b}A_eq]
    exact (finrank_eig_transport' {phi} _ {b}B {b}C {b}K (by decide) {inv} _ {b}_A_eig
      ({fr(cA)}) (by norm_num) {z} ({fr(r)}) (by norm_num)).trans (by decide)""")
    ev=", ".join(fr(cA*z) for z,_ in cntA)
    out.append(f"""/-- **Spectrum of `A_{b}`**: eigenvalues {ev} with multiplicities {', '.join(str(m) for _,m in cntA)}
(summing to {n}, so this is the whole spectrum; `A_{b}` is diagonalisable). -/
theorem {b}A_spectrum :
    """+" ∧\n    ".join(stmts)+" := by\n  refine ⟨"+", ".join(["?_"]*len(stmts))+"⟩\n"+"\n".join(proofs)+"\n")
    cp=" * ".join(f"(X - C ({fr(cA*z)} : {K})) ^ {m}" for z,m in cntA)
    out.append(f"""/-- **Characteristic polynomial of `A_{b}`**. -/
theorem {b}A_charpoly : ({b}A{Kp}).charpoly = {cp} := by
  rw [{b}A_eq, charpoly_transport {phi} _ {b}B {b}C {b}K (by decide) {inv} _ {b}_A_eig]
  refine (prod_counts (fun i => {b}DQ i + {b}DH i) (fun z => X - C ({fr(cA)} * (z : {K})))
    [{", ".join(f"({z}, {m})" for z,m in cntA)}] (by decide) (by decide) (by decide)).trans ?_
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  norm_num
  ring
""")
    out.append(f"""/-- **Annihilating polynomial identity for `A_{b}`**: `∏_r (A_{b} - r) = 0` over the displayed eigenvalues. -/
theorem {b}A_annihilator :
    (([{ev}] : List {K}).map fun r => {b}A{Kp} - r • 1).prod = 0 := by
  rw [{b}A_eq]
  exact annihilate_transport {phi} _ ({fr(cA)}) [{", ".join(str(z) for z,_ in cntA)}] (by decide) _
    (by norm_num)
""")
    out.append(f"""/-- `Q_{b}` and `H_{b}` commute. -/
theorem {b}QH_comm : {b}Q{Kp} * {b}H{Kp} = {b}H{Kp} * {b}Q{Kp} := by
  rw [{b}Q_eq, {b}H_eq]
  exact commute_transport {phi} _ _ {b}B {b}C {b}K (by decide) {inv} _ _ {b}_Q_eig {b}_H_eig _ _
""")
    stmts=[];proofs=[]
    for (zq,zh),m in cntJ:
        q,h=cQ*zq,cH*zh
        stmts.append(f"finrank {K} ↥(LinearMap.ker (toLin' ({b}Q{Kp} - ({fr(q)} : {K}) • 1)) ⊓\n        LinearMap.ker (toLin' ({b}H{Kp} - ({fr(h)} : {K}) • 1))) = {m}")
        proofs.append(f"""  · rw [{b}Q_eq, {b}H_eq]
    exact (finrank_joint2_transport' {phi} _ _ {b}B {b}C {b}K (by decide) {inv} _ _ {b}_Q_eig
      {b}_H_eig ({fr(cQ)}) ({fr(cH)}) (by norm_num) (by norm_num) {zq} {zh} ({fr(q)}) ({fr(h)})
      (by norm_num) (by norm_num)).trans (by decide)""")
    pairs=", ".join(f"({fr(cQ*a)},{fr(cH*c)})×{m}" for (a,c),m in cntJ)
    out.append(f"""/-- **Joint `(Q_{b}, H_{b})` spectrum**: {pairs}. -/
theorem {b}_joint_spectrum :
    """+" ∧\n    ".join(stmts)+" := by\n  refine ⟨"+", ".join(["?_"]*len(stmts))+"⟩\n"+"\n".join(proofs)+"\n")
    if not co: out.append(f"end {b}\n")
out.append("""/-- The `eo_spectrum` statement (Paper I): `A_eo` has eigenvalues `8/9, 7/9, 5/9`
with multiplicities `2, 3, 7`. -/
theorem eo_spectrum (K : Type*) [Field K] [CharZero K] :
    finrank K ↥(LinearMap.ker (toLin' (eoA K - (8/9 : K) • 1))) = 2 ∧
    finrank K ↥(LinearMap.ker (toLin' (eoA K - (7/9 : K) • 1))) = 3 ∧
    finrank K ↥(LinearMap.ker (toLin' (eoA K - (5/9 : K) • 1))) = 7 :=
  eoA_spectrum K

end RubikSpectralCert
""")
open('RubikSpectralCert/CoreSpectra.lean','w').write("\n".join(out))
