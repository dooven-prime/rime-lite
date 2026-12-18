"""Extract the repo's generator data *from the repo's own rho() matrices* (rime/cubie.py) and emit Lean literals.
Run: PYTHONPATH=/workspace/rime-lite ../../venv/bin/python extract_repo.py > ../RubikSpectralCert/RepoData.lean"""
import sys; sys.path.insert(0,'/workspace/rime-lite')
import numpy as np
from rime.cubie import CubieMove
keys=CubieMove.basic_generators          # order: axis, side(-1,+1), dir(-1,+1,+2)
moves=CubieMove.prim_moves
w=np.exp(2j*np.pi/3)
CP=[];CO=[];EP=[];EO=[]
for k in keys:
    R=moves[k].rho()
    Cp,Ep,Co,Eo=R[:64,:64],R[64:208,64:208],R[208:216,208:216],R[216:228,216:228]
    # Cp = kron(P, I8): P[a,a'] = Cp[8a, 8a']
    P=np.real(Cp[::8,::8]); assert np.allclose(Cp,np.kron(P,np.eye(8)))
    Q=np.real(Ep[::12,::12]); assert np.allclose(Ep,np.kron(Q,np.eye(12)))
    cp=[int(np.argmax(P[:,i])) for i in range(8)]; ep=[int(np.argmax(Q[:,i])) for i in range(12)]
    co=[];eo=[]
    for i in range(8):
        z=Co[cp[i],i]; e=[j for j in range(3) if abs(z-w**j)<1e-9]; assert len(e)==1; co.append(e[0])
    for i in range(12):
        z=Eo[ep[i],i]; assert abs(abs(z)-1)<1e-9; eo.append(0 if z.real>0 else 1)
    CP.append(cp);CO.append(co);EP.append(ep);EO.append(eo)
def vec(v): return "![" + ", ".join(map(str,v)) + "]"
def tab(name,typ,rows): return f"def {name} : Fin 18 → {typ} := ![\n  " + ",\n  ".join(vec(r) for r in rows) + "]\n"
out=["import Mathlib","","/-! Generator data extracted from the repository's own `CubieMove.rho()` matrices",
     "(`rime/cubie.py`, rime-lite commit a4b693e) by `tools/extract_repo.py`.",
     "Generator order is the repo's `basic_generators`: axis ∈ {0,1,2}, side ∈ {-1,+1}, direction ∈ {-1,+1,+2}. -/","",
     "namespace RubikSpectralCert.Repo",""]
out.append(tab("cp","Fin 8 → Fin 8",CP)); out.append(tab("co","Fin 8 → ZMod 3",CO))
out.append(tab("ep","Fin 12 → Fin 12",EP)); out.append(tab("eo","Fin 12 → ZMod 2",EO))
# summed block cores straight from rho()
Rs=sum(moves[k].rho() for k in keys)
cpS=np.real(Rs[:64:8,:64:8]); epS=np.real(Rs[64:208:12,64:208:12]); coS=Rs[208:216,208:216]; eoS=np.real(Rs[216:228,216:228])
def mat(name,M,n,typ="ℤ"):
    rows="; ".join(", ".join(str(int(round(x))) for x in r) for r in M)
    return f"/-- Σ_g of the repo block core (exact integer entries). -/\ndef {name} : Matrix (Fin {n}) (Fin {n}) {typ} := !![{rows}]\n"
out.append(mat("cpSum",cpS,8)); out.append(mat("epSum",epS,12)); out.append(mat("eoSum",eoS,12))
# co: 2*Σ = a + b*sqrt(-3)
a=np.round(2*coS.real).astype(int); b=np.round(2*coS.imag/np.sqrt(3)).astype(int)
assert np.allclose(2*coS, a+1j*np.sqrt(3)*b)
rows="; ".join(", ".join(f"⟨{a[i,j]}, {b[i,j]}⟩" for j in range(8)) for i in range(8))
out.append(f"/-- 2·Σ_g of the repo co block, entries a + b√-3 encoded as ⟨a, b⟩ : ℤ√(-3). -/\ndef coSum2 : Matrix (Fin 8) (Fin 8) (ℤ√(-3)) := !![{rows}]\n")
out.append("end RubikSpectralCert.Repo\n")
print("\n".join(out))
