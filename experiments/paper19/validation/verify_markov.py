
from fractions import Fraction as F
W3 = [[1080,0,0,0,0,0,0,0,0],
[0,88,0,0,8,12,0,0,0],
[0,0,1404,0,0,234,468,0,0],
[0,0,0,936,0,432,0,0,36],
[0,8,0,0,22,24,0,0,0],
[0,12,234,432,24,936,468,0,0],
[0,0,468,0,0,468,2034,0,594],
[0,0,0,0,0,0,0,144,288],
[0,0,0,36,0,0,594,288,540]]
W=[[F(W3[i][j],3) for j in range(9)] for i in range(9)]
d=[20,2,39,26,1,39,66,8,27]
q=[F(x,6) for x in [6,5,5,3,2,3,4,0,2]]
h=[F(x,3) for x in [3,3,2,3,3,2,1,3,1]]
off=sum(W[i][j] for i in range(9) for j in range(9) if i!=j)
tot=sum(sum(r) for r in W)
print("1 offdiag",off, "total",tot, "diag", tot-off)
hid=2*(8+156+96); print("2 hidden",hid)
print("3 ratio",F(hid)/off, float(F(hid)/off))
print("4 ratio",F(hid)/tot, float(F(hid)/tot))
# check hidden edges are within layers: S5S6, S6S7, S8S9 idx (4,5),(5,6),(7,8)
lay=lambda a,i: a*q[i]+(1-a)*h[i]
a=F(2,3)
print(" collisions at 2/3:", [(i+1,j+1) for i in range(9) for j in range(i+1,9) if W[i][j]>0 and lay(a,i)==lay(a,j)])
# 5 derivatives: edge contribution to T from i<j pair is 2*W_ij*(li-lj)^2 (both directions), derivative 4 W (li-lj)(li'-lj')
slope=[q[i]-h[i] for i in range(9)]
edges=[(1,4),(1,5),(2,5),(2,6),(3,5),(3,8),(4,5),(5,6),(6,8),(7,8)]
s=0
for i,j in edges:
    c=4*W[i][j]*(lay(a,i)-lay(a,j))*(slope[i]-slope[j])
    s+=c; print(f"  S{i+1}--S{j+1}: {c}")
print(" sum",s)
# T' from closed form
Tp=lambda a: 2*F(1150,3)*a-480
print(" T'(2/3)", Tp(a))
# 6 K
K=[[W[i][j]/(18*d[i]) for j in range(9)] for i in range(9)]
pi=[F(d[i],228) for i in range(9)]
print("6 K>=0", all(K[i][j]>=0 for i in range(9) for j in range(9)), "rows", [sum(K[i]) for i in range(9)])
print("  pi sum", sum(pi), " db", all(pi[i]*K[i][j]==W[i][j]/4104==pi[j]*K[j][i] for i in range(9) for j in range(9)))
print("  stationary", [sum(pi[i]*K[i][j] for i in range(9)) for j in range(9)]==pi)
# 7 Dirichlet
def T(a): return sum(W[i][j]*(lay(a,i)-lay(a,j))**2 for i in range(9) for j in range(9))
def D(f): return F(1,2)*sum(pi[i]*K[i][j]*(f[i]-f[j])**2 for i in range(9) for j in range(9))
for a0 in [F(0),F(2,3),F(72,115),F(1),F(3,7)]:
    lam=[lay(a0,i) for i in range(9)]
    assert T(a0)==8208*D(lam)
print("7 T = 8208 D_K checked at 5 points; T(2/3)=",T(a))
# 8
print("8", K[4][1], K[5][1], K[6][1])
# layers
L=[[0],[1],[2],[3],[4,5,6],[7,8]]
qmap=[0,1,2,3,4,4,4,5,5]
W6=[[sum(W[i][j] for i in L[C] for j in L[D]) for D in range(6)] for C in range(6)]
dC=[sum(d[i] for i in L[C]) for C in range(6)]
print(" dC",dC)
K6=[[W6[C][D]/(18*dC[C]) for D in range(6)] for C in range(6)]
pi6=[F(x,228) for x in dC]
print(" K6 rows", [sum(r) for r in K6], " K6 = R K J?", all(K6[qmap[i]][D]==sum(pi[k]*sum(K[k][j] for j in L[D]) for k in L[qmap[i]])/pi6[qmap[i]] for i in range(9) for D in range(6)))
def mm(A,B):
    n=len(A); m=len(B[0]); k=len(B)
    return [[sum(A[i][t]*B[t][j] for t in range(k)) for j in range(m)] for i in range(n)]
K2=mm(K,K); K62=mm(K6,K6)
# R K^2 J
def RK2J():
    M=[[F(0)]*6 for _ in range(6)]
    for C in range(6):
        for D in range(6):
            M[C][D]=sum(pi[i]*sum(K2[i][j] for j in L[D]) for i in L[C])/pi6[C]
    return M
M=RK2J()
print("9 fine (K^2)_{2,2}", K2[1][1], float(K2[1][1]))
print("  fine layer return from L2 (R K^2 J)_{L2 L2}", M[1][1])
print("  coarse (Kbar^2)_{L2 L2}", K62[1][1], float(K62[1][1]))
print("  diff", K2[1][1]-K62[1][1], float(K2[1][1]-K62[1][1]))
# 10
Df=[[M[C][D]-K62[C][D] for D in range(6)] for C in range(6)]
print("10 R K^2 J =")
for r in M: print("   ",[str(x) for x in r])
print("  Kbar^2 =")
for r in K62: print("   ",[str(x) for x in r])
print("  defect matrix =")
for r in Df: print("   ",[str(x) for x in r])
print("  trace", sum(Df[C][C] for C in range(6)))
# HS norm: ||A||_HS^2 = sum_{C,D} pibar_C A_CD^2 / pibar_D
# (I-P) K J : fine i, coarse D : sum_{j in D} K_ij - (R K J)_{q(i) D}
E=[[sum(K[i][j] for j in L[D]) - K6[qmap[i]][D] for D in range(6)] for i in range(9)]
hs=sum(pi[i]*E[i][D]**2/pi6[D] for i in range(9) for D in range(6))
print("  HS defect L(P,K)", hs, float(hs))
# alternative: unweighted Frobenius? print
print("  diag defects", [str(Df[C][C]) for C in range(6)])
print("  row sums of defect", [sum(r) for r in Df])
