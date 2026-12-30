#include <algorithm>
#include <cstdio>
#include <vector>
using namespace std;
constexpr int DEPTH=28, N=514229, CAP=200000;
int spf[N+1], dd[N+1], aa[N+1], bb[N+1];
void go(int a,int b,int d){
 if(a>b && d<dd[a]) dd[a]=d,aa[a]=a,bb[a]=b;
 if(d==DEPTH) return;
 go(a,a+b,d+1);go(a+b,b,d+1);
}
int main(){
 fill(dd,dd+N+1,99);
 for(int i=2;i<=N;i++) if(!spf[i]) for(int j=i;j<=N;j+=i) if(!spf[j]) spf[j]=i;
 // We need only the minimum depth for each maximum coordinate n. Swapping
 // coordinates preserves depth. For n>b, (n,b)=R(n-b,b), while
 // (n,n-b)=R(b,n-b); their parents are coordinate swaps, so the two
 // right-children have equal depth and lie in opposite root subtrees.
 // (For n=2,b=1 they coincide.) Thus one child is in this R-root subtree,
 // and both have first coordinate larger than second. The filter below
 // therefore omits no minimum depth by maximum coordinate.
 go(2,1,2);
 static int k[N+1],m[N+1];fill(k,k+N+1,99);
 for(int n=2;n<=N;n++) if(dd[n]<99)
  for(int x=n;x>1;){int p=spf[x]; if(dd[n]<k[p])k[p]=dd[n],m[p]=n;while(x%p==0)x/=p;}
 vector<int> f={0,1};while(f.back()<N) f.push_back(f.back()+f[f.size()-2]);
 puts("p,k,kF,mult,other,exact_p_cost,exact_p_other");
 for(int p=2;p<=CAP;p++) if(spf[p]==p) {
   int kf=lower_bound(f.begin(),f.end(),p)-f.begin()-1;
   printf("%d,%d,%d,%d,%d,%d,%d\n",p,k[p],kf,m[p],bb[m[p]],dd[p],bb[p]);}
}
