// Coefficient-free all-position vertex-insertion search; no topological changes.
#include <algorithm>
#include <cmath>
#include <iostream>
#include <random>
#include <vector>
using namespace std;
int main(int argc,char**argv){
 int n,m;cin>>n>>m;vector<vector<int>>adj(n);for(int i=0,u,v;i<m;i++){cin>>u>>v;if(u!=v){adj[u].push_back(v);adj[v].push_back(u);}}
 vector<int> seed(n);for(int&v:seed)cin>>v;
 int runs=argc>1?atoi(argv[1]):20,sweeps=argc>2?atoi(argv[2]):50;
 mt19937 rng(811);vector<int>best=seed;int bestpeak=100000;double bestarea=1e99;
 auto measure=[&](const vector<int>&p){vector<int>done(n);int c=0,peak=0,area=0;for(int v:p){for(int u:adj[v])c+=done[u]?-1:1;done[v]=1;peak=max(peak,c);area+=c;}return pair<int,int>(peak,area);};
 for(int run=0;run<runs;run++){
 vector<int>p=run%3==0?seed:best;
 double scale=run%4==0?0.4:(run%4==1?0.8:1.6);
 for(int s=0;s<sweeps;s++){
  vector<int>visit(n);for(int i=0;i<n;i++)visit[i]=i;shuffle(visit.begin(),visit.end(),rng);
  bool change=false;
  for(int v:visit){
   int oldpos=find(p.begin(),p.end(),v)-p.begin();vector<int>q=p;q.erase(q.begin()+oldpos);
   vector<int>done(n),a(n),b(n);int cut=0,back=0,d=adj[v].size();
   a[0]=0;b[0]=d;
   for(int k=1;k<n;k++){int w=q[k-1];for(int u:adj[w])if(u==v)back++;else cut+=done[u]?-1:1;done[w]=1;a[k]=cut+back;b[k]=cut+d-back;}
   vector<double>pre(n),suf(n);for(int k=0;k<n;k++)pre[k]=(k?pre[k-1]:0)+exp(scale*a[k]);for(int k=n-1;k>=0;k--)suf[k]=(k<n-1?suf[k+1]:0)+exp(scale*b[k]);
   double value=pre[oldpos]+suf[oldpos];int where=oldpos;
   for(int k=0;k<n;k++){double val=pre[k]+suf[k];if(val<value*(1-1e-12)){value=val;where=k;}}
   // Occasional plateau/noise escape, annealed to deterministic descent.
   if(s<sweeps/3&&run>0&&rng()%100<3)where=rng()%n;
   if(where!=oldpos){p=q;p.insert(p.begin()+where,v);change=true;}
  }
  auto [peak,area]=measure(p);if(peak<bestpeak||(peak==bestpeak&&area<bestarea)){bestpeak=peak;bestarea=area;best=p;cerr<<run<<" "<<s<<" peak "<<peak<<" area "<<area<<endl;}
  if(!change)break;
 }
 }
 cout<<bestpeak<<"\n";for(int v:best)cout<<v<<" ";cout<<"\n";
}
