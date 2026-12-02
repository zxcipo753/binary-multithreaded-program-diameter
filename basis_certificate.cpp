// Independent antichain proof, without decision diagrams. Each bit is a required
// edge in one of three labelled controller relations. A set of programs is
// represented by its inclusion-minimal edge sets.
#include <algorithm>
#include <array>
#include <cstdio>
#include <cstdint>
#include <deque>
#include <map>
#include <tuple>
#include <vector>
#include <cstdlib>

using M=uint64_t;
constexpr int R=3,S=16,H=5,B=3,K=9;
struct Basis {
    std::vector<M> sets;
    bool feasible(M p)const{
        for(M q:sets)if((q&p)==q)return true;
        return false;
    }
    bool add(M p){
        if(feasible(p))return false;
        sets.erase(std::remove_if(sets.begin(),sets.end(),[&](M q){return (q&p)==p;}),sets.end());
        sets.push_back(p);return true;
    }
};
struct Arc{int to;M edge;};
using Layer=std::array<std::array<Basis,2>,S>;
struct Check {
    Layer f[K+1][K+1];
    std::array<std::vector<Arc>,S> arc;
    Check(){
        for(int s=0;s<S;++s)for(int i=0;i<R;++i){
            int bit=2<<i,a=(s%2)+2*bool(s&bit);
            for(int b=0;b<4;++b)if(a!=b){
                int dest=s^((a%2!=b%2)?1:0)^((a/2!=b/2)?bit:0);
                arc[s].push_back({dest,M(1)<<(12*i+3*a+b-(b>a))});
            }
        }
        for(int u=0;u<=K;++u)for(int d=0;d<=K;++d){
            auto& table=f[u][d];
            std::deque<std::tuple<int,int,M>> queue;
            auto add=[&](int s,int flag,M p){
                if(table[s][flag].add(p))queue.emplace_back(s,flag,p);
            };
            if(!u&&!d)add(0,0,0);
            for(int s=0;s<S;++s)for(int flag=0;flag<2;++flag){
                if(u && s%2==0)for(M p:f[u-1][d][s][flag].sets)add(s+1,1,p);
                if(d && s%2==1)for(M p:f[u][d-1][s][flag].sets)add(s-1,1,p);
            }
            while(!queue.empty()){
                auto [s,flag,p]=queue.front();queue.pop_front();
                for(auto e:arc[s])add(e.to,flag|(e.to%2),p|e.edge);
            }
            // Keep the requirement "may or may not visit one" in column zero.
            // This remains a valid predecessor for any step that itself visits one.
            for(auto& row:table)for(M p:row[1].sets)row[0].add(p);
        }
    }
    static std::pair<int,int> fold(int u,int d){
        int a=std::min(u,d),z=u-d;
        a=std::min(a,B);
        if(z>H)z=H+(z-H)%2;
        if(z< -H)z=-H-(-z-H)%2;
        return {a+std::max(0,z),a+std::max(0,-z)};
    }
    const Basis& get(int u,int d,int t,int visit)const{
        auto [a,b]=fold(u,d);return f[a][b][t][visit];
    }
    const Basis& afterEvent(int u,int d,int t,int v,int a,int b)const{
        return get(u+(a==0&&b==1),d+(a==1&&b==0),t,v||(a==1&&b==1));
    }
    bool covered(M p,int u,int d,int visit,int fin,int l,int b,const std::array<int,2>& moves)const{
        // Each move is 4*source+destination in local-high/shared-low coordinates.
        if(!l && get(u,d,fin,visit).feasible(p))return true;
        int passive=0;
        for(int code:moves){
            int v=code/4,w=code%4;
            passive|=1<<(3*v+w-(w>v));
            if(v<2 && w/2==l && afterEvent(u,d,fin,visit,v%2,w%2).feasible(p))return true;
        }
        for(int i=0;i<R;++i){
            int bit=2<<i,old=bool(fin&bit);
            M replaced=(p&~(M(4095)<<(12*i)))|(M(passive)<<(12*i));
            int t=(fin&~bit)|(l*bit);
            if(!old && get(u,d,t,visit).feasible(replaced))return true;
            for(int a=0;a<2;++a)for(int d2=0;d2<2;++d2){
                int w=2*old+d2;
                if(a==w)continue;
                int index=3*a+w-(w>a);
                if((p>>(12*i+index)&1) && afterEvent(u,d,t,visit,a,d2).feasible(replaced))return true;
            }
        }
        return false;
    }
    bool costs()const{
        struct Request{int state,u,d,f;};
        std::map<M,std::vector<Request>> witnesses;
        for(int u=0;u<=K;++u)for(int d=0;d<=K;++d)
            for(int t=0;t<S;++t)for(int v=0;v<=(u+d==0);++v)
                for(M p:f[u][d][t][v].sets)witnesses[p].push_back({t,u,d,v});
        auto id=[](int s,int u,int d,int v){return (((u*(K+1)+d)*S+s)*2+v);};
        long long checked=0;
        for(auto& [p,requests]:witnesses){
            std::array<int,(K+1)*(K+1)*S*2> dist;dist.fill(-1);
            std::array<std::vector<int>,S> graph;
            for(int s=0;s<S;++s)for(auto a:arc[s])if(p&a.edge)graph[s].push_back(a.to);
            std::deque<Request> q;
            auto add=[&](int s,int u,int d,int v,int n){
                int& x=dist[id(s,u,d,v)];
                if(x<0){x=n;q.push_back({s,u,d,v});}
            };
            add(0,0,0,0,0);
            while(!q.empty()){
                auto [s,u,d,v]=q.front();q.pop_front();
                int n=1+dist[id(s,u,d,v)];
                if(!(s%2)&&u<K)add(s+1,u+1,d,1,n);
                if((s%2)&&d<K)add(s-1,u,d+1,1,n);
                for(int t:graph[s])add(t,u,d,v|(t%2),n);
            }
            for(auto [s,u,d,v]:requests){
                int a=dist[id(s,u,d,0)],b=dist[id(s,u,d,1)];
                int value=v||a<0?b:(b<0?a:std::min(a,b));
                int n=R+u+d,limit=std::max(3*n+(v?2:0),n+10);
                if(value<0||value>limit){std::printf("distance failure %d > %d\n",value,limit);return false;}
                ++checked;
            }
        }
        std::printf("shortest path bounds verified for %lld minimal requirements across %zu concrete programs\n",
                    checked,witnesses.size());return true;
    }
    bool prove(){
        long long cases=0,programs=0,closures=0;
        for(int m=0;m<=B;++m)for(int z=-H-2;z<=H+2;++z){
            int u=m+std::max(0,z),d=m+std::max(0,-z);
            for(int s=0;s<S;++s)for(M p:get(u,d,s,0).sets){
                if(!get(u+(s%2==0),d+(s%2==1),s^1,0).feasible(p))return false;
                ++closures;
            }
            for(int ini=0;ini<2;++ini)for(int mid=0;mid<4;++mid)if(ini!=mid)
            for(int shared=0;shared<2;++shared)for(int last=0;last<4;++last){
                int v=(mid&2)+shared;if(v==last)continue;
                for(int l=0;l<8;++l)for(int visit=0;visit<=(u+d==0);++visit){
                    auto& ante=afterEvent(u,d,2*l+shared,visit,ini,mid%2);
                    ++cases;
                    for(M p:ante.sets){
                        ++programs;
                        if(!covered(p,u,d,visit,2*l+last%2,last/2,last%2,
                                    {4*ini+mid,4*v+last})){
                            std::printf("failed program %llu\n",(unsigned long long)p);return false;
                        }
                    }
                }
            }
        }
        std::printf("all %lld implications verified on %lld minimal antecedents; %lld support inclusions\n",cases,programs,closures);return true;
    }
};
int main(){Check q; return q.prove() && q.costs()?0:2;}
