// Exhaustive test of n = L! * t - 1 on an inclusive interval of multipliers.
// Build with c++ -O3 -std=c++17 aligned.cpp -o aligned
// Run with ./aligned L first_multiplier last_multiplier
#include <algorithm>
#include <cmath>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
using U = uint64_t;

struct Prime { unsigned p, inverse; };

unsigned inverse_mod(unsigned a, unsigned p) {
    int64_t t=0, v=1, r=p, s=a;
    while (s) {
        int64_t q=r/s;
        int64_t nt=t-q*v, nr=r-q*s;
        t=v; v=nt; r=s; s=nr;
    }
    return (t+p)%p;
}

// Legendre: v_p((2n)!)-2*v_p(n!), accumulated one power at a time.
unsigned supply(U n, U p) {
    unsigned total=0;
    U twice=2*n;
    while (twice>=p) {
        n/=p; twice/=p;
        total+=twice-2*n;
    }
    return total;
}

unsigned remove_power(U &x, U p) {
    unsigned e=0;
    while (x%p==0) {x/=p; ++e;}
    return e;
}

int main(int argc, char** argv) {
    if (argc!=4) return 2;
    unsigned L=std::stoul(argv[1]);
    U first=std::stoull(argv[2]), last=std::stoull(argv[3]);
    if (!first || last<first || L<2 || L>16) return 2;
    U M=1;
    for (unsigned j=1;j<=L;++j) M*=j;
    if (last>UINT64_MAX/2/M) return 2;
    first=std::max(first, U(L)/M+1);
    U bound=std::sqrt((long double)(M*last))+1;
    std::vector<bool> composite(bound+1);
    std::vector<unsigned> small;
    std::vector<Prime> primes;
    for (U p=2;p<=bound;++p) {
        if(composite[p]) continue;
        if(p<=L) small.push_back(p);
        else primes.push_back({(unsigned)p,inverse_mod(M%p,p)});
        for(U j=p*p;j<=bound;j+=p) composite[j]=true;
    }
    std::vector<U> counts(L+1);
    for (U lo=first;lo<=last;) {
        U hi=std::min(last,lo+1999999), size=hi-lo+1;
        std::vector<uint8_t> active(size,1);
        std::vector<U> rem(size), indices(size);
        std::iota(indices.begin(),indices.end(),0);
        for(unsigned j=1;j<=L && !indices.empty();++j) {
            // The j-th factor of the window is M*t-j = j*((M/j)*t-1).
            // Primes at most L are counted across the whole window at the end.
            U slope=M/j;
            for (U i:indices) {
                U r=slope*(lo+i)-1;
                for (U p:small) remove_power(r,p);
                rem[i]=r;
            }
            for(auto [p,inv]:primes) {
                if(U(p)*p>slope*hi) break;
                // A prime above L divides at most one window term. Since p does
                // not divide M, this term is divisible exactly at t = j/M mod p.
                U root=U(inv)*j%p;
                U offset=(root+p-lo%p)%p;
                for(U i=offset;i<size;i+=p) {
                    if(!active[i]) continue;
                    unsigned e=remove_power(rem[i],p);
                    if (e>supply(M*(lo+i)-1,p)) active[i]=0;
                }
            }
            std::vector<U> next;
            for(U i:indices) {
                if(!active[i]) continue;
                U n=M*(lo+i)-1;
                // Trial division covered every prime up to sqrt(slope*hi).
                // A remaining cofactor greater than 1 is therefore one prime.
                if(rem[i]>1 && !supply(n,rem[i])) { active[i]=0; continue; }
                next.push_back(i);
                if(j==L) {
                    bool ok=true;
                    for(U p:small) {
                        unsigned demand=0;
                        for(unsigned k=0;k<L;++k) {U v=n-k;demand+=remove_power(v,p);}
                        if(demand>supply(n,p)) ok=false;
                    }
                    if(ok) std::cout<<"WITNESS "<<n<<" L "<<L<<" multiplier "<<(lo+i)<<std::endl;
                }
            }
            counts[j]+=next.size();
            indices.swap(next);
        }
        std::cerr<<"through "<<hi<<" survivors";
        for(unsigned j=1;j<=L;++j)std::cerr<<" "<<counts[j];
        std::cerr<<std::endl;
        lo=hi+1;
    }
}
