// Independent, untrusted census of the two-finalist rectangle policy.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <string_view>
#ifdef __BMI2__
#include <immintrin.h>
#endif
#include <tuple>
#include <utility>
#include <vector>
#include <omp.h>

using Mask=uint16_t;
using Count=uint64_t;
constexpr Count population=70*70*70, good=64*64*64;
struct Route { uint32_t word; std::array<uint8_t,24> pos; };
static_assert(sizeof(Route)==28);
struct Tail { Mask word; std::array<std::array<Mask,6>,2> bad; };
static_assert(sizeof(Tail)==26);
struct Bits {
    uint64_t lo=0, hi=0;
    void add(unsigned i) { if(i<64) lo|=1ull<<i; else hi|=1ull<<(i-64); }
    unsigned intersect(Bits b) const { return std::popcount(lo&b.lo)+std::popcount(hi&b.hi); }
};
struct Choice {
    std::array<Mask,256> lo,hi,backLo,backHi;
    Bits bad;
    int cost;
    unsigned primary;
};
struct Totals {
    std::array<Count,12> stages{};
    Count all=0;
    std::array<Count,4> classMass{};
    std::array<std::array<std::array<Count,4>,4>,6> tailBuckets{};
    std::array<Count,2> tailOverlap{};
};
std::array<uint8_t,256> rank8;

Choice prepare(const Route& route,const std::array<Mask,6>& bad,int weight) {
    Choice c;
    std::array<unsigned,16> inv;
    for(unsigned j=0;j<16;++j) inv[route.pos[8+j]-8]=j;
    for(unsigned x=0;x<256;++x) {
        unsigned a=0,b=0,d=0,e=0;
        for(unsigned j=0;j<8;++j) if(x>>j&1) {
            a|=1u<<(route.pos[8+j]-8); b|=1u<<(route.pos[16+j]-8);
            d|=1u<<inv[j]; e|=1u<<inv[8+j];
        }
        c.lo[x]=a; c.hi[x]=b; c.backLo[x]=d; c.backHi[x]=e;
    }
    for(Mask x:bad) {
        unsigned y=0;
        for(unsigned j=0;j<8;++j) y|=((x>>route.pos[j])&1)<<j;
        c.bad.add(rank8[y]);
    }
    c.primary=route.word>>2&1;
    c.cost=weight*int(c.primary);
    return c;
}
unsigned compact(unsigned bits, unsigned selection) {
#ifdef __BMI2__
    return _pext_u32(bits,selection);
#else
    unsigned result=0;
    unsigned position=0;
    while(selection) {
        unsigned source=std::countr_zero(selection);
        result|=((bits>>source)&1u)<<position;
        selection&=selection-1;
        ++position;
    }
    return result;
#endif
}

Bits pull(const Choice& c,const std::array<Mask,6>& src,unsigned coarse) {
    Bits result;
    for(Mask m:src) {
        unsigned input=c.backLo[m&255]|c.backHi[m>>8];
        unsigned ordinal=rank8[compact(input,coarse)];
        result.add(ordinal);
    }
    return result;
}
int weighted(unsigned word,const std::array<int,61>& w) {
    int cost=0;
    for(unsigned j=0;j<6;++j) if(word>>j&1) cost+=w[31+j];
    return cost;
}
struct OverlapClass {
    unsigned tag=3;
    std::vector<uint64_t> neighbors;
};

OverlapClass classifyOverlap(const std::vector<Choice>& choices) {
    // The singleton may be nominated twice, sharing all six bad palettes.
    if(choices.size()==1) return {3,{1}};
    assert(choices.size()<64);
    std::vector<std::array<uint64_t,4>> adjacency(choices.size());
    std::array<unsigned,4> edges{},vertices{};
    for(unsigned i=0;i<choices.size();++i) for(unsigned j=i+1;j<choices.size();++j) {
        const unsigned overlap=choices[i].bad.intersect(choices[j].bad);
        assert(overlap<=6 && overlap%2==0);
        const unsigned tag=overlap/2;
        ++edges[tag];
        adjacency[i][tag]|=uint64_t(1)<<j;
        adjacency[j][tag]|=uint64_t(1)<<i;
    }
    for(const auto& row:adjacency)
        for(unsigned tag=0;tag<4;++tag) vertices[tag]+=row[tag]!=0;
    unsigned tag=0;
    for(unsigned k=1;k<4;++k)
        if(std::pair(vertices[k],edges[k])>std::pair(vertices[tag],edges[tag])) tag=k;
    OverlapClass result;
    result.tag=tag;
    for(const auto& row:adjacency)
        result.neighbors.push_back(row[tag]);
    return result;
}

using PairPrices=std::array<std::array<int64_t,4>,128*128>;

PairPrices makePairPrices() {
    constexpr std::array<int,7> prices{712,63742,54099,19191,32505,4976,10140};
    std::array<int,128> score{};
    for(unsigned bits=0;bits<128;++bits)
        for(unsigned j=0;j<prices.size();++j) score[bits]+=(bits>>j&1)*prices[j];
    PairPrices pairPrices{};
    for(unsigned a=0;a<128;++a) for(unsigned b=0;b<128;++b) for(unsigned tag=0;tag<4;++tag) {
        const unsigned lo=(6-2*tag)*4096, hi=67032-6728*tag;
        pairPrices[a*128+b][tag]=int64_t(343000)*score[a]
            - int64_t(lo)*score[a&~b] + int64_t(hi)*score[b&~a];
    }
    return pairPrices;
}

std::pair<unsigned,unsigned> chooseOverlapPair(
    const OverlapClass& group, const std::vector<unsigned>& bits, const PairPrices& prices) {
    int64_t best=INT64_MAX;
    std::pair<unsigned,unsigned> selected{};
    for(unsigned a=0;a<bits.size();++a) {
        auto available=group.neighbors[a];
        while(available) {
            const unsigned b=std::countr_zero(available);
            const auto cost=prices[bits[a]*128+bits[b]][group.tag];
            if(cost<best) {
                best=cost;
                selected={a,b};
            }
            available&=available-1;
        }
    }
    assert(best<INT64_MAX);
    return selected;
}

template<class T> void get(std::ifstream& in,T* x,size_t n) {
    in.read(reinterpret_cast<char*>(x),sizeof(T)*n); assert(in);
}
int main(int argc,char**argv) {
    std::ifstream file(argv[1],std::ios::binary);
    std::array<uint32_t,2> sizes; get(file,sizes.data(),2);
    std::array<int,61> weights; get(file,weights.data(),weights.size());
    std::array<Mask,6> tip; get(file,tip.data(),tip.size());
    std::vector<Mask> mass(sizes[0]),len(sizes[0]); get(file,mass.data(),mass.size()); get(file,len.data(),len.size());
    std::vector<Route> routes(sizes[1]); get(file,routes.data(),routes.size());
    auto tail=std::vector<Tail>(65536); get(file,tail.data(),tail.size());
    std::vector<unsigned> start(sizes[0]+1);
    for(unsigned i=0;i<len.size();++i) start[i+1]=start[i]+len[i];
    assert(start.back()==routes.size());
    unsigned p=0;
    for(unsigned i=0;i<256;++i) if(std::popcount(i)==4) rank8[i]=p++;
    std::vector<Mask> masks;
    std::vector<int> costs(65536);
    for(unsigned i=0;i<65536;++i) if(std::popcount(i)==8) {
        masks.push_back(i); costs[i]=weighted(tail[i].word,weights);
    }
    const std::string_view mode=argc>=3?argv[2]:"";
    const bool constantOverlap=mode=="--constant-overlap";
    const bool marginal=mode=="--first-overlap" || constantOverlap;
    std::vector<uint8_t> classTags;
    if(constantOverlap && argc>=5) classTags.resize(len.size());
    const auto pairPrices=constantOverlap?makePairPrices():PairPrices{};
    unsigned begin=argc>=3 && !marginal?std::stoul(argv[2]):0;
    unsigned end=argc>=4?std::min<unsigned>(len.size(),std::stoul(argv[3])):len.size();
    auto time=omp_get_wtime();
    Totals total;
    constexpr unsigned chunk=4096;
    for(unsigned base=begin;base<end;base+=chunk) {
        #pragma omp parallel
        {
            Totals worker;
            std::vector<Choice> options;
            #pragma omp for schedule(dynamic,16)
            for(int x=base;x<int(std::min(base+chunk,end));++x) {
                if(mass[x]==0) continue;
                options.clear();
                for(unsigned r=start[x];r<start[x+1];++r) options.push_back(prepare(routes[r],tip,weights[2]));
                assert(!options.empty());
                Totals local;
                OverlapClass group;
                std::vector<unsigned> destinations, bits;
                if(constantOverlap) {
                    group=classifyOverlap(options);
                    worker.classMass[group.tag]+=mass[x];
                    if(!classTags.empty()) classTags[x]=group.tag;
                    local.stages[3]=masks.size()*(4824+8192*group.tag);
                    destinations.resize(options.size());
                    bits.resize(options.size());
                }
                for(Mask y:masks) {
                    unsigned a=0,b=0,ya=0,yb=0;
                    if(constantOverlap) {
                        for(unsigned j=0;j<options.size();++j) {
                            const auto& r=options[j];
                            destinations[j]=r.lo[y&255]|r.hi[y>>8];
                            bits[j]=r.primary|(((tail[destinations[j]].word&63)^40)<<1);
                        }
                        std::tie(a,b)=chooseOverlapPair(group,bits,pairPrices);
                        ya=destinations[a];
                        yb=destinations[b];
                    } else {
                        int score0=1<<30,score1=1<<30;
                        for(unsigned j=0;j<options.size();++j) {
                            const Choice& c=options[j];
                            unsigned dest=c.lo[y&255]|c.hi[y>>8];
                            int cost=c.cost+costs[dest];
                            if(cost<score0) {
                                score1=score0;b=a;yb=ya;
                                score0=cost;a=j;ya=dest;
                            } else if(cost<score1) { score1=cost;b=j;yb=dest; }
                        }
                    }
                    // Each overlap counts input palettes that fail both candidates'
                    // corresponding preferred finisher.
                    std::array<unsigned,3> overlap{6,6,6};
                    if(options.size()>1) {
                        overlap[0]=constantOverlap?2*group.tag:options[a].bad.intersect(options[b].bad);
                        const unsigned left=y,right=65535^y;
                        overlap[1]=pull(options[a],tail[ya].bad[0],left).intersect(pull(options[b],tail[yb].bad[0],left));
                        overlap[2]=pull(options[a],tail[ya].bad[1],right).intersect(pull(options[b],tail[yb].bad[1],right));
                    } else { b=a;yb=ya; }
                    // Switch to the second route on G1 ∖ G0, where each Gi is
                    // a product of three 64-element good-palette sets.
                    const unsigned second=good-(58+overlap[0])*(58+overlap[1])*(58+overlap[2]);
                    const unsigned first=population-second;
                    auto splitterTally=[&](bool aBit,bool bBit) -> Count {
                        if(!marginal) return first*aBit+second*bBit;
                        // The two tail overlaps are each between zero and six.
                        const unsigned lo=(6-overlap[0])*4096;
                        const unsigned hi=67032-3364*overlap[0];
                        if(aBit) return bBit?population:population-lo;
                        return bBit?hi:0;
                    };
                    local.stages[2]+=splitterTally(options[a].primary,options[b].primary);
                    unsigned wa=tail[ya].word, wb=tail[yb].word;
                    // In marginal mode tally the rare value directly at every stage.
                    if(marginal) {
                        wa^=(1<<3)|(1<<5);
                        wb^=(1<<3)|(1<<5);
                    }
                    for(unsigned j=0;j<6;++j) {
                        const unsigned firstBit=wa>>j&1, secondBit=wb>>j&1;
                        local.stages[4+j]+=splitterTally(firstBit,secondBit);
                        if(constantOverlap)
                            local.tailBuckets[j][group.tag][2*firstBit+secondBit]++;
                    }
                    if(constantOverlap)
                        for(unsigned j=0;j<2;++j) local.tailOverlap[j]+=overlap[1+j];
                    // On any first-route bad palette, G0 already fails. Remove
                    // the assignments on which the second route fixes all three.
                    if(!constantOverlap) local.stages[3]+=6*70*70-(6-overlap[0])*64*64;
                    local.stages[10]+=6*70*70-(6-overlap[1])*64*64;
                    local.stages[11]+=6*70*70-(6-overlap[2])*64*64;
                }
                local.all=population*masks.size();
                worker.all+=mass[x]*local.all;
                for(unsigned j=0;j<worker.stages.size();++j) worker.stages[j]+=mass[x]*local.stages[j];
                if(constantOverlap) {
                    for(unsigned j=0;j<6;++j) for(unsigned bits=0;bits<4;++bits)
                        worker.tailBuckets[j][group.tag][bits]+=mass[x]*local.tailBuckets[j][group.tag][bits];
                    for(unsigned j=0;j<2;++j) worker.tailOverlap[j]+=mass[x]*local.tailOverlap[j];
                }
            }
            #pragma omp critical
            {
                total.all+=worker.all;
                for(unsigned tag=0;tag<4;++tag) total.classMass[tag]+=worker.classMass[tag];
                for(unsigned j=0;j<worker.stages.size();++j) total.stages[j]+=worker.stages[j];
                if(constantOverlap) {
                    for(unsigned j=0;j<6;++j) for(unsigned tag=0;tag<4;++tag) for(unsigned bits=0;bits<4;++bits)
                        total.tailBuckets[j][tag][bits]+=worker.tailBuckets[j][tag][bits];
                    for(unsigned j=0;j<2;++j) total.tailOverlap[j]+=worker.tailOverlap[j];
                }
            }
        }
        if(base+chunk>=end || (base-begin)/chunk%8==0) {
            std::cout<<std::min(base+chunk,end)<<' '<<total.all;
            for(Count x:total.stages) std::cout<<' '<<x;
            std::cout<<" seconds "<<(omp_get_wtime()-time)<<std::endl;
        }
    }
    if(constantOverlap) {
        std::cout<<"overlap-classes";
        for(Count mass:total.classMass) std::cout<<' '<<mass;
        std::cout<<std::endl;
    }
    if(!classTags.empty()) {
        std::ofstream output(argv[4],std::ios::binary);
        output.write(reinterpret_cast<const char*>(classTags.data()),classTags.size());
        if(!output) return 1;
    }
    if(constantOverlap && argc>=6) {
        std::ofstream output(argv[5]);
        for(unsigned j : {0, 1, 2, 3, 5}) {
            output<<31+j;
            for(const auto& group:total.tailBuckets[j])
                for(Count mass:group) output<<' '<<mass;
            output<<'\n';
        }
        output<<47<<' '<<total.tailOverlap[0]<<'\n';
        output<<54<<' '<<total.tailOverlap[1]<<'\n';
        if(!output) return 1;
    }
}
