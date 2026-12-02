#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <limits>
#include <string>
#include <vector>

using Count=std::int64_t;
using Mask=std::uint16_t;
using Word=std::uint32_t;
// Every root is an eight-of-24 mask; every tail mask is eight-of-16.
constexpr unsigned masks24=735471, masks16=12870, paths=8, featureMask=(1<<14)-1;
constexpr Count denominator=9800;
struct Route { Word word; std::array<std::uint8_t,24> positions; };
static_assert(sizeof(Route)==28);
struct Bits {
    std::uint64_t lo,hi;
    Bits operator&(Bits b) const {return {lo&b.lo,hi&b.hi};}
    Bits operator~() const {return {~lo,~hi};}
    explicit operator bool() const {return lo||hi;}
    int count() const {return std::popcount(lo)+std::popcount(hi);}
    void add(unsigned j) { if(j<64) lo|=1ull<<j; else hi|=1ull<<(j-64); }
};
constexpr Bits full{~0ull,63};
struct Table {
    std::array<Mask,256> low,high;
    std::array<Bits,7> tip{};
    Bits preferred{};
    Count cost;
    Word word;
};
using Tables=std::array<Table,paths>;
struct Results {
    std::array<Count,31> first{};
    std::array<Count,65536> second{};
};

Table prepare(const Route& route,const std::array<int,25>& weights,const std::array<int,256>& tip) {
    Table ans;
    ans.word=route.word;
    ans.cost=0;
    for(Word b=route.word;b;b&=b-1) ans.cost+=weights[std::countr_zero(b)]*denominator;
    for (unsigned x=0;x<256;++x) {
        unsigned left=0,right=0;
        for(int i=0;i<8;++i) if ((x>>i)&1) {
            left|=1u<<(route.positions[8+i]-8);
            right|=1u<<(route.positions[16+i]-8);
        }
        ans.low[x]=left;
        ans.high[x]=right;
    }
    unsigned j=0;
    for(unsigned p=0;p<256;++p) if(std::popcount(p)==4) {
        unsigned code=0;
        for(int i=0;i<8;++i) code|=((p>>i)&1)<<route.positions[i];
        unsigned spelling=tip[code];
        for(unsigned z=0;z<7;++z) if((spelling>>z)&1) ans.tip[z].add(j);
        if(bool(spelling&1)==(weights[24]<0)) ans.preferred.add(j);
        ++j;
    }
    assert(j==70);
    return ans;
}

void run(const Tables& choices,unsigned length,const std::array<Mask,masks16>& input,
         const std::array<Count,1<<14>& scores,Count penalty,Results& result) {
    std::array<Count,paths> ways{};
    for(Mask mask:input) {
        std::array<Mask,paths> outputs;
        std::array<Count,paths> cost;
        for(unsigned i=0;i<length;++i) {
            auto& choice=choices[i];
            Mask out=choice.low[mask&255]|choice.high[mask>>8];
            outputs[i]=out;
            cost[i]=choice.cost+scores[out&featureMask];
        }
        for(Bits rest=full;rest;) {
            Count best=std::numeric_limits<Count>::max();
            int winner=-1;
            Bits group{};
            for(unsigned i=0;i<length;++i) {
                Bits prefer=rest&choices[i].preferred;
                Count value=cost[i]+(prefer?0:penalty);
                if(value<best) {
                    best=value; winner=i; group=prefer?prefer:rest;
                }
            }
            assert(winner>=0);
            rest=rest&~group;
            int size=group.count();
            auto& selected=choices[winner];
            ways[winner]+=size;
            result.second[outputs[winner]]+=size;
            for(int j=0;j<7;++j) result.first[24+j]+=(selected.tip[j]&group).count();
        }
    }
    for(unsigned i=0;i<length;++i)
        for(Word b=choices[i].word;b;b&=b-1) result.first[std::countr_zero(b)]+=ways[i];
}

void countRoot(const std::array<Route,paths>& routes,const std::array<int,25>& weights,
               const std::array<int,256>& tip,const std::array<Mask,masks16>& masks,
               const std::array<Count,1<<14>& scores,Results& result) {
    Tables options;
    unsigned length=0;
    for(const auto& route:routes) {
        if(route.word==0xffffffffu) break;
        options[length++]=prepare(route,weights,tip);
    }
    assert(length>0);
    run(options,length,masks,scores,std::abs(weights[24])*denominator,result);
}

void writeBlocks(const std::vector<std::array<Route,paths>>& roots,const std::array<int,25>& weights,
                 const std::array<int,256>& tip,const std::array<Mask,masks16>& masks,
                 const std::array<Count,1<<14>& scores,unsigned blockSize,const char* path) {
    static_assert(std::endian::native==std::endian::little);
    assert(blockSize>0 && blockSize*paths*70<65536);
    std::ofstream output(path,std::ios::binary);
    assert(output);
    for(unsigned start=0;start<roots.size();start+=blockSize) {
        Results total;
        unsigned end=std::min<unsigned>(start+blockSize,roots.size());
        for(unsigned i=start;i<end;++i) countRoot(roots[i],weights,tip,masks,scores,total);
        std::array<std::uint16_t,masks16> dense{};
        for(unsigned i=0;i<masks.size();++i) {
            assert(total.second[masks[i]]<65536);
            dense[i]=total.second[masks[i]];
        }
        output.write(reinterpret_cast<const char*>(total.first.data()),sizeof(total.first));
        output.write(reinterpret_cast<const char*>(dense.data()),sizeof(dense));
    }
    assert(output);
}

int main(int argc,char** argv) {
    assert(argc==5 || argc==7);
    std::ifstream scoring(argv[1]), pathsFile(argv[2],std::ios::binary);
    unsigned lo=std::stoul(argv[3]), hi=std::stoul(argv[4]);
    assert(lo<=hi && hi<=masks24);
    std::array<int,25> weights;
    std::array<int,256> tip;
    std::array<Count,1<<14> scores;
    std::array<Mask,masks16> masks;
    for(int& w:weights) scoring>>w;
    for(int& w:tip) scoring>>w;
    for(auto& n:scores) scoring>>n;
    for(auto& w:masks) scoring>>w;
    assert(scoring);
    std::vector<std::array<Route,paths>> roots(hi-lo);
    pathsFile.seekg(lo*sizeof(roots[0]));
    pathsFile.read(reinterpret_cast<char*>(roots.data()),roots.size()*sizeof(roots[0]));
    assert(pathsFile);
    if(argc==7) {
        writeBlocks(roots,weights,tip,masks,scores,std::stoul(argv[5]),argv[6]);
        return 0;
    }
    Results result;
    #pragma omp parallel
    {
        Results local;
        #pragma omp for schedule(dynamic,32)
        for(unsigned i=0;i<roots.size();++i) countRoot(roots[i],weights,tip,masks,scores,local);
        #pragma omp critical
        {
            for(unsigned i=0;i<31;++i) result.first[i]+=local.first[i];
            for(unsigned i=0;i<65536;++i) result.second[i]+=local.second[i];
        }
    }
    Count total=0;
    for(Count n:result.second) total+=n;
    assert(total==Count(hi-lo)*masks16*70);
    std::cout<<total<<'\n';
    for(auto v:result.first) std::cout<<v<<' ';
    std::cout<<'\n';
    for(auto v:result.second) std::cout<<v<<' ';
    std::cout<<'\n';
}
