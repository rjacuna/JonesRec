// Numerical orbit-kernel oracle for upstream FireFly. One worker: each probe
// is appended to a private journal; it never updates a mathematical result.
#include "firefly/Reconstructor.hpp"
#include "firefly/ShuntingYardParser.hpp"
#include <chrono>
#include <fstream>
#include <iostream>
#include <map>
#include <stdexcept>
#include <type_traits>
using namespace firefly;

// Many matrix entries share monomials. Evaluate each monomial once per
// point, and reduce rational coefficients only when the prime changes.
class PolynomialMatrix {
  struct Term {mpq_class rational; size_t monomial; FFInt coefficient;};
  std::vector<std::vector<Term>> polynomials;
  std::vector<std::pair<size_t,size_t>> monomials;
  size_t max_u=0,max_s=0;
public:
  PolynomialMatrix(const std::string& file){
    std::ifstream in(file);size_t count;
    if(!(in>>count))throw std::runtime_error("invalid sparse matrix header");
    polynomials.resize(count);std::map<std::pair<size_t,size_t>,size_t> indices;
    for(auto& p:polynomials){
      size_t terms;if(!(in>>terms))throw std::runtime_error("invalid polynomial header");
      for(size_t k=0;k<terms;++k){
        size_t i,j;std::string coefficient;
        if(!(in>>i>>j>>coefficient))throw std::runtime_error("invalid sparse term");
        std::pair<size_t,size_t> exponents{i,j};
        auto found=indices.find(exponents);size_t index;
        if(found==indices.end()){
          index=monomials.size();indices[exponents]=index;monomials.push_back(exponents);
          max_u=std::max(max_u,i);max_s=std::max(max_s,j);
        }else index=found->second;
        mpq_class q(coefficient);q.canonicalize();p.push_back({q,index,FFInt(0)});
      }
    }
    std::string extra;if(in>>extra)throw std::runtime_error("trailing sparse matrix data");
    std::cout<<"ORACLE_COMPILED entries="<<count<<" shared_monomials="<<monomials.size()<<std::endl;
  }
  void precompute_tokens(){
    for(auto& p:polynomials)for(auto& term:p){
      auto num=term.rational.get_num(),den=term.rational.get_den();
      auto d=mpz_fdiv_ui(den.get_mpz_t(),FFInt::p);
      if(!d)throw std::runtime_error("exceptional prime divides input coefficient denominator");
      term.coefficient=FFInt(mpz_fdiv_ui(num.get_mpz_t(),FFInt::p))/FFInt(d);
    }
  }
  std::vector<FFInt> evaluate_pre(const std::vector<FFInt>& values){
    std::vector<FFInt> up(max_u+1,FFInt(1)),sp(max_s+1,FFInt(1));
    for(size_t i=1;i<=max_u;++i)up[i]=up[i-1]*values[0];
    for(size_t i=1;i<=max_s;++i)sp[i]=sp[i-1]*values[1];
    std::vector<FFInt> basis;basis.reserve(monomials.size());
    for(auto m:monomials)basis.push_back(up[m.first]*sp[m.second]);
    std::vector<FFInt> result;result.reserve(polynomials.size());
    for(auto& p:polynomials){
      FFInt c(0);for(auto& term:p)c+=term.coefficient*basis[term.monomial];
      result.push_back(c);
    }
    return result;
  }
};

class Kernel : public BlackBoxBase<Kernel> {
  PolynomialMatrix parser;
  size_t equations, order;
  std::ofstream journal;
public:
  uint64_t probes=0;
  Kernel(const std::string& file,size_t m,size_t d,const std::string& log)
    :parser(file),equations(m),order(d),journal(log,std::ios::app) {
    if(!journal) throw std::runtime_error("cannot open probe journal");
  }
  void prime_changed(){parser.precompute_tokens();}
  template<class F> std::vector<F> operator()(const std::vector<F>& values) {
    if constexpr (!std::is_same<F,FFInt>::value) {
      throw std::runtime_error("scalar oracle requires bunch size one");
    } else {
    auto flat=parser.evaluate_pre(values);
    if(flat.size()!=equations*(order+1)) throw std::runtime_error("matrix shape mismatch");
    std::vector<std::vector<F>> a(equations,std::vector<F>(order+1));
    for(size_t i=0;i<equations;++i)
      for(size_t j=0;j<=order;++j) a[i][j]=flat[i*(order+1)+j];
    // Last column is RHS, i.e. negative of the last orbit vector.
    for(size_t j=0;j<order;++j){
      size_t pivot=j;
      while(pivot<equations && a[pivot][j]==F(0)) ++pivot;
      if(pivot==equations) throw std::runtime_error("exceptional rank-drop probe; no certificate published");
      std::swap(a[j],a[pivot]);
      F inv=F(1)/a[j][j];
      for(size_t k=j;k<=order;++k) a[j][k]*=inv;
      for(size_t i=0;i<equations;++i) if(i!=j){
        F c=a[i][j];
        if(c!=F(0)) for(size_t k=j;k<=order;++k) a[i][k]-=c*a[j][k];
      }
    }
    for(size_t i=order;i<equations;++i)
      if(a[i][order]!=F(0)) throw std::runtime_error("no full-coordinate dependence at probe");
    std::vector<F> result;
    for(size_t j=0;j<order;++j) result.push_back(a[j][order]);
    journal<<FFInt::p<<' '<<values[0].n<<' '<<values[1].n;
    for(auto c:result) journal<<' '<<c.n;
    journal<<'\n';journal.flush();++probes;
    return result;
    }
  }
};

int main(int argc,char**argv){
  try{
    if(argc!=6) throw std::runtime_error("usage: firefly_kernel matrix.txt equations order result.txt probes.txt");
    Kernel kernel(argv[1],std::stoul(argv[2]),std::stoul(argv[3]),argv[5]);
    auto start=std::chrono::steady_clock::now();
    Reconstructor<Kernel> rec(2,1,1,kernel);
    rec.enable_factor_scan();
    rec.enable_shift_scan();
    // Native interpolation is candidate generation. The independent exact
    // checker supplies certification, allowing the upstream factor/shift
    // scans (which its optional safe interpolation mode disables).
    rec.reconstruct();
    std::ofstream out(argv[4],std::ios::app);
    if(!out) throw std::runtime_error("cannot open candidate output");
    for(auto& f:rec.get_result()) out<<f.to_string({"u","s"})<<'\n';
    out<<"1\n";
    std::cout<<"NATIVE_COMPLETED probes="<<kernel.probes<<" wall="
      <<std::chrono::duration<double>(std::chrono::steady_clock::now()-start).count()<<std::endl;
  }catch(const std::exception& e){std::cerr<<e.what()<<std::endl;return 1;}
}
