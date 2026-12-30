#!/usr/bin/env node
// Exact integer certificates for the finite OneMax instances.
// Run: node certify.cjs > certificates.json   OR   node certify.cjs 100
// Only array indices and small counts use Number. All probability bounds,
// comparisons, error estimates and printed decimal bounds use BigInt.
'use strict';
const assert = require('node:assert/strict');
const S=10n**22n;
const zero = n=>Array(n).fill(0n);
const pow = (x,k)=>BigInt(x)**BigInt(k);
const abs = x=>x<0n?-x:x;
const max = (a,b)=>a>b?a:b;
const min = (a,b)=>a<b?a:b;
const ceilDiv=(a,b)=>(a+b-1n)/b; // a >= 0
const sum = xs=>xs.reduce((a,b)=>a+b,0n);
function show(x,k) {
  const y=abs(x).toString().padStart(k+1,'0');
  return (x<0n?'-':'')+y.slice(0,-k)+'.'+y.slice(-k);
}
function pascal(n) {
  const C=[[1n]];
  for (let i=1;i<=n;++i) {
    const row=[1n];
    for (let j=1;j<i;++j) row.push(C[i-1][j-1]+C[i-1][j]);
    row.push(1n);
    C.push(row);
  }
  return C;
}
// Build lower bounds for the probabilities of max(X_1,...,X_m), clipped
// below by lo. mass(h)/den is the single-draw probability for h > lo.
// For F(h)^m take outward-rounded squares (m is a power of 2).
// Each [h,p] entry means the probability of h is at least p/S.
function lowerMax(lo,hi,m,den,mass) {
  let numer=den, lastLower=S;
  const result=[];
  for(let h=hi;h>lo;--h) {
    numer-=mass(h);
    assert(numer>=0n);
    let lower=numer*S/den, upper=ceilDiv(numer*S,den);
    for (let j=1;j<m;j*=2) {
      lower=lower*lower/S;
      upper=ceilDiv(upper*upper,S);
    }
    if(lastLower>upper) result.push([h,lastLower-upper]);
    if(lower===0n) return result; // discarded mass is charged to the error budget
    lastLower=lower;
  }
  if(lastLower>0n) result.push([lo,lastLower]);
  return result;
}

// For h helpful flips, the single crossover gain plus (k-h) has PGF
// (m-1 + z)^h (1 + (m-1)z)^(k-h) / m^k. As h increases, divide the
// numerator by (1 + (m-1)z), then multiply by (m-1 + z), both exactly.
function conditional(k,m,C) {
  const den=pow(m,k), a=BigInt(m-1);
  const p=C[k].map((v,j)=>v*a**BigInt(j));
  const laws=[];
  for(let h=0;h<=k;++h) {
    laws.push(lowerMax(Math.max(0,2*h-k),h,m,den,g=>p[g+k-h]));
    if(h===k) break;
    let prev=0n;
    for(let j=0;j<=k;++j) {
      const curr=p[j]-a*prev;
      p[j]=prev+a*curr;
      prev=curr;
    }
    assert(prev===0n);
  }
  return laws;
}
function kernel(n,m,C) {
  const row=Array.from({length:n+1},(_,d)=>zero(d+1));
  const den=pow(n,n)-pow(n-m,n);
  const cost=BigInt(m)*(2n*pow(n,n)-pow(n-1,n)-pow(n-m+1,n))*S/den;
  for(let k=1;k<=n;++k) {
    const wk=S*C[n][k]*pow(m,k)*pow(n-m,n-k)/den;
    if(wk===0n) continue;
    const laws=conditional(k,m,C);
    for(let d=1;d<=n;++d) {
      const terms=lowerMax(Math.max(0,k-n+d),Math.min(k,d),m,C[n][k],
        h=>C[d][h]*C[n-d][k-h]);
      for(const [h,wh] of terms) {
        const w=wk*wh;
        for(const [g,wg] of laws[h]) row[d][g]+=w*wg;
      }
    }
  }
  const missing=zero(n+1);
  for(let d=1;d<=n;++d) {
    for(let g=0;g<=d;++g) row[d][g]/=S*S;
    missing[d]=S-sum(row[d]);
    assert(missing[d]>=0n);
  }
  return {m,cost,row,missing};
}
function certify(n,actions,C,G,D) {
  // gamma = G/D. u/S and j/S are trial approximations. Any approximations
  // would do, because the proof below checks the Bellman residual directly.
  const u=zero(n+1), j=zero(n+1), policy=[];
  let pMin=S;
  for(let d=1;d<=n;++d) {
    let best;
    for(const a of actions) {
      const w=a.row[d];
      let val=-D*a.cost*S;
      for(let g=1;g<=d;++g) val+=w[g]*(D*BigInt(g)*S+G*u[d-g]);
      val/=D*S-G*w[0];
      if(!best||val>u[d]) { best=a; u[d]=val; }
    }
    policy.push(best.m);
    const w=best.row[d];
    let cost=best.cost*S;
    for(let g=1;g<=d;++g) cost+=w[g]*j[d-g];
    j[d]=cost/(S-w[0]);
    pMin=min(pMin,sum(w)-w[0]);
  }
  assert(pMin>0n);
  const maxU=u.map(abs).reduce(max), maxJ=j.map(abs).reduce(max);
  const bound=D*BigInt(n)*S+G*maxU;
  let r=0n, rJ=0n, excess;
  for(let d=1;d<=n;++d) for(const a of actions) {
    const w=a.row[d];
    // Integer q/(D*S^2) approximates expected single-step reward plus
    // discounted continuation at u/S, less u[d]/S. Allow for missing
    // transition mass and less than 1/S error on the one-step cost.
    let q=-D*S*(a.cost+u[d]);
    for(let g=0;g<=d;++g) q+=w[g]*(D*BigInt(g)*S+G*u[d-g]);
    const e=bound*a.missing[d]+D*S;
    if(a.m===policy[d-1]) {
      r=max(r,abs(q)+e);
      let z=S*(a.cost-j[d]);
      for(let g=0;g<=d;++g) z+=w[g]*j[d-g];
      rJ=max(rJ,abs(z)+maxJ*a.missing[d]+S);
    } else excess=(excess===undefined?q+e:max(excess,q+e));
  }
  // E[tau] <= n / (pMin/S) because d never increases. If gamma < 1,
  // we may instead bound the discounted number of steps by 1/(1-gamma).
  const T=ceilDiv(BigInt(n)*S,pMin);
  const H=G===D?T:min(T,ceilDiv(D,D-G));
  // Both terms V(s) and gamma E V(s') differ from the trial values by
  // at most H*r/(D*S^2) each.
  const gap=-excess-2n*H*r;
  assert(gap>0n,'The bounds did not certify strict optimality.');
  const initialMeanNumer=sum(j.map((v,d)=>v*C[n][d]));
  const norm=pow(2,n), eps=T*rJ;
  const lower=initialMeanNumer*S-eps*norm, upper=initialMeanNumer*S+eps*norm;
  assert(lower>0n);
  const digits=9, unit=pow(10,digits);
  return {gamma:G.toString()+'/'+D.toString(), policy_d_1_to_n:policy,
    minBellmanGap_lower:show(gap*unit/(D*S*S),digits),
    J_lower:show(lower*unit/(norm*S*S),digits),
    J_upper:show(ceilDiv(upper*unit,norm*S*S),digits),
    uniform_time_bound:T.toString(), discounted_time_bound:H.toString(),
    residual_units_D_times_S_squared:r.toString(),
    max_deviation_upper_units_D_times_S_squared:excess.toString(),
    cost_residual_units_S_squared:rJ.toString()};
}
function run(n) {
  assert(Number.isInteger(n)&&n>=3&&n<=300&&(n&(n-1))!==0);
  const C=pascal(n), actions=[];
  for(let m=1;m<n;m*=2) actions.push(kernel(n,m,C));
  const maxMissing=actions.map(a=>a.missing.reduce(max)).reduce(max);
  const certs=[[99n,100n],[199n,200n],[4999n,5000n],[1n,1n]]
    .map(([G,D])=>certify(n,actions,C,G,D));
  return {n,S:S.toString(),maxMissing_units_S:maxMissing.toString(),certs};
}
const sizes=process.argv.length>2?process.argv.slice(2).map(Number):[50,100,200,300];
console.log(JSON.stringify(sizes.map(run),null,2));
