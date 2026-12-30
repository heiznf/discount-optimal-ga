#!/usr/bin/env node
// Reproduce the finite-state experiments without simulation or external libraries.
// Usage: node onemax.cjs > results.json    OR    node onemax.cjs 100
// All finite sums use IEEE 754 binary64. No intentional truncation of probability
// tails is performed; this is a numerical cross-check, not an interval proof.
'use strict';
const assert = require('node:assert/strict');
const zeros = k => new Float64Array(k);
const clamp = v => Math.min(1, Math.max(0, v));
const dot = (a, b) => a.reduce((s,x,i) => s+x*b[i], 0);
const total = a => a.reduce((s,x) => s+x, 0);

// Probability masses of Bin(t, p) for all t = 0,...,n.
function binomial(n, p) {
  const rows = [Float64Array.of(1)];
  for (let t=1; t<=n; ++t) {
    const r = zeros(t+1);
    for (let j=0; j<t; ++j) {
      r[j]   += rows[t-1][j]*(1-p);
      r[j+1] += rows[t-1][j]*p;
    }
    rows.push(r);
  }
  return rows;
}

// X has a discrete law on [lo,hi]. Return the law of the maximum of
// m independent X's in place. Work with the survival function for right tails.
function maximize(a, lo, hi, m) {
  let tail=0, prev=0;
  for (let x=hi; x>lo; --x) {
    tail += a[x];
    const s = -Math.expm1(m * Math.log1p(-clamp(tail)));
    a[x] = s-prev;
    prev=s;
  }
  a[lo]=1-prev;
}

// Conditional on k flipped positions and h helpful flips in the best mutant,
// the best net progress is max(0, 2h-k, X_1-Y_1,...,X_m-Y_m).
// X_i ~ Bin(h,1/m), Y_i ~ Bin(k-h,1/m), all independent.
function conditionalProgress(k,h,m,cross) {
  const floor = Math.max(0,2*h-k), pmf = zeros(h+1);
  const plus = cross[h], minus = cross[k-h];
  for (let x=floor+1; x<=h; ++x) {
    for (let y=0; y<=Math.min(k-h,x-floor-1); ++y)
      pmf[x-y] += plus[x]*minus[y];
  }
  maximize(pmf,floor,h,m);
  return pmf;
}

// Transition probabilities P[d][g] and mean evaluation cost of action m.
// All mutants in one generation share K. Each mutant costs one evaluation;
// each crossover child different from BOTH source parents costs one more.
function kernel(n,m,choose) {
  const P = Array.from({length:n+1},(_,d) => zeros(d+1));
  const pk=binomial(n,m/n)[n], norm=total(pk.subarray(1));
  const cross = binomial(n,1/m);
  let cost=0;
  for(let k=1; k<=n; ++k) {
    const weight=pk[k]/norm;
    if(weight===0) continue;
    cost += weight*m*(2-(1-1/m)**k-(1/m)**k);
    const laws = Array.from({length:k+1}, (_,h)=>conditionalProgress(k,h,m,cross));
    const best=zeros(k+1);
    for(let d=1; d<=n; ++d) {
      // h has a hypergeometric law for one mutant. Select the maximum.
      const low=Math.max(0,k-(n-d)), high=Math.min(d,k);
      for(let h=low; h<=high; ++h)
        best[h]=choose[d][h]*choose[n-d][k-h]/choose[n][k];
      maximize(best,low,high,m);
      const row=P[d];
      for(let h=low; h<=high; ++h) {
        const coeff = weight*best[h];
        if (coeff===0) continue;
        const pmf=laws[h];
        for(let g=Math.max(0,2*h-k); g<=h; ++g) row[g]+=coeff*pmf[g];
      }
    }
  }
  let maxMassError=0;
  for(let d=1; d<=n; ++d) {
    maxMassError=Math.max(maxMassError,Math.abs(total(P[d])-1));
    assert(P[d].every(x=>x>=0));
  }
  const b=j=>(1-j/n)**n;
  const closedCost=m*(2-b(1)-b(m-1))/(1-b(m));
  assert(maxMassError<1e-11 && Math.abs(cost-closedCost)<1e-11);
  const improve=P.map(row=>total(row.subarray(1)));
  return {m,cost,P,improve,maxMassError};
}

// Eliminate the diagonal self-loop before taking the maximum. V is optimized
// for discounted net reward. Evaluate the chosen actions separately in J.
function solve(n,actions,start,gamma) {
  const V=zeros(n+1),J=zeros(n+1),hit=zeros(n+1),policy=[];
  let minBellmanGap=Infinity;
  for(let d=1;d<=n;++d) {
    const candidates=[];
    for(const action of actions) {
      const {P,improve,cost}=action;
      const p=improve[d];
      let num=-cost;
      for(let g=1;g<=d;++g)
        num+=P[d][g]*(g+gamma*V[d-g]);
      const den=1-gamma+gamma*p;
      candidates.push({value:num/den,den,action});
    }
    candidates.sort((a,b)=>b.value-a.value);
    V[d]=candidates[0].value;
    for(const c of candidates.slice(1))
      minBellmanGap=Math.min(minBellmanGap,c.den*(V[d]-c.value));
    const {m,P,cost,improve}=candidates[0].action;
    policy.push(m);
    let num=cost, w=0;
    for(let g=1;g<=d;++g) {
      num+=P[d][g]*J[d-g];
      w+=P[d][g]*hit[d-g];
    }
    J[d]=num/improve[d];
    hit[d]=d===1?1:w/improve[d];
    if(gamma===1) assert(Math.abs(V[d]+J[d]-d)<1e-8);
  }
  const mean=dot(start,J);
  return {gamma, J:mean, J_over_n:mean/n, V:dot(start,V), hit_one:dot(start,hit),
          J_at_one:J[1], minBellmanGap, policy_d_1_to_n:policy};
}

function experiment(n) {
  assert(Number.isInteger(n)&&n>=3&&n<=300 && (n&(n-1))!==0,
    'Use n in [3,300], excluding powers of two, to match the studied action set.');
  const choose=binomial(n,0.5);
  const start=choose[n].slice();
  for(let i=0;i<=n;++i)
    for(let j=0;j<=i;++j) choose[i][j]*=2**i;
  const actions=[];
  for(let m=1; m<n; m*=2) actions.push(kernel(n,m,choose));
  const all = [0.99,0.995,0.9998,1].map(gamma=>solve(n,actions,start,gamma));
  const [base,changed,,opt]=all;
  const differences=[];
  for(let d=1;d<=n;++d)
    if(base.policy_d_1_to_n[d-1]!==changed.policy_d_1_to_n[d-1]) differences.push(d);
  const savings=base.J-changed.J;
  const decomp=base.hit_one*(base.J_at_one-changed.J_at_one);
  if(differences.length===1&&differences[0]===1) assert(Math.abs(savings-decomp)<1e-8);
  const lastState=actions.map(a=>{
    const p=a.improve[1],c=a.cost,p1=actions[0].improve[1];
    const A=c-1-(p-p1),D=p-c*p1;
    return {m:a.m,p,c,costToGo:c/p, V_099:(p-c)/(0.01+0.99*p),
            gamma_tie_with_one: A>0&&D>0 ? A/(A+D) : null};
  });
  return {n, maxMassError:Math.max(...actions.map(a=>a.maxMassError)), all, lastState,
          changed_states_099_to_0995:differences, saved_evaluations:savings,
          saved_fraction:savings/(base.J-opt.J), savings_from_last_state:decomp};
}
const sizes=process.argv.length>2 ? process.argv.slice(2).map(Number) : [50,100,200,300];
console.log(JSON.stringify(sizes.map(experiment),null,2));
