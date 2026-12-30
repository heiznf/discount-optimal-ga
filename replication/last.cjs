'use strict';
// Last-level switching horizon. Only the full dyadic grid m<n is used.
// Node.js standard library only. Computes the threshold independently and cross-checks against results.json.
const assert=require('node:assert/strict');
const fs=require('node:fs');
const read=f=>JSON.parse(fs.readFileSync(__dirname+'/'+f,'utf8').replace(/^\uFEFF/,''));
function oneAction(n,m) {
  const omega=j=>Math.exp(n*Math.log1p(-j/n));
  const c=m===1?1:m*(2-omega(1)-omega(m-1))/(1-omega(m));
  if(m===1)return {m,c,s:Math.exp((n-1)*Math.log1p(-1/n))/n/(1-omega(1))};
  // The binomial mode is m for m<n. Normalize relative masses on K>=1.
  let mass=0,numer=0;
  function add(k,w) {
    const hit=-Math.expm1(m*Math.log1p(-k/n));
    const keep=k===1?1:-Math.expm1(m*Math.log1p(-Math.exp((k-1)*Math.log1p(-1/m))/m));
    mass+=w; numer+=w*hit*keep;
  }
  add(m,1);
  let w=1;
  for(let k=m;k>1;--k) {
    w*=k/(n-k+1)*((n-m)/m);
    if(w===0)break;
    add(k-1,w);
  }
  w=1;
  for(let k=m;k<n;++k) {
    w*=(n-k)/(k+1)*(m/(n-m));
    if(w===0)break;
    add(k+1,w);
  }
  return {m,c,s:numer/mass};
}
function scan(n) {
 const actions=[];
 for(let m=1;m<n;m*=2)actions.push(oneAction(n,m));
 const s1=actions[0].s;
 let best=0,first=null;
 for(const {m,s,c} of actions.slice(1)){
   const eta=(s-c*s1)/((1-s1)*(c-1));
   if(eta>best){best=eta;first=m}
 }
 assert(best>0 && best<1);
 return {n,first,gammaLast:1-best,Hlast:1/best,normalized:1/(best*Math.sqrt(n)),actions};
}
const small=read('results.json').map(x=>{
 const z=scan(x.n);assert.equal(x.lastState.length,z.actions.length);
 for(let a of x.lastState) {
   let b=z.actions.find(y=>y.m===a.m);
   assert(Math.abs(b.s-a.p)<2e-11);
   assert(Math.abs(b.c-a.c)<2e-10);
 }
 return z;
});
const grid=[4,6,8,10,12].map(j=>[scan(4**j),scan(2*4**j)]);
const psi=x=>-Math.expm1(-x*x)/x;
const ratio=(2-Math.exp(-1))/-Math.expm1(-Math.exp(-1));
let l=1,r=2;
for(let k=0;k<60;k++){
 const x=(l+r)/2;
 if(Math.expm1(x*x)<2*x*x)l=x;else r=x;
}
const constants={x:l,allInteger:ratio/psi(l),dyadicA:ratio/psi(1),dyadicB:ratio/psi(Math.SQRT2)};
console.log(JSON.stringify({small,grid,constants},null,2));
