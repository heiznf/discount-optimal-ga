'use strict';
const fs=require('node:fs'), path=require('node:path'), cp=require('node:child_process');
const assert=require('node:assert/strict');
const read=name=>JSON.parse(fs.readFileSync(path.join(__dirname,name+'.json'),'utf8').replace(/^\uFEFF/,''));
const run=name=>JSON.parse(cp.execFileSync(process.execPath,[path.join(__dirname,name+'.cjs')],{encoding:'utf8'}));
const fresh=process.argv.includes('--recompute');
const results=fresh?run('onemax'):read('results');
const certificates=fresh?run('certify'):read('certificates');
const scale=fresh?run('last'):read('last');
if(fresh)assert.deepStrictEqual(certificates,read('certificates'));
let nCases=0,minGap=Infinity,maxMissing=0;
const fmt=(x,n=3)=>Number(x).toFixed(n);
console.log('Table 1     j=4     j=6     j=8    j=10    j=12    limit');
for(const i of [0,1]) console.log(i===0?'4^j       ':'2*4^j     ',scale.grid.map(g=>fmt(g[i].normalized)).join('   '),'  ',fmt(scale.constants[i?'dyadicB':'dyadicA']));
console.log('Table 2   n     0.99   0.995  0.9998   1');
for(const [i,x] of results.entries()){
 let y=certificates[i];assert.equal(x.n,y.n);
 maxMissing=Math.max(maxMissing,Number(y.maxMissing_units_S));
 for(const [k,z] of x.all.entries()){
  let b=y.certs[k];
  assert.deepStrictEqual(b.policy_d_1_to_n,z.policy_d_1_to_n);
  assert(Number(b.J_lower)<=z.J && z.J<=Number(b.J_upper));
  assert(Number(b.minBellmanGap_lower)>0 && Number(b.minBellmanGap_lower)<=z.minBellmanGap+1e-11);
  minGap=Math.min(minGap,Number(b.minBellmanGap_lower));
  nCases+=z.policy_d_1_to_n.length;
 }
 assert(x.all[0].policy_d_1_to_n.every(m=>m===1));
 assert(x.all[1].policy_d_1_to_n.slice(1).every(m=>m===1));
 assert.equal(x.all[1].policy_d_1_to_n[0],scale.small[i].first);
 assert(0.99<scale.small[i].gammaLast && scale.small[i].gammaLast<0.995);
 assert(Math.abs(x.saved_evaluations-x.savings_from_last_state)<1e-8);
 console.log('         ',x.n,x.all.map(z=>fmt(z.J_over_n)).join('   '));
}
console.log('Table 3   n, m+, p_hit, j1, j+, savings, percentage, gamma_last');
for(const [i,x] of results.entries()){
 let [a,b]=x.all;
 console.log(x.n,b.policy_d_1_to_n[0],fmt(a.hit_one,4),fmt(a.J_at_one,2),fmt(b.J_at_one,2),fmt(x.saved_evaluations,2),fmt(x.saved_fraction*100,1)+'%',fmt(scale.small[i].gammaLast,6));
}
assert.equal(nCases,2600);
console.log({nCases,minGap,maxMissing});
console.log('OK');
