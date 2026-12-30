from pathlib import Path
from decimal import Decimal
import json,shutil
root=Path(__file__).resolve().parent.parent
out=root/'OneMax/FiniteData.lean'
cert=root/'replication/certificates.json'
data=json.loads(cert.read_text(encoding='utf-8-sig'))
text="""/-!
Appendix B. An exact *post-check* of the archived integer summaries.
This is independent of the floating point recursion. The input residuals
and transition enclosures are supplied data, not derived in this file.
The scaling factor for the integer residuals is D * 10^44, and for J
and the printed lower gap it is 10^9.
-/
namespace OneMax.FiniteData
set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

structure Summary where
  n : Nat
  g : Nat
  d : Nat
  policy : List Nat
  missing : Nat
  time : Nat
  horizon : Nat
  residual : Nat
  negUpper : Nat
  gap : Nat
  lo : Nat
  hi : Nat
  rounded : Nat

def sizeOK (x : Summary) : Bool :=
  (x.policy.length == x.n) && (x.missing ≤ 13529) &&
  match x.n with
  | 50 | 100 | 200 | 300 => true
  | _ => false

def discountOK (x : Summary) : Bool :=
  (x.horizon == (if x.g == x.d then x.time else
    min x.time ((x.d + (x.d - x.g) - 1) / (x.d - x.g)))) &&
  [(99,100),(199,200),(4999,5000),(1,1)].contains (x.g,x.d)

/-- Positive certified gap after the two continuation-value errors,
    checking the printed floor as an integer inequality. -/
def gapOK (x : Summary) : Bool :=
  let unit := x.d * 10^44
  let correction := 2 * x.horizon * x.residual
  let numerator := (x.negUpper - correction) * 10^9
  (correction < x.negUpper) && (1417151 ≤ x.gap) &&
  (x.gap * unit ≤ numerator) && (numerator < (x.gap+1)*unit)

/-- Both ends of the cost enclosure round to the same Table 2 entry. -/
def tableOK (x : Summary) : Bool :=
  (x.hi == x.lo+1) &&
  ((2*x.rounded-1) * x.n * 10^6 < 2*x.lo) &&
  (2*x.hi < (2*x.rounded+1) * x.n * 10^6)

/-- Proposition 1, as a statement about the supplied policy vectors. -/
def switchOK (x : Summary) : Bool :=
  if x.g == 99 then x.policy == List.replicate x.n 1
  else if x.g == 199 then
    x.policy == (if x.n ≤ 100 then 8 else 16) :: List.replicate (x.n-1) 1
  else true

def check (x : Summary) : Bool :=
  sizeOK x && discountOK x && gapOK x && tableOK x && switchOK x

"""
table=[[5636,5040,4936,4935],[6781,5937,5399,5397],[7944,6802,5673,5655],[8630,7398,5847,5801]]
keys=[]
for i,z in enumerate(data):
    assert int(z['S'])==10**22
    for j,x in enumerate(z['certs']):
        n=z['n']
        g,d=map(int,x['gamma'].split('/'))
        r=x['residual_units_D_times_S_squared']
        ext=-int(x['max_deviation_upper_units_D_times_S_squared'])
        assert ext>0
        lb,ub,gap=[int(Decimal(x[f])*10**9) for f in ('J_lower','J_upper','minBellmanGap_lower')]
        pol=','.join(map(str,x['policy_d_1_to_n']))
        name=f'row_{n}_{g}'
        keys.append(name)
        text+=f"""def {name} : Summary :=
  ⟨{n}, {g}, {d}, [{pol}],
    {z['maxMissing_units_S']}, {x['uniform_time_bound']}, {x['discounted_time_bound']},
    {r}, {ext}, {gap}, {lb}, {ub}, {table[i][j]}⟩
"""
text+="""
def rows : List Summary := ["""+", ".join(keys)+"""]

theorem archivedChecks : rows.all check = true := by decide +kernel

theorem count : (rows.map (fun x => x.policy.length)).sum = 2600 := by decide +kernel

theorem completeGrid : rows.map (fun x => (x.n,x.g,x.d)) =
    [50,100,200,300].flatMap (fun n =>
      [(n,99,100),(n,199,200),(n,4999,5000),(n,1,1)]) := by decide +kernel

theorem smallestGap : (rows.map Summary.gap).min? = some 1417151 := by decide +kernel

end OneMax.FiniteData
"""
if out.read_text(encoding='utf-8-sig') != text:
    raise SystemExit('Mismatch between the archive and the Lean data module')
print('OK. All integer fields used by the Lean summaries match the JSON export.')
