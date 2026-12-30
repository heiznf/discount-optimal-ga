/-!
OneMax, distance one. Exact rational arithmetic on the closed formulas
(1), (5) and (8), independent of all external numerical files.
A row stores a common denominator for success probability and cost.
-/
namespace OneMax.ExactLast
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

def fact : Nat → Nat
  | 0 => 1
  | k + 1 => (k+1) * fact k

def choose (n k : Nat) : Nat := fact n / (fact k * fact (n-k))

def positiveSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | k+1 => positiveSum f k + f (k+1)

structure Row where
  den : Nat
  success : Nat
  cost : Nat

/-- Integer numerator of b_m(k) with common denominator m^(n*m).
    At k=1 the selected mutant itself is optimal. -/
def keep (n m k : Nat) : Nat :=
  if k = 1 then m^(n*m) else
  m^(n*m) - (m^k - (m-1)^(k-1))^m * m^((n-k)*m)

/-- Exact binomial mixing over k=1,...,n. The hit probability is
    (n^m-(n-k)^m)/n^m. All m mutants share the same length. -/
def row (n m : Nat) : Row :=
  let raw := n^n - (n-m)^n
  if m = 1 then ⟨raw, (n-1)^(n-1), raw⟩
  else
    let common := n^m * m^(n*m)
    let num := positiveSum (fun k =>
      choose n k * m^k * (n-m)^(n-k) *
        (n^m - (n-k)^m) * keep n m k) n
    ⟨raw * common, num,
      m * (2*n^n - (n-1)^n - (n-(m-1))^n) * common⟩

def valid (a : Row) : Bool :=
  (0 < a.success) && (a.success ≤ a.den) && (a.den ≤ a.cost)

/-- Strict comparison after clearing the positive denominators in (5).
    With γ=g/d, maximizing the return minimizes
    (cost-success)/((d-g)*den+g*success). -/
def better (a b : Row) (g d : Nat) : Bool :=
  valid a && valid b && (g ≤ d) && (0 < d) &&
  ((a.cost-a.success) * ((d-g)*b.den+g*b.success) <
    (b.cost-b.success) * ((d-g)*a.den+g*a.success))

def wins (n a : Nat) (grid : List Nat) (g d : Nat) : Bool :=
  grid.contains a && grid.all fun b => (b == a) || better (row n a) (row n b) g d

/-- Figure 2. The values cross within the stated interval and action 8
    has strictly smaller expected undiscounted cost at distance one. -/
theorem figureTwo :
    better (row 100 1) (row 100 8) 9937845 10000000 = true ∧
    better (row 100 8) (row 100 1) 9937855 10000000 = true ∧
    better (row 100 8) (row 100 1) 1 1 = true := by decide +kernel

/-- At distance one, the exact winning action on the full dyadic grid
    is verified at both discounts and on the two sides of the reported
    six-decimal-place threshold. The latter two comparisons certify the
    rounding once the one-crossing theorem is applied. -/
def endpoints (n a : Nat) (grid : List Nat) (g : Nat) : Bool :=
  wins n 1 grid 99 100 && wins n a grid 199 200 &&
  wins n 1 grid (10*g-5) 10000000 && wins n a grid (10*g+5) 10000000

theorem last50 : endpoints 50 8 [1,2,4,8,16,32] 993049 = true := by decide +kernel
theorem last100 : endpoints 100 8 [1,2,4,8,16,32,64] 993785 = true := by decide +kernel
theorem last200 : endpoints 200 16 [1,2,4,8,16,32,64,128] 993918 = true := by decide +kernel
theorem last300 : endpoints 300 16 [1,2,4,8,16,32,64,128,256] 994831 = true := by decide +kernel

end OneMax.ExactLast
