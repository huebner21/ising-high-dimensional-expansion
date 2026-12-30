import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum

/-! Exact table arithmetic. The bounds for walks and the integrated
moment inequality are supplied by the paper. All comparisons below
use integers and positive denominators. -/
namespace HighD.Dimension
set_option maxRecDepth 15000
set_option maxHeartbeats 9000000

def binom (n k : Nat) := n.factorial / (k.factorial * (n-k).factorial)

def nextRow (a : List Nat) : List Nat :=
  (List.range 16).map fun n =>
    ((List.range (n+1)).map fun k => (binom n k)^2 * a[k]?.getD 0).sum

def rows : Nat → List Nat
  | 0 => 1 :: List.replicate 15 0
  | d+1 => nextRow (rows d)

def lo : List Nat :=
  [0,0,440000,212348,147452,113244,91628,77380,66975,59042,52791]

def hi : List Nat := [0,0,0,253378,155015,115646,93084,78137,67416,59320]
def err : List Nat := [0,0,0,1900,635,287,157,97,66,47]
def cap : List Nat := [0,0,0,47780,68303,88679]

/-- Upper expression H with denominator (d-2) * q^31 and m = 16. -/
def upperNum (d : Nat) : Nat :=
  ((List.range 16).map fun j =>
    binom (2*j) j * (rows d)[j]?.getD 0 * (2*d)^(30-2*j)
     * (d-2 + if j == 15 then 31 else 0)).sum

def upperOK (d : Nat) : Bool :=
  1000000 * upperNum d ≤ hi[d]?.getD 0 * (d-2) * (2*d)^31

/-- For d = 3,4,5 use t + t³/3, t=10000/cap. Else use the three terms. -/
def lowerOK (d : Nat) : Bool :=
  let q := 2*d
  let c := cap[d]?.getD 0
  let l := lo[d]?.getD 0
  if d ≤ 5 then decide (l * 3*c^3 ≤ 1000000*(30000*c^2+10000^3))
  else decide (l * 3*q^3 ≤ 1000000*(3*q^2+3*q+7))

def comparisons (d : Nat) : Bool :=
  let h := hi[d]?.getD 0
  let q := 2*d
  let b := lo[d-1]?.getD 0
  decide (d*h < (d-1)*b ∧ h*h < b*lo[d+1]?.getD 0 ∧
    (10000-err[d]?.getD 0)*h*(3*q^3) ≤ 10000*1000000*(3*q^2+3*q+7))

theorem lower_data : (List.range 8).all (fun n => lowerOK (n+3)) = true := by decide +kernel
theorem finite_comparison : (List.range 7).all (fun n => comparisons (n+3)) = true := by
  decide +kernel
theorem upper_data : (List.range 7).all (fun n => upperOK (n+3)) = true := by decide +kernel

theorem upper_tail_const :
    (105:ℚ)/18 + 945/18^2 + 11*945/(7*18^2) < 14 := by norm_num

end HighD.Dimension
