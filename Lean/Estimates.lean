import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-! Bounds used after the history reduction. All model inputs are explicit. -/
namespace HighD.Estimates
open Finset Filter
open scoped Topology

/-- Each paired distance pays one inverse power of p beyond its exponential cost. -/
theorem one_pair {p l : ℕ} (h : 1 ≤ l) (hl : l ≤ p) {C q : ℝ} (hc : 0 ≤ C)
    (hq : 0 < q) :
    (p : ℝ) * (C * l / q)^l ≤ (2*C*p/q)^l := by
  have hn : (l : ℝ) ≤ 2^l := by exact_mod_cast (Nat.lt_two_pow_self (n:=l)).le
  have hlp : (l : ℝ) ≤ p := by exact_mod_cast hl
  have a : (p : ℝ) * (l : ℝ)^l ≤ 2^l * (p : ℝ)^l := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [add_comm 1 k] at *
    calc
      _ = ((k+1 : ℕ) : ℝ) * ((k+1 : ℕ) : ℝ)^k * (p : ℝ) := by rw [pow_succ]; ring
      _ ≤ 2^(k+1) * (p : ℝ)^k * p := by gcongr
      _ = _ := by rw [pow_succ (p : ℝ)]; ring
  calc
    _ = (C/q)^l * (p * (l : ℝ)^l) := by ring
    _ ≤ (C/q)^l * (2^l * (p : ℝ)^l) :=
      mul_le_mul_of_nonneg_left a (by positivity)
    _ = _ := by ring

/-- Capped distances and repeated labels together pay at least p small factors. -/
theorem matching {ι : Type} (s : Finset ι) (l : ι → ℕ) (g : ι → ℝ)
    {p r : ℕ} {C q : ℝ} (hc : 0 ≤ C) (hq : 0 < q)
    (hpq : 2*C*p/q ≤ 1) (hl : ∀ i ∈ s, 1 ≤ l i ∧ l i ≤ p)
    (hg : ∀ i ∈ s, 0 ≤ g i ∧ g i ≤ (C*l i/q)^(l i))
    (cost : p ≤ r + ∑ i ∈ s, l i) :
    (2*C*p/q)^r * ((p:ℝ)^s.card * ∏ i ∈ s, g i) ≤ (2*C*p/q)^p := by
  have b : (p:ℝ)^s.card * (∏ i ∈ s, g i) ≤ (2*C*p/q)^(∑ i ∈ s, l i) := by
    rw [← Finset.prod_const, ← prod_mul_distrib, ← prod_pow_eq_pow_sum]
    refine prod_le_prod (fun i hi => mul_nonneg (by positivity) (hg i hi).1) ?_
    intro i hi
    exact (mul_le_mul_of_nonneg_left (hg i hi).2 (by positivity)).trans
      (one_pair (hl i hi).1 (hl i hi).2 hc hq)
  exact (mul_le_mul_of_nonneg_left b (by positivity : 0 ≤ (2*C*p/q)^r)).trans
    (by rw [← pow_add]; exact pow_le_pow_of_le_one (by positivity) hpq cost)

/-- Transfer the error of the finite relation to the analytic quotient. -/
theorem divide {A B f E : ℝ} (b : 1/2 ≤ B) (h : |1-A-B*f| ≤ E) :
    |(1-A)/B - f| ≤ 2*E := by
  have bp : 0 < B := by linarith
  have ep := (abs_nonneg _).trans h
  rw [div_sub' bp.ne', abs_div, abs_of_pos bp, div_le_iff₀ bp]
  nlinarith

/-- Continuity of the polynomial and vanishing inverse susceptibility suffice. -/
theorem pass_to_endpoint {f g : ℕ → ℝ} {a E : ℝ}
    (hf : Tendsto f atTop (𝓝 0)) (hg : Tendsto g atTop (𝓝 a))
    (h : ∀ n, |f n - g n| ≤ E) : |a| ≤ E := by
  have w := le_of_tendsto (hf.sub hg).abs (Eventually.of_forall h)
  simpa using w

theorem root_error {F : ℝ → ℝ} {x y b e a : ℝ}
    (slope : |x - y| ≤ 2 * |F x - F y|) (h : |1 - F x| ≤ e)
    (root : F y = 1) (tail : |y - b| ≤ a) : |x - b| ≤ 2*e + a := by
  rw [root, abs_sub_comm (F x) 1] at slope
  exact (abs_sub_le x y b).trans (add_le_add (slope.trans (by linarith)) tail)

/-- Upgrade (C p/q)^p to a factorial remainder. -/
theorem factorial_bound (p : ℕ) {C q : ℝ} (hc : 0 ≤ C) (hq : 0 < q) :
    (C*p/q)^p ≤ (C*Real.exp 1)^p * p.factorial / q^p := by
  have h := (div_le_iff₀ (by positivity : (0:ℝ) < p.factorial)).mp
    (Real.pow_div_factorial_le_exp (p : ℝ) (by positivity) p)
  rw [show Real.exp (p:ℝ) = Real.exp 1 ^ p by
    simpa using Real.exp_nat_mul 1 p] at h
  rw [div_pow, mul_pow, mul_pow, mul_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h (by positivity)) (by positivity)

theorem exponential_accuracy {p : ℕ} {C q e : ℝ} (hc : 0 ≤ C) (hq : 0 < q)
    (hp : C*p ≤ q/2) (h : |e| ≤ C^p * p.factorial / q^p) :
    |e| ≤ (1/2:ℝ)^p := by
  have a : (p.factorial:ℝ) ≤ (p:ℝ)^p := by exact_mod_cast Nat.factorial_le_pow p
  calc
    _ ≤ _ := h
    _ ≤ C^p * (p:ℝ)^p / q^p := by gcongr
    _ = (C*p/q)^p := by rw [div_pow, mul_pow]
    _ ≤ _ := by apply pow_le_pow_left₀ (by positivity); rw [div_le_iff₀ hq]; linarith



/-- Local absolute Borel convergence on the real axis. -/
theorem borel_series {a : ℕ → ℝ} {C A s : ℝ} (hc : 0 ≤ C) 
    (bound : ∀ j, |a j| ≤ A * C^j * j.factorial) (hs : C*|s| < 1) :
    Summable (fun j => |a j * s^j / (j.factorial:ℝ)|) := by
  refine Summable.of_nonneg_of_le (fun j => abs_nonneg _) ?_
    ((summable_geometric_of_lt_one (by positivity : 0 ≤ C*|s|) hs).mul_left A)
  intro j
  rw [abs_div, abs_mul, abs_pow, abs_of_nonneg (by positivity : (0:ℝ) ≤ j.factorial)]
  rw [div_le_iff₀ (by positivity : (0:ℝ) < j.factorial), mul_pow]
  calc
    _ ≤ A*C^j*j.factorial * |s|^j := by gcongr; exact bound j
    _ = _ := by ring

/-- An exponentially small change can be hidden within every factorial truncation. -/
theorem flat_error {q : ℝ} (hq : 0 < q) (p : ℕ) :
    Real.exp (-q) ≤ (p.factorial:ℝ) / q^p := by
  have b := (div_le_iff₀ (by positivity : (0:ℝ) < p.factorial)).mp
    (Real.pow_div_factorial_le_exp q hq.le p)
  rw [Real.exp_neg, div_eq_mul_inv, ← one_div, div_le_iff₀ (Real.exp_pos q)]
  rw [mul_right_comm, ← div_eq_mul_inv, one_le_div (by positivity : 0 < q^p)]
  exact b.trans_eq (mul_comm _ _)

end HighD.Estimates
