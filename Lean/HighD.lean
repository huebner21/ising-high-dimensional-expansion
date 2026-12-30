import History
import Dimension
import Hankel
import Response
import Estimates
import Coefficient

/-! Composition of the geometric and numerical estimates.
Each g i is one correlation factor for the corresponding pair.
The distance estimate of the paper is an explicit hypothesis. -/
namespace HighD
open History

theorem discarded_matching {d p : ℕ} {w a : Word d} {u : Queue d}
    {c : Option (Word d)} {ps : Matching d}
    (hp : 0 < p) (run : Run w u c) (h : Pairs u c a ps)
    (stop : p ≤ repeats w ∨ 4*p ≤ w.length)
    {C q : ℝ} (hc : 0 ≤ C) (hq : 0 < q) (hpq : 2*C*p/q ≤ 1)
    (g : Fin ps.length → ℝ)
    (dist : ∀ i, 0 ≤ g i ∧ g i ≤ (C*ell p ps i/q)^(ell p ps i)) :
    (2*C*p/q)^(repeats w) * ((p:ℝ)^ps.length * ∏ i, g i) ≤ (2*C*p/q)^p := by
  obtain ⟨hl, cost⟩ := matching_inputs hp run h stop
  simpa using Estimates.matching Finset.univ (ell p ps) g hc hq hpq hl
    (fun i _ => dist i) cost

end HighD
