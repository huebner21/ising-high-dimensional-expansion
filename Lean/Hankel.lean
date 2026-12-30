import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.Linarith

/-! Transfer from the local moment model to a physical contiguous determinant. -/
namespace HighD.Hankel
open Matrix
variable {n : Type} [Fintype n]

def normOne (v : n → ℝ) : ℝ := ∑ i, |v i|

theorem normOne_pos (v : n → ℝ) (hv : v ≠ 0) : 0 < normOne v := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv
  exact Finset.sum_pos' (fun j _ => abs_nonneg (v j))
    ⟨i, Finset.mem_univ _, abs_pos.mpr hi⟩

theorem error_form (E : Matrix n n ℝ) {ε : ℝ} (h : ∀ i j, |E i j| ≤ ε) (v : n → ℝ) :
    |star v ⬝ᵥ (E *ᵥ v)| ≤ ε * (normOne v)^2 := by
  simp only [star_trivial, dotProduct, mulVec, Finset.mul_sum]
  calc
    _ ≤ ∑ i, ∑ j, |v i * (E i j * v j)| := by
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ i, ∑ j, |v i| * (ε * |v j|) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      rw [abs_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h i j) (abs_nonneg _))
        (abs_nonneg _)
    _ = _ := by
      simp only [← Finset.mul_sum, ← Finset.sum_mul, normOne]
      ring

/-- The moment lower bound already includes the interval polynomial norm estimate.
The entrywise error can be taken to be M λ^d (1+λ)^ℓ. -/
theorem determinant [DecidableEq n] (A E : Matrix n n ℝ) (hs : (A+E).IsHermitian)
    {ε B : ℝ} (h : ∀ i j, |E i j| ≤ ε) (hg : ε < B)
    (low : ∀ v, B * (normOne v)^2 ≤ star v ⬝ᵥ (A *ᵥ v)) :
    0 < (A+E).det := by
  apply Matrix.PosDef.det_pos
  apply Matrix.PosDef.of_dotProduct_mulVec_pos hs
  intro v hv
  rw [Matrix.add_mulVec, dotProduct_add]
  have h1 := mul_lt_mul_of_pos_right hg (pow_pos (normOne_pos v hv) 2)
  have h2 := (abs_le.mp (error_form E h v)).1
  linarith only [h1,h2,low v]

end HighD.Hankel
