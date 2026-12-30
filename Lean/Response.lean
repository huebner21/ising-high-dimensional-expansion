import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr

/-! Finite algebra of the single-site and comparison arguments.
The probability inputs are conditional means and association, explicitly stated. -/
namespace HighD.Response
open Finset
variable {Ω ι : Type}

/-- Integrating out spin i. The assumptions are its square and the two uses of
conditional expectation, one for an off-site test and one at the contact. -/
theorem conditional_sum [DecidableEq ι] (s : Finset ι) (i : ι) (hi : i ∈ s)
    (E : (Ω → ℝ) →ₗ[ℝ] ℝ) (spin : ι → Ω → ℝ) (B u : Ω → ℝ)
    (hs : ∀ w, spin i w ^ 2 = 1)
    (off : ∀ j ∈ s, j ≠ i →
      E (fun w => B w * spin i w * spin j w) = E (fun w => B w * u w * spin j w))
    (contact : E (fun w => B w * u w * spin i w) = E (fun w => B w * u w ^ 2)) :
    ∑ j ∈ s, E (fun w => B w * spin i w * spin j w) =
    (∑ j ∈ s, E (fun w => B w * u w * spin j w)) + E (fun w => B w * (1-u w ^ 2)) := by
  let f (j : ι) := E (fun w => B w * spin i w * spin j w)
  let g (j : ι) := E (fun w => B w * u w * spin j w)
  change ∑ j ∈ s, f j = (∑ j ∈ s, g j) + _
  rw [← sum_erase_add _ _ hi, ← sum_erase_add _ g hi, add_assoc]
  congr 1
  · exact sum_congr rfl fun j hj => off j (mem_of_mem_erase hj) (ne_of_mem_erase hj)
  · unfold f g
    rw [contact, ← map_add]
    apply congrArg E
    funext w
    simp only [Pi.add_apply, mul_assoc, ← sq, hs]
    ring

/-- 'up' can be the relation of single upward flips. -/
def Increasing (up : Ω → Ω → Prop) (g : Ω → ℝ) :=
  ∀ x y, up x y → g x ≤ g y

/-- A signed local remainder compared against an increasing envelope.
L j is testing against the centered external spin at j. -/
theorem domination (s : Finset ι) (up : Ω → Ω → Prop) (L : ι → (Ω → ℝ) →ₗ[ℝ] ℝ)
    (f w : Ω → ℝ) (inc : ∀ x y, up x y → |f y - f x| ≤ w y - w x)
    (assoc : ∀ j ∈ s, ∀ g, Increasing up g → 0 ≤ L j g) :
    ∑ j ∈ s, |L j f| ≤ ∑ j ∈ s, L j w := by
  have h₁ : Increasing up (w + f) := by
    intro x y h
    simp only [Pi.add_apply]
    linarith [(abs_le.mp (inc x y h)).1]
  have h₂ : Increasing up (w - f) := by
    intro x y h
    simp only [Pi.sub_apply]
    linarith [(abs_le.mp (inc x y h)).2]
  apply sum_le_sum
  intro j hj
  have a := assoc j hj _ h₁
  have b := assoc j hj _ h₂
  rw [map_add] at a
  rw [map_sub] at b
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The factor 1/χ cancels the sum over the partner of the marked spin. -/
theorem mark_cancel (s : Finset ι) (g : ι → ℝ) (M A : ℝ)
    (h : ∑ i ∈ s, g i = M) (hM : 0 < M) :
    (∑ i ∈ s, g i * A) / M = A := by
  rw [← sum_mul, h, mul_comm, mul_div_cancel_right₀ _ hM.ne']

/-- Two-point bound by the sum over possible switched partners. -/
theorem partner_union {J : Type} (s : Finset ι) (t : Finset J)
    (A : ι → J → ℝ) (w : ι → ℝ) (G H : J → ℝ)
    (cover : ∀ i ∈ s, w i ≤ ∑ j ∈ t, A i j)
    (switched : ∀ j ∈ t, ∑ i ∈ s, A i j ≤ G j * H j) :
    ∑ i ∈ s, w i ≤ ∑ j ∈ t, G j * H j := by
  calc
    _ ≤ ∑ i ∈ s, ∑ j ∈ t, A i j := sum_le_sum cover
    _ = _ := sum_comm
    _ ≤ _ := sum_le_sum switched

end HighD.Response
