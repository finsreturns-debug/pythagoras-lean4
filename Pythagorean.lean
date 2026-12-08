/-
  A proof of the Pythagorean theorem for right triangles in the real
  plane, plus the vector form.

  Lean 4.36.0, Mathlib v4.36.0.
-/

import Mathlib

namespace Pythagoras

/-- Squared Euclidean distance between the points `(x₁, y₁)` and
`(x₂, y₂)`. -/
def sqdist (x₁ y₁ x₂ y₂ : ℝ) : ℝ := (x₂ - x₁) ^ 2 + (y₂ - y₁) ^ 2

/-- The triangle `A B C` has a right angle at `B` when the two sides
meeting at `B` are perpendicular, i.e. the dot product of the vectors
`B → A` and `B → C` vanishes. -/
def RightAngleAt (a₁ a₂ b₁ b₂ c₁ c₂ : ℝ) : Prop :=
  (a₁ - b₁) * (c₁ - b₁) + (a₂ - b₂) * (c₂ - b₂) = 0

/-- Key algebraic identity: expanding the two squares produces a cross
term twice the dot product. This is where the geometry enters, since
the cross term is exactly what vanishes for a right angle. -/
theorem sq_add_sq_expansion (x y u v : ℝ) :
    (x + u) ^ 2 + (y + v) ^ 2
      = (x ^ 2 + y ^ 2) + (u ^ 2 + v ^ 2) + 2 * (x * u + y * v) := by
  ring

/-- Vector form of the Pythagorean theorem in the plane: if `(x, y)` and
`(u, v)` are perpendicular, the squared length of their sum is the sum
of the squared lengths. -/
theorem pythagoras_vectors (x y u v : ℝ) (h : x * u + y * v = 0) :
    (x + u) ^ 2 + (y + v) ^ 2 = (x ^ 2 + y ^ 2) + (u ^ 2 + v ^ 2) := by
  rw [sq_add_sq_expansion, h]
  ring

/-- Pythagorean theorem in the school form: for a right triangle `A B C`
with the right angle at `B`, the square of the hypotenuse `AC` equals
the sum of the squares of the legs `AB` and `BC`. -/
theorem pythagoras_triangle (a₁ a₂ b₁ b₂ c₁ c₂ : ℝ)
    (h : RightAngleAt a₁ a₂ b₁ b₂ c₁ c₂) :
    sqdist a₁ a₂ c₁ c₂ = sqdist a₁ a₂ b₁ b₂ + sqdist b₁ b₂ c₁ c₂ := by
  -- Translate the triangle so that `B` sits at the origin. Distances are
  -- invariant under translation, so proving the shifted statement is
  -- enough.
  set x : ℝ := a₁ - b₁ with hx
  set y : ℝ := a₂ - b₂ with hy
  set u : ℝ := c₁ - b₁ with hu
  set v : ℝ := c₂ - b₂ with hv
  have hdot : x * u + y * v = 0 := by
    simpa [RightAngleAt, hx, hy, hu, hv] using h
  -- The three squared side lengths, written in the shifted coordinates.
  have hAB : sqdist a₁ a₂ b₁ b₂ = x ^ 2 + y ^ 2 := by
    unfold sqdist
    rw [hx, hy]
    ring
  have hBC : sqdist b₁ b₂ c₁ c₂ = u ^ 2 + v ^ 2 := by
    unfold sqdist
    rw [hu, hv]
  have hAC : sqdist a₁ a₂ c₁ c₂ = (x - u) ^ 2 + (y - v) ^ 2 := by
    unfold sqdist
    rw [hx, hy, hu, hv]
    ring
  rw [hAC, hAB, hBC]
  -- The hypotenuse vector is `(x, y) + (-u, -v)`, and `(-u, -v)` is still
  -- perpendicular to `(x, y)`, so the vector form applies.
  have hperp : x * (-u) + y * (-v) = 0 := by
    linear_combination -hdot
  have hvec : (x - u) ^ 2 + (y - v) ^ 2
      = (x ^ 2 + y ^ 2) + (u ^ 2 + v ^ 2) := by
    have := pythagoras_vectors x y (-u) (-v) hperp
    simpa [sub_eq_add_neg] using this
  exact hvec

end Pythagoras
