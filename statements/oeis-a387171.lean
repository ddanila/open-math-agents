import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.RingTheory.PowerSeries.Basic

/-!
# OEIS A387171: Four distinct rectangles tiling a square

Source: https://oeis.org/A387171

The count identifies a rectangle with its rotation and counts sets of shapes.
Placements occupy cells of the square grid. The generating function has
constant coefficient zero, and the two recurrences start at n = 14 and
n = 1 respectively so that every sequence index is positive.
-/

namespace OMA.S_oeis_a387171

/-- A rectangle has a bottom-left cell and positive side lengths, each at most n. -/
abbrev Placement (n : ℕ) := (Fin n × Fin n) × (Fin n × Fin n)

def shape {n : ℕ} (p : Placement n) : ℕ × ℕ :=
  let w := p.2.1.val+1
  let h := p.2.2.val+1
  (min w h, max w h)

def fits {n : ℕ} (p : Placement n) : Prop :=
  p.1.1.val + (p.2.1.val+1) ≤ n ∧ p.1.2.val + (p.2.2.val+1) ≤ n

def covers {n : ℕ} (p : Placement n) (c : Fin n × Fin n) : Prop :=
  p.1.1 ≤ c.1 ∧ c.1.val < p.1.1.val + (p.2.1.val+1) ∧
  p.1.2 ≤ c.2 ∧ c.2.val < p.1.2.val + (p.2.2.val+1)

def shapeSet {n : ℕ} (p : Fin 4 → Placement n) : Finset (ℕ × ℕ) :=
  Finset.univ.image fun i => shape (p i)

noncomputable def a (n : ℕ) : ℕ := by
  classical
  exact ((Finset.univ.filter fun p : Fin 4 → Placement n =>
    (∀ i, fits (p i)) ∧ (shapeSet p).card = 4 ∧
      ∀ c : Fin n × Fin n, (Finset.univ.filter fun i => covers (p i) c).card = 1
  ).image shapeSet).card

abbrev Series := PowerSeries ℚ

noncomputable def generatingFunction : Series := PowerSeries.mk fun n => (a n : ℚ)

noncomputable def numerator : Series :=
  let x : Series := PowerSeries.X
  x^4 * (3 + 18*x + 47*x^2 + 86*x^3 + 105*x^4 + 107*x^5 +
    77*x^6 + 45*x^7 + 17*x^8 + 5*x^9)

noncomputable def denominator : Series :=
  let x : Series := PowerSeries.X
  (1-x)^4 * (1+x)^3 * (1+x^2) * (1+x+x^2)^2

def closedForm (n : ℕ) : ℚ :=
  let z : ℚ := n
  (-5 : ℚ) + 1421*z/144 - 35*z^2/6 + 139*z^3/144 - ((n/4 : ℕ) : ℚ)/4
    + (-1 + 2*z/3)*((n/3 : ℕ) : ℚ)
    + (-27/8 + 29*z/8 - 3*z^2/4)*((n/2 : ℕ) : ℚ)
    - (((n+1)/4 : ℕ) : ℚ)/4 + (-2/3 + z/3)*(((n+1)/3 : ℕ) : ℚ)

theorem main :
    denominator * generatingFunction = numerator ∧
    (∀ n ≥ 14, (a n : ℤ) =
      -(a (n-1) : ℤ) + a (n-2) + 3*(a (n-3) : ℤ) + 3*(a (n-4) : ℤ) -
      a (n-5) - 4*(a (n-6) : ℤ) - 4*(a (n-7) : ℤ) - a (n-8) +
      3*(a (n-9) : ℤ) + 3*(a (n-10) : ℤ) + a (n-11) - a (n-12) - a (n-13)) ∧
    (∀ n ≥ 1, (a (6*n+3) : ℤ) =
      (a (6*n-3) : ℤ) - 3*(a (6*n-1) : ℤ) + 3*(a (6*n+1) : ℤ) + 30) ∧
    (∀ n ≥ 1, (a n : ℚ) = closedForm n) ∧
    Asymptotics.IsEquivalent Filter.atTop (fun n : ℕ => (a n : ℝ))
      (fun n => (85/144 : ℝ) * (n : ℝ)^3) := by
  sorry

end OMA.S_oeis_a387171
