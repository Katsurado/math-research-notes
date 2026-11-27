import Std

/-!
The event inequality and exact arithmetic for the two-test example at level 0.05.
This file checks the event inequality on finite spaces with rational masses.
The statistical conditioning and order-statistic arguments are in the note.

Every calculation is rational. The comparison of a real standard deviation
with a rational upper bound is certified by comparing their squares.
-/

namespace MultipleTestingPower

abbrev Rational := Std.Internal.Rat

def n : Nat := 99999
def grid : Rational := 1 / 100000
def a : Rational := 2532 * grid
def b : Rational := 1 / 20
def d : Rational := b - a

/-- Variance of the relevant uniform order statistic at its grid mean p. -/
def variance (p : Rational) : Rational := p * (1 - p) / 100001

def sdUpperA : Rational := 496776115 / 1000000000000
def sdUpperB : Rational := 689198992 / 1000000000000

/-- The Sidak bound selects grid index 2532. Increasing it by one fails. -/
theorem sidak_grid_cutoff :
    n + 1 = 100000 ∧ n + 2 = 100001 ∧
    (1 - a) * (1 - a) ≥ 1 - b ∧
    (1 - (a + grid)) * (1 - (a + grid)) < 1 - b := by decide

/-- The two positive rational bounds strictly exceed the square roots. -/
theorem sd_square_certificates :
    0 < sdUpperA ∧ 0 < sdUpperB ∧
    0 < variance a ∧ variance a < sdUpperA * sdUpperA ∧
    0 < variance b ∧ variance b < sdUpperB * sdUpperB := by decide

def conservativeLowerBound : Rational :=
  1 - (1 - a) * (1 - a) + d * d - sdUpperA - b * sdUpperB

/-- Exact strict gap with both standard deviations rounded upward. -/
theorem finite_arithmetic_gap :
    0 < d ∧
    conservativeLowerBound = 250383819677 / 5000000000000 ∧
    conservativeLowerBound - b = 383819677 / 5000000000000 ∧
    50076763 / 1000000000 < conservativeLowerBound ∧
    b < conservativeLowerBound := by decide

/-- Encode all finite rational masses by numerators over a common positive
denominator. Dividing both sides of the resulting inequality by that
denominator gives the inequality for the original masses. -/
structure Outcome where
  weight : Nat
  low1 : Bool
  low2 : Bool
  middle : Bool
  reject1 : Bool
  reject2 : Bool

def eventMass (rows : List Outcome) (event : Outcome → Bool) : Nat :=
  (rows.map fun r => if event r then r.weight else 0).sum

def anyLow (r : Outcome) : Bool := r.low1 || r.low2
def anyReject (r : Outcome) : Bool := r.reject1 || r.reject2
def missedLow1 (r : Outcome) : Bool := r.low1 && !r.reject1
def missedLow2 (r : Outcome) : Bool := r.low2 && !r.reject2
def missedMiddle (r : Outcome) : Bool := r.middle && !anyReject r

private theorem one_outcome (r : Outcome) (disjoint : ¬ (r.middle && anyLow r)) :
    (if anyLow r then r.weight else 0) + (if r.middle then r.weight else 0) ≤
      (if anyReject r then r.weight else 0) +
      (if missedLow1 r then r.weight else 0) + (if missedLow2 r then r.weight else 0) +
      (if missedMiddle r then r.weight else 0) := by
  rcases r with ⟨w, l₁, l₂, b, r₁, r₂⟩
  cases l₁ <;> cases l₂ <;> cases b <;> cases r₁ <;> cases r₂ <;>
    simp_all [anyLow, anyReject, missedLow1, missedLow2, missedMiddle] <;> omega

/-- On any finite weighted space, sum the decision inequality over outcomes.
No independence or restriction on the rule's joint decisions is needed. -/
theorem finite_decision_inequality (rows : List Outcome)
    (disjoint : ∀ r ∈ rows, ¬ (r.middle && anyLow r)) :
    eventMass rows anyLow + eventMass rows Outcome.middle ≤
      eventMass rows anyReject + eventMass rows missedLow1 +
      eventMass rows missedLow2 + eventMass rows missedMiddle := by
  induction rows with
  | nil => simp [eventMass]
  | cons r rows ih =>
    have headBound := one_outcome r (disjoint r (by simp))
    have tailBound := ih (fun a ha => disjoint a (by simp [ha]))
    simp only [eventMass, List.map_cons, List.sum_cons] at tailBound ⊢
    omega

#print axioms finite_decision_inequality
#print axioms sidak_grid_cutoff
#print axioms sd_square_certificates
#print axioms finite_arithmetic_gap

end MultipleTestingPower
