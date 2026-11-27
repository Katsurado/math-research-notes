import Std

/-!
# A finite counterexample for CP-MDA-Nested

All probabilities are counts on finite, equally weighted product spaces.
Feature ranks are 0 through 6. Labels and endpoints are scaled by 14.
The first feature is always observed. The second equals 6 minus the first,
and is imputed by copying the first when missing. The independent missingness
coin is fair. The independent label equals 14 with probability 1/8, else 0.
The test mask is conditioned to be fully observed.
-/
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

namespace NestedCounterexample

abbrev Rank := Fin 7

/-- Each calibration atom is an independent feature, mask and label-source triple. -/
abbrev Row := Rank × Bool × Fin 8

def atoms : List Row := (List.finRange 7).flatMap fun j =>
  [false, true].flatMap fun m => (List.finRange 8).map fun y => (j, m, y)

/-- Conditional on a complete test mask, the test atoms have only two coordinates. -/
def testAtoms : List (Rank × Fin 8) := (List.finRange 7).flatMap fun j =>
  (List.finRange 8).map fun y => (j, y)

def label (source : Fin 8) : Int := if source.val = 0 then 14 else 0

/-- The test's complete mask union the calibration mask equals the calibration mask. -/
def imputed (rank : Rank) (missing : Bool) : Int :=
  if missing then (rank.val : Int) else 6 - (rank.val : Int)

/-- The fitted lower and upper endpoints in scale 14 are zero and the imputed feature.
The response-dependent correction is the unmodified CQR score. -/
def score (a : Row) : Int :=
  max (-label a.2.2) (label a.2.2 - imputed a.1 a.2.1)

def upper (u : Rank) (a : Row) : Int := imputed u a.2.1 + score a
def lower (a : Row) : Int := -score a
def reaches (u : Rank) (a : Row) : Bool := decide (14 ≤ upper u a)

theorem endpoint_bounds : ∀ u : Rank, ∀ a ∈ atoms,
    lower a ≤ 0 ∧ 0 ≤ upper u a ∧ upper u a ≤ 20 := by decide

theorem vote_fibers : ∀ u : Rank, atoms.countP (reaches u) = 8 ∧
    atoms.countP (fun a => !(reaches u a)) = 104 := by decide

theorem model_sizes : atoms.length = 112 ∧ testAtoms.length = 56 := by decide

/-- Enumerate all ordered independent calibration draws. No list here is sampled. -/
def histories : Nat → List (List Row)
  | 0 => [[]]
  | n + 1 => atoms.flatMap fun a => (histories n).map (a :: ·)

private theorem sum_map_constant {α : Type} (xs : List α) (c : Nat) :
    (xs.map fun _ => c).sum = xs.length * c := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih, Nat.succ_mul, Nat.add_comm]

theorem history_space_size (n : Nat) : (histories n).length = 112 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    simp only [histories, List.length_flatMap, List.length_map, ih]
    rw [sum_map_constant, model_sizes.1, Nat.pow_succ, Nat.mul_comm]

private theorem count_flatMap {α β : Type} (p : β → Bool) (xs : List α)
    (f : α → List β) :
    (xs.flatMap f).countP p = (xs.map fun a => (f a).countP p).sum := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih, List.countP_append]

private theorem sum_two_values {α : Type} (xs : List α) (p : α → Bool) (a b : Nat) :
    (xs.map fun x => if p x then a else b).sum =
      xs.countP p * a + xs.countP (fun x => !(p x)) * b := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases h : p x <;> simp [h, ih, List.countP_cons, Nat.add_mul] <;> omega

def atMost (u : Rank) (k : Nat) (w : List Row) : Bool :=
  decide (w.countP (reaches u) ≤ k)

/-- Number of n-row product outcomes with at most k endpoints reaching a positive label. -/
def countAtMost (u : Rank) (n k : Nat) : Nat :=
  (histories n).countP (atMost u k)

private theorem afterOne (u : Rank) (a : Row) (n k : Nat) :
    ((histories n).map (a :: ·)).countP (atMost u k) =
      if reaches u a then (if k = 0 then 0 else countAtMost u n (k-1))
      else countAtMost u n k := by
  rw [List.countP_map]
  cases hv : reaches u a with
  | false =>
    simp only [Bool.false_eq_true, if_false, countAtMost]
    apply List.countP_congr
    intro w _; simp [Function.comp_def, atMost, List.countP_cons, hv]
  | true =>
    cases k with
    | zero =>
      simp only [if_true]
      apply List.countP_eq_zero.mpr
      intro w _; simp [Function.comp_def, atMost, List.countP_cons, hv]
    | succ k =>
      simp only [if_true, Nat.succ_ne_zero, if_false, Nat.succ_sub_one, countAtMost]
      apply List.countP_congr
      intro w _; simp [Function.comp_def, atMost, List.countP_cons, hv]

private theorem step_count (u : Rank) (n k : Nat) :
    countAtMost u (n+1) k =
      8 * (if k = 0 then 0 else countAtMost u n (k-1)) + 104 * countAtMost u n k := by
  unfold countAtMost
  rw [histories, count_flatMap]
  simp only [afterOne, sum_two_values, (vote_fibers u).1, (vote_fibers u).2, countAtMost]

/-- A ten-entry table counts the events 'at most 0,...,9 votes'. -/
def step (old : List Nat) : List Nat :=
  (List.range 10).map fun k =>
    8 * (if k = 0 then 0 else old.getD (k-1) 0) + 104 * old.getD k 0

def table : Nat → List Nat
  | 0 => List.replicate 10 1
  | n + 1 => step (table n)

private theorem table_count (u : Rank) (n k : Nat) (hk : k < 10) :
    countAtMost u n k = (table n).getD k 0 := by
  induction n generalizing k with
  | zero =>
    have base : countAtMost u 0 k = 1 := by simp [countAtMost, histories, atMost]
    rw [base, table, List.getD_eq_getElem?_getD, List.getElem?_replicate]
    simp [hk]
  | succ n ih =>
    rw [step_count, table]
    simp only [step, List.getD_eq_getElem?_getD, List.getElem?_map,
               List.getElem?_range hk, Option.map_some, Option.getD_some]
    rw [ih k hk, ih (k-1) (by omega)]
    rfl

private theorem sorted_rank {xs : List Int} (hs : xs.Pairwise (· ≤ ·))
    (y : Int) (i : Nat) (hi : i < xs.length) :
    xs.getD i 0 < y ↔ i < xs.countP (fun x => decide (x < y)) := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a xs ih =>
    obtain ⟨head_le, tail_sorted⟩ := List.pairwise_cons.mp hs
    by_cases h : a < y
    · cases i with
      | zero => simp [List.countP_cons, h]
      | succ j =>
        have hj : j < xs.length := by simpa using hi
        simpa [List.countP_cons, h] using ih tail_sorted j hj
    · have none : xs.countP (fun x => decide (x < y)) = 0 := by
        apply List.countP_eq_zero.mpr
        intro x hx
        have := head_le x hx
        simp; omega
      cases i with
      | zero => simp [h, List.countP_cons, none]
      | succ j =>
        have hj : j < xs.length := by simpa using hi
        simpa [List.countP_cons, h, none] using ih tail_sorted j hj

/-- The (i+1)st order statistic, counting from zero internally. -/
def sortedValue (xs : List Int) (i : Nat) : Int := (xs.mergeSort).getD i 0

theorem sortedValue_lt (xs : List Int) (i : Nat) (hi : i < xs.length) (y : Int) :
    sortedValue xs i < y ↔ i < xs.countP (fun x => decide (x < y)) := by
  have ordered : (xs.mergeSort).Pairwise (fun a b : Int => a ≤ b) := by
    have s := List.sorted_mergeSort (le := fun a b : Int => decide (a ≤ b))
      (by intro a b c; simp; omega)
      (by intro a b; simp; omega) xs
    simpa using s
  have perm := List.mergeSort_perm xs (fun a b : Int => decide (a ≤ b))
  have hn : i < (xs.mergeSort).length := by simpa using hi
  rw [sortedValue, sorted_rank ordered y i hn]
  exact iff_of_eq (congrArg (fun c => i < c) (perm.countP_eq _))

private theorem sortedValue_mem (xs : List Int) (i : Nat) (hi : i < xs.length) :
    sortedValue xs i ∈ xs := by
  have hi' : i < (xs.mergeSort).length := by simpa using hi
  apply (List.mem_mergeSort (le := fun a b : Int => decide (a ≤ b))).mp
  simp [sortedValue, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi']

private theorem sortedValue_mono (xs : List Int) (i j : Nat) (hij : i ≤ j)
    (hj : j < xs.length) : sortedValue xs i ≤ sortedValue xs j := by
  have hi : i < xs.length := by omega
  have cannot := (sortedValue_lt xs j hj (sortedValue xs i)).mp
  have self : ¬ i < xs.countP (fun x => decide (x < sortedValue xs i)) := by
    rw [← sortedValue_lt xs i hi]; omega
  omega

/-- The 90th upper endpoint among the 99 calibration rows. -/
def upperMiss (t : Rank × Fin 8) (w : List Row) : Bool :=
  decide (sortedValue (w.map (upper t.1)) 89 < label t.2)

private theorem upperMiss_count (t : Rank × Fin 8) (w : List Row) (hw : w.length = 99) :
    upperMiss t w = decide (90 ≤ w.countP (fun a => decide (upper t.1 a < label t.2))) := by
  unfold upperMiss
  simp only [decide_eq_decide]
  rw [sortedValue_lt _ 89 (by simp [hw])]
  simp only [List.countP_map, Function.comp_def]
  rfl

private theorem true_false_count {α : Type} (xs : List α) (p : α → Bool) :
    xs.countP p + xs.countP (fun x => !(p x)) = xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih => cases h : p x <;> simp [h, List.countP_cons] <;> omega

private theorem lengths_in_histories {n : Nat} {w : List Row} (hw : w ∈ histories n) :
    w.length = n := by
  induction n generalizing w with
  | zero => simpa [histories] using hw
  | succ n ih =>
    obtain ⟨a, _, hw⟩ := List.mem_flatMap.mp hw
    obtain ⟨w', hw', rfl⟩ := List.mem_map.mp hw
    simp [ih hw']

private theorem atoms_in_histories {n : Nat} {w : List Row} (hw : w ∈ histories n) :
    ∀ a ∈ w, a ∈ atoms := by
  induction n generalizing w with
  | zero => simp [histories] at hw; subst w; simp
  | succ n ih =>
    obtain ⟨a, ha, hw⟩ := List.mem_flatMap.mp hw
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ha
    · exact ih hv b hb

private theorem one_test_failure_count (t : Rank × Fin 8) :
    (histories 99).countP (upperMiss t) =
    if t.2.val = 0 then countAtMost t.1 99 9 else 0 := by
  by_cases hy : t.2.val = 0
  · rw [if_pos hy, countAtMost]
    apply List.countP_congr
    intro w hw
    have len := lengths_in_histories hw
    have total := true_false_count w (reaches t.1)
    have eqc : w.countP (fun a => decide (upper t.1 a < (14:Int))) =
        w.countP (fun a => !(reaches t.1 a)) := by
      apply List.countP_congr
      intro a _; simp [reaches]
    simp only [upperMiss_count t w len, atMost, label, hy, if_true, decide_eq_true_eq, eqc]
    omega
  · rw [if_neg hy]
    apply List.countP_eq_zero.mpr
    intro w hw
    have z : w.countP (fun a => decide (upper t.1 a < (0:Int))) = 0 := by
      apply List.countP_eq_zero.mpr
      intro a ha
      have bound := (endpoint_bounds t.1 a (atoms_in_histories hw a ha)).2.1
      simp [Int.not_lt.mpr bound]
    simp [upperMiss_count t w (lengths_in_histories hw), label, hy, z]

/-- The original central interval uses rank 10 for its lower endpoint and rank 90
for its upper endpoint. All ranks in the code are zero-based. -/
def intervalMiss (t : Rank × Fin 8) (w : List Row) : Bool :=
  decide (label t.2 < sortedValue (w.map lower) 9 ∨ sortedValue (w.map (upper t.1)) 89 < label t.2)

theorem intervalMiss_eq_upperMiss (t : Rank × Fin 8) {w : List Row} (hw : w ∈ histories 99) :
    intervalMiss t w = upperMiss t w := by
  have hn := lengths_in_histories hw
  have hm := sortedValue_mem (w.map lower) 9 (by simp [hn])
  obtain ⟨a, ha, he⟩ := List.mem_map.mp hm
  have hb := (endpoint_bounds t.1 a (atoms_in_histories hw a ha)).1
  have nonneg : 0 ≤ label t.2 := by unfold label; split <;> decide
  have noLowerMiss : ¬ label t.2 < sortedValue (w.map lower) 9 := by omega
  simp [intervalMiss, upperMiss, noLowerMiss]

/-- Eleven times the linearly interpolated upper quantile used in the authors'
implementation. The quantile level is 10/11, so its zero-based index among 99
observations is 98*(10/11) = 89 + 1/11. -/
def interpolatedNumerator (xs : List Int) : Int :=
  10 * sortedValue xs 89 + sortedValue xs 90

def interpolatedMiss (t : Rank × Fin 8) (w : List Row) : Bool :=
  decide (11 * label t.2 < -interpolatedNumerator (w.map score) ∨
          interpolatedNumerator (w.map (upper t.1)) < 11 * label t.2)

theorem interpolation_agrees (t : Rank × Fin 8) {w : List Row} (hw : w ∈ histories 99) :
    interpolatedMiss t w = intervalMiss t w := by
  have hn := lengths_in_histories hw
  have scoreBound (i : Nat) (h : i < 99) : 0 ≤ sortedValue (w.map score) i := by
    obtain ⟨a, ha, he⟩ := List.mem_map.mp (sortedValue_mem (w.map score) i (by simpa [hn] using h))
    have b := (endpoint_bounds t.1 a (atoms_in_histories hw a ha)).1
    unfold lower at b
    omega
  have upperBound (i : Nat) (h : i < 99) :
      0 ≤ sortedValue (w.map (upper t.1)) i ∧ sortedValue (w.map (upper t.1)) i ≤ 20 := by
    obtain ⟨a, ha, he⟩ := List.mem_map.mp
      (sortedValue_mem (w.map (upper t.1)) i (by simpa [hn] using h))
    rw [← he]
    exact (endpoint_bounds t.1 a (atoms_in_histories hw a ha)).2
  have s0 := scoreBound 89 (by decide)
  have s1 := scoreBound 90 (by decide)
  have u0 := upperBound 89 (by decide)
  have u1 := upperBound 90 (by decide)
  have order := sortedValue_mono (w.map (upper t.1)) 89 90 (by decide) (by simp [hn])
  rw [intervalMiss_eq_upperMiss t hw]
  simp only [interpolatedMiss, upperMiss, interpolatedNumerator, decide_eq_decide, label]
  split <;> omega

/-- Exact numerator over the full conditional test × calibration product space. -/
def failureCount : Nat :=
  (testAtoms.map fun t => (histories 99).countP (intervalMiss t)).sum

theorem computed_failure_count :
    failureCount = 7 * ((table 99).getD 9 0) := by
  have agree (t : Rank × Fin 8) : (histories 99).countP (intervalMiss t) =
      (histories 99).countP (upperMiss t) := by
    apply List.countP_congr
    intro w hw; rw [intervalMiss_eq_upperMiss t hw]
  unfold failureCount
  simp only [agree]
  simp only [one_test_failure_count, table_count _ 99 9 (by decide)]
  change (testAtoms.map fun t => if t.2.val = 0 then (table 99).getD 9 0 else 0).sum = _
  generalize (table 99).getD 9 0 = c
  have h := sum_two_values testAtoms (fun t => decide (t.2.val = 0)) c 0
  have seven : testAtoms.countP (fun t => decide (t.2.val = 0)) = 7 := by decide
  simpa only [seven, decide_eq_true_eq, Nat.mul_zero, Nat.add_zero] using h

/-- In the conditional product space, the sorted prediction interval misses
more than one tenth of the time. -/
theorem finite_counterexample :
    10 * failureCount > testAtoms.length * (histories 99).length := by
  rw [computed_failure_count, model_sizes.2, history_space_size]
  decide

/-- An exact eight-place enclosure of the conditional failure probability. -/
theorem probability_enclosure :
    let denominator := testAtoms.length * (histories 99).length
    10383851 * denominator < 100000000 * failureCount ∧
    100000000 * failureCount < 10383852 * denominator := by
  dsimp only
  rw [computed_failure_count, model_sizes.2, history_space_size]
  decide

#print axioms finite_counterexample
#print axioms probability_enclosure
#print axioms interpolation_agrees

end NestedCounterexample
