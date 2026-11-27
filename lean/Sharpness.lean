import Std

/-!
Sharpness of the mask-conditional miscoverage bound for unmodified CP-MDA-Nested.
The final theorem is `NestedSharpness.sharpness_for_actual_endpoints`.
It counts explicit finite histories using the corrected empirical quantile.
All fitted endpoints use the two reversed feature rankings also used in
NestedCounterexample.lean. This file checks independently with Lean 4.19.0.
-/

namespace NestedSharpness
/-- Sum over n independent draws. A hit has s elementary outcomes and
increments the centered count by f; a miss has f outcomes and decrements it by s. -/
def countWalk (s f : Int) (g : Int → Int) : Nat → Int → Int
  | 0, x => g x
  | n+1, x => s * countWalk s f g n (x+f) + f * countWalk s f g n (x-s)

private theorem variance_step (s f x y : Int) :
    s * ((x+f)*(x+f)+y) + f * ((x-s)*(x-s)+y)
      = (s+f)*(x*x + (y+s*f)) := by
  simp only [Int.sub_eq_add_neg, Int.mul_add, Int.add_mul, Int.neg_mul,
    Int.mul_neg, Int.neg_neg, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  omega

theorem population_second_moment (s f : Int) (n : Nat) (x : Int) :
    countWalk s f (fun z => z*z) n x =
       (s+f)^n * (x*x + (n:Int)*s*f) := by
  induction n generalizing x with
  | zero => simp [countWalk]
  | succ n ih =>
    simp only [countWalk, ih]
    rw [show s*((s+f)^n*((x+f)*(x+f)+(n:Int)*s*f))
          + f*((s+f)^n*((x-s)*(x-s)+(n:Int)*s*f))
        = (s+f)^n * (s*((x+f)*(x+f)+(n:Int)*s*f)
          + f*((x-s)*(x-s)+(n:Int)*s*f)) by
          rw [Int.mul_add ((s+f)^n) (s*_) (f*_)]; ac_rfl]
    rw [variance_step]
    simp only [Int.pow_succ, Int.natCast_succ, Int.add_mul, Int.one_mul, Int.mul_assoc]

private theorem walk_monotone (s f : Nat) {g h : Int → Int} (hyp : ∀ x, g x ≤ h x)
    (n : Nat) (x : Int) : countWalk s f g n x ≤ countWalk s f h n x := by
  induction n generalizing x with
  | zero => exact hyp x
  | succ n ih =>
    exact Int.add_le_add (Int.mul_le_mul_of_nonneg_left (ih _) (by omega))
      (Int.mul_le_mul_of_nonneg_left (ih _) (by omega))

private theorem walk_scale (s f : Int) (g : Int → Int) (c : Int) (n : Nat) (x : Int) :
    countWalk s f (fun z => c * g z) n x = c * countWalk s f g n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    simp only [countWalk, ih, Int.mul_add, Int.mul_left_comm, Int.mul_comm, Int.mul_assoc]

/-- Exact unnormalised one-sided Chebyshev bound on a product of Bernoulli rows.
The denominator of the product probability is (s+f)^n. -/
theorem tail_count_bound (s f n : Nat) (t : Int) (ht : 0 ≤ t) :
    t*t*countWalk s f (fun z => if t ≤ z then 1 else 0) n 0
      ≤ (s+f : Int)^n * ((n:Int)*s*f) := by
  have h := walk_monotone s f
    (g := fun z => t*t * (if t ≤ z then 1 else 0)) (h := fun z => z*z)
    (fun z => by
      by_cases hz : t ≤ z
      · simpa [hz] using Int.mul_self_le_mul_self ht hz
      · simp only [if_neg hz, Int.mul_zero]
        by_cases h : 0 ≤ z
        · exact Int.mul_nonneg h h
        · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)) n 0
  simpa [walk_scale, population_second_moment] using h



/-- Uncentered product count. Each hit increments the score by one. -/
def hitWalk (s f : Int) (g : Int → Int) : Nat → Int → Int
  | 0, x => g x
  | n+1, x => s * hitWalk s f g n (x+1) + f * hitWalk s f g n x

theorem hitWalk_total (s f : Int) (n : Nat) (x : Int) :
    hitWalk s f (fun _ => 1) n x = (s+f)^n := by
  induction n generalizing x with
  | zero => simp [hitWalk]
  | succ n ih => simp only [hitWalk, ih, Int.pow_succ, Int.add_mul, Int.mul_add, Int.mul_comm]

/-- For the chosen calibration sizes, the corrected lower rank counts a*L
rows exactly. This identity retains the conformal n+1 correction. -/
theorem corrected_rank (a b L : Nat) (hab : a < b) :
    (b*L+1)*a/b = a*L := by
  rw [Nat.add_mul, Nat.one_mul, show b*L*a=b*(a*L) by ac_rfl]
  simp [Nat.mul_add_div (show 0<b by omega), Nat.div_eq_of_lt hab]

private theorem recenter (s f : Int) (g : Int → Int) (c x : Int) (n : Nat) :
    hitWalk s f (fun z => g (c + (s+f)*z)) n x =
      countWalk s f g n (c + (s+f)*x + s*(n:Int)) := by
  induction n generalizing x with
  | zero => simp [hitWalk, countWalk]
  | succ n ih =>
    simp only [hitWalk, countWalk, ih, Int.natCast_succ, Int.mul_add, Int.mul_one]
    congr 2 <;> congr 1 <;> omega

/-- Number of histories with at least k hits among n independent rows.
Each row has s hit atoms and f miss atoms. -/
def atLeast (s f n k : Nat) : Int :=
  hitWalk s f (fun z => if (k:Int) ≤ z then 1 else 0) n 0

private theorem raw_to_centered (s f n k : Nat) (hpos : 0 < s+f) :
    atLeast s f n k = countWalk s f
      (fun z => if ((s+f:Int)*k - s*n) ≤ z then 1 else 0) n 0 := by
  let g := fun (z : Int) => if ((s+f:Int)*k - s*n) ≤ z then (1:Int) else 0
  have h := recenter (s:Int) f g (-((s:Int)*n)) 0 n
  have hp : 0 < (s+f:Int) := by omega
  have hg : (fun z : Int => if (k:Int) ≤ z then (1:Int) else 0) =
      (fun z : Int => g (-(s*n) + (s+f)*z)) := by
    funext z
    unfold g
    by_cases hh : (k:Int) ≤ z
    · have hmul := Int.mul_le_mul_of_nonneg_left hh (Int.le_of_lt hp)
      simp [hh, show (s+f:Int)*k - s*n ≤ -(s*n) + (s+f)*z by omega]
    · have hmul := Int.mul_lt_mul_of_pos_left (Int.lt_of_not_ge hh) hp
      simp [hh, show ¬((s+f:Int)*k - s*n ≤ -(s*n) + (s+f)*z) by omega]
  unfold atLeast
  rw [hg, h]
  simp only [Int.mul_zero, Int.add_zero]
  rw [show -((s:Int)*n)+(s:Int)*n=0 by omega]

private theorem walk_nonnegative (s f : Nat) (g : Int → Int) (hg : ∀ z, 0 ≤ g z)
    (n : Nat) (x : Int) : 0 ≤ countWalk s f g n x := by
  induction n generalizing x with
  | zero => exact hg x
  | succ n ih => exact Int.add_nonneg (Int.mul_nonneg (by omega) (ih _))
                    (Int.mul_nonneg (by omega) (ih _))

/-- For every rational cutoff a/b above s/(s+f), the exceedance probability
can be made smaller than 1/C, with n a multiple of b. The inequalities contain
only integer counts. For 0 < a < b, floor((n+1)a/b) is exactly a*L. -/
theorem eventually_rare (s f a b C : Nat) (hp : 0 < s+f) (hb : 0 < b)
    (hgap : b*s < a*(s+f)) :
    ∃ L : Nat, 0 < L ∧ 0 < b*L ∧ (C:Int)*atLeast s f (b*L) (a*L) < (s+f:Int)^(b*L) := by
  let L := C*b*s*f+1
  refine ⟨L, by omega, Nat.mul_pos hb (by omega), ?_⟩
  let d : Int := (a:Int)*(s+f) - b*s
  have hd : 1 ≤ d := by
    have h := Int.ofNat_lt.mpr hgap
    simp only [Int.ofNat_mul, Int.ofNat_add] at h
    unfold d
    omega
  let n := b*L
  let t : Int := (L:Int)*d
  have hL : 0 < (L:Int) := by unfold L; omega
  have hLt : (L:Int) ≤ t := by
    simpa [t] using Int.mul_le_mul_of_nonneg_left hd (Int.le_of_lt hL)
  have ht : 0 ≤ t := by omega
  have htform : (s+f:Int)*(a*L:Nat) - (s:Int)*n = t := by
    simp only [n, t, d, Int.ofNat_mul, Int.mul_sub, Int.sub_mul, Int.mul_comm, Int.mul_assoc,
      Int.mul_left_comm]
  let H := atLeast s f n (a*L)
  have hs : t*t*H ≤ (s+f:Int)^n * ((n:Int)*s*f) := by
    simpa only [H, raw_to_centered s f n (a*L) hp, htform] using
      tail_count_bound s f n t ht
  have hH : 0 ≤ H := by
    unfold H
    rw [raw_to_centered s f n (a*L) hp]
    apply walk_nonnegative
    intro z; split <;> decide
  have hsmall : (L:Int)*L*H ≤ (s+f:Int)^n * ((n:Int)*s*f) :=
    Int.le_trans (Int.mul_le_mul_of_nonneg_right
      (Int.mul_self_le_mul_self (Int.le_of_lt hL) hLt) hH) hs
  have hsmall' : (L:Int)*H ≤ (s+f:Int)^n * ((b:Int)*s*f) := by
    apply Int.le_of_mul_le_mul_left (a := (L:Int)) _ hL
    simpa only [n, Int.ofNat_mul, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] using hsmall
  let D : Int := (s+f:Int)^n
  have hD : 0 < D := Int.pow_pos (by omega)
  have net : (C:Int)*((b:Int)*s*f) < (L:Int) := by
    simp only [L, Int.ofNat_add, Int.ofNat_mul, Int.mul_assoc]
    omega
  have left := Int.mul_le_mul_of_nonneg_left hsmall' (by omega : 0 ≤ (C:Int))
  have right := Int.mul_lt_mul_of_pos_left net hD
  apply Int.lt_of_mul_lt_mul_left (a := (L:Int)) _ (Int.le_of_lt hL)
  have lhs : (L:Int)*((C:Int)*H) ≤ D*((C:Int)*((b:Int)*s*f)) := by
    simpa only [D, Int.mul_assoc, Int.mul_comm, Int.mul_left_comm] using left
  simpa only [H, D, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm] using Int.lt_of_le_of_lt lhs right


/-- For target error u/v < 2a/b, choose a response rate R/Q between u/v
and 2a/b, then a rank-grid size K so that its success rate R(K+1)/(2KQ)
is already below a/b. All three quantities are explicit. -/
theorem grid_parameters (a b u v : Nat) (ha : 0 < a) (hv : 0 < v)
    (hlevel : 2*a < b) (htarget : u*b < 2*a*v) :
    ∃ R Q K : Nat, 0 < R ∧ R < Q ∧ 0 < K ∧ u*Q < R*v ∧
      b*(R*(K+1)) < a*(2*K*Q) := by
  let R := u*b + 2*a*v
  let Q := 2*b*v
  let K := b*R+1
  have hRpos : 0 < R := Nat.lt_of_lt_of_le
    (Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) ha) hv) (Nat.le_add_left _ _)
  have hRQ : R < Q := by
    have hh := Nat.mul_lt_mul_of_pos_right hlevel hv
    unfold R Q
    simp only [Nat.mul_assoc] at *
    omega
  have vlo : u*Q < R*v := by
    have hh := Nat.mul_lt_mul_of_pos_right htarget hv
    unfold Q R
    simp only [show (2:Nat) = 1+1 from rfl, Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] at *
    omega
  have gap : b*R < 2*a*Q := by
    have hh := Nat.mul_lt_mul_of_pos_left htarget (show 0<b by omega)
    unfold Q R
    simp only [show (2:Nat) = 1+1 from rfl, Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] at *
    omega
  refine ⟨R,Q,K,hRpos,hRQ,by omega,vlo,?_⟩
  have hh := Nat.mul_le_mul_left K (show b*R+1 ≤ 2*a*Q by omega)
  have hbk : b*R < K := by omega
  simp only [show (2:Nat) = 1+1 from rfl, Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] at *
  omega


/-- Every rational target u/v strictly below twice the nominal error a/b can
be exceeded by the product-count model of reversed finite feature rankings.
Conditional on the positive test label, a row hits with probability
s/D = R(K+1)/(2KQ). The output inequality compares integer counts, without
requiring a probability or real-analysis library. -/
theorem sharp_grid_error (a b u v : Nat) (ha : 0 < a) (hv : 0 < v)
    (hlevel : 2*a < b) (htarget : u*b < 2*a*v) :
    ∃ R Q K L : Nat, 0 < R ∧ R < Q ∧ 0 < K ∧ 0 < L ∧
      let D := 2*K*Q
      let s := R*(K+1)
      let B := (D:Int)^(b*L)
      (u:Int)*Q*B < (v:Int)*R*(B-atLeast s (D-s) (b*L) (((b*L+1)*a)/b)) := by
  obtain ⟨R,Q,K,hR,hQ,hK,hlo,hgap⟩ := grid_parameters a b u v ha hv hlevel htarget
  let D := 2*K*Q
  let s := R*(K+1)
  have hD : 0 < D := Nat.mul_pos (Nat.mul_pos (by decide : 0 < 2) hK) (by omega)
  have hs : s ≤ D := by
    by_cases hi : s ≤ D
    · exact hi
    · have hbad := Nat.mul_le_mul (show a ≤ b by omega) (show D ≤ s by omega)
      exact False.elim ((Nat.not_le_of_gt hgap) hbad)
  have hsum : s+(D-s) = D := by omega
  let C := v*R+1
  obtain ⟨L,hL,_,hc⟩ := eventually_rare s (D-s) a b C (by omega) (by omega)
    (by simpa only [hsum] using hgap)
  refine ⟨R,Q,K,L,hR,hQ,hK,hL,?_⟩
  let B := (D:Int)^(b*L)
  let H := atLeast s (D-s) (b*L) (a*L)
  dsimp only
  rw [corrected_rank a b L (by omega)]
  change (u:Int)*Q*B < (v:Int)*R*(B-H)
  have hsum' : (s:Int)+(D-s:Nat) = (D:Int) := by omega
  rw [hsum'] at hc
  change (C:Int)*H < B at hc
  have hH : 0 ≤ H := by
    unfold H
    rw [raw_to_centered s (D-s) (b*L) (a*L) (by omega)]
    apply walk_nonnegative
    intro z; split <;> decide
  have hB : 0 < B := Int.pow_pos (by omega)
  have hc' : (v:Int)*R*H < B := by
    apply Int.lt_of_le_of_lt _ hc
    exact Int.mul_le_mul_of_nonneg_right (by simp [C, Int.ofNat_add, Int.ofNat_mul]; omega) hH
  have hcoef : (u:Int)*Q+1 ≤ (v:Int)*R := by
    have h' := Int.ofNat_lt.mpr hlo
    simp only [Int.ofNat_mul] at h'
    rw [Int.mul_comm (v:Int) R]
    omega
  have hh := Int.mul_le_mul_of_nonneg_right hcoef (Int.le_of_lt hB)
  rw [Int.add_mul, Int.one_mul] at hh
  rw [Int.mul_sub]
  omega

end NestedSharpness
#print axioms NestedSharpness.sharp_grid_error

namespace NestedGrid

/-- The events t < j in a grid of K consecutive ranks. -/
private theorem count_initial (K j : Nat) :
    (List.range K).countP (fun t => decide (t < j)) = min K j := by
  induction K with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.countP_append, ih]
    by_cases h : n < j <;> simp [h] <;> omega

/-- The events j ≤ t in a grid of K consecutive ranks. -/
private theorem count_final (K j : Nat) :
    (List.range K).countP (fun t => decide (j ≤ t)) = K - j := by
  induction K with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.countP_append, ih]
    by_cases h : j ≤ n <;> simp [h] <;> omega

/-- A missing second feature is imputed by the first. Otherwise it has reversed rank. -/
def feature (K : Nat) (missing : Bool) (t : Nat) : Nat :=
  if missing then t else K - 1 - t

/-- At a positive calibration label the upper endpoint reaches the positive test
label precisely when the calibration feature does not exceed the temporary test feature. -/
def eligible (K j : Nat) (branch : Bool × Nat) : Bool :=
  decide (feature K branch.1 branch.2 ≤ feature K branch.1 j)

def branches (K : Nat) : List (Bool × Nat) :=
  ((List.range K).map fun t => (true, t)) ++ ((List.range K).map fun t => (false, t))

theorem grid_mask_counts (K j : Nat) (hj : j < K) :
    (List.range K).countP (fun t => eligible K j (true, t)) = j + 1 ∧
    (List.range K).countP (fun t => eligible K j (false, t)) = K - j := by
  constructor
  · calc
      _ = (List.range K).countP (fun t => decide (t < j+1)) := by
        apply List.countP_congr
        intro t _
        simp [eligible, feature, Nat.lt_succ_iff]
      _ = _ := by rw [count_initial, Nat.min_eq_right (by omega)]
  · calc
      _ = (List.range K).countP (fun t => decide (j ≤ t)) := by
        apply List.countP_congr
        intro t ht
        have := List.mem_range.mp ht
        simp only [eligible, feature, Bool.false_eq_true, if_false, decide_eq_true_eq]
        omega
      _ = _ := count_final K j

private theorem grid_branch_count (K j : Nat) (hj : j < K) :
    (branches K).countP (eligible K j) = K+1 := by
  have ⟨hm, ho⟩ := grid_mask_counts K j hj
  simp only [branches, List.countP_append, List.countP_map, Function.comp_def]
  rw [hm, ho]; omega

private theorem count_product {α β : Type} (xs : List α) (ys : List β)
    (p : α → Bool) (q : β → Bool) :
    (xs.flatMap (fun x => ys.map (fun y => (x,y)))).countP
      (fun z => p z.1 && q z.2) = xs.countP p * ys.countP q := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.countP_append, ih, List.countP_map]
    cases h : p x <;> simp [List.countP_cons, Function.comp_def, h, Nat.add_mul, Nat.add_comm]

private theorem product_length {α β : Type} (xs : List α) (ys : List β) :
    (xs.flatMap (fun x => ys.map (fun y => (x,y)))).length = xs.length * ys.length := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.succ_mul, Nat.add_comm]

/-- Every atom is one missingness choice, one feature rank and one Bernoulli source. -/
def gridRows (K D : Nat) : List ((Bool × Nat) × Nat) :=
  (branches K).flatMap fun b => (List.range D).map fun y => (b,y)

def reachesPositive (K j R : Nat) (row : (Bool × Nat) × Nat) : Bool :=
  eligible K j row.1 && decide (row.2 < R)

/-- Given test rank j, positive label probability R/D, and K grid ranks, the
exact hitting fraction is R(K+1)/(2KD) on the explicitly enumerated product. -/
theorem grid_row_ratio (K j R D : Nat) (hj : j < K) (hR : R ≤ D) :
    (gridRows K D).countP (reachesPositive K j R) = R*(K+1) ∧
    (gridRows K D).length = 2*K*D := by
  constructor
  · unfold gridRows reachesPositive
    rw [count_product (branches K) (List.range D) (eligible K j) (fun y => decide (y < R)),
        grid_branch_count K j hj, count_initial, Nat.min_eq_right hR, Nat.mul_comm]
  · unfold gridRows
    rw [product_length]
    simp [branches, Nat.two_mul]

/-- Upper endpoint of the unmodified row interval, in units 1/(2K).
The two fitted quantiles in these units are 0 and the imputed second feature. -/
def upperEndpoint (K j R : Nat) (row : (Bool × Nat) × Nat) : Int :=
  let y : Int := if row.2 < R then ((2*K : Nat) : Int) else 0
  let v : Int := feature K row.1.1 row.1.2
  let vt : Int := feature K row.1.1 j
  vt + max (-y) (y-v)

private theorem feature_lt (K t : Nat) (b : Bool) (ht : t<K) : feature K b t < K := by
  cases b <;> simp [feature] <;> omega

private theorem endpoint_vote (K j R : Nat) (b : Bool) (t y : Nat)
    (hj : j < K) (ht : t < K) :
    decide (((2*K : Nat) : Int) ≤ upperEndpoint K j R ((b,t),y)) =
      reachesPositive K j R ((b,t),y) := by
  have hv := feature_lt K t b ht
  have hvt := feature_lt K j b hj
  simp only [reachesPositive, upperEndpoint, eligible]
  by_cases hy : y < R
  · simp only [hy, decide_true, Bool.and_true, if_true]
    have score : -((2*K : Nat) : Int) ≤ ((2*K : Nat) : Int) - (feature K b t : Int) := by omega
    rw [Int.max_eq_right score]
    by_cases h : feature K b t ≤ feature K b j
    · simp [h]; omega
    · simp [h]; omega
  · simp only [hy, decide_false, Bool.and_false, if_false, Int.neg_zero, Int.zero_sub]
    have score : -(feature K b t : Int) ≤ 0 := by omega
    rw [Int.max_eq_left score]
    simp; omega

/-- The row count uses the actual upper endpoint from the CQR formula.
A positive test label has scaled value 2K. -/
theorem grid_endpoint_ratio (K j R D : Nat) (hj : j < K) (hR : R ≤ D) :
    (gridRows K D).countP (fun row => decide (((2*K : Nat) : Int) ≤ upperEndpoint K j R row))
      = R*(K+1) ∧ (gridRows K D).length = 2*K*D := by
  have ⟨hh, hs⟩ := grid_row_ratio K j R D hj hR
  refine ⟨?_, hs⟩
  rw [← hh]
  apply List.countP_congr
  intro row hrow
  obtain ⟨b, hb, y, _, rfl⟩ : ∃ b ∈ branches K, ∃ y ∈ List.range D, (b,y) = row := by
    simpa [gridRows] using hrow
  have ht : b.2 < K := by
    simp only [branches, List.mem_append, List.mem_map, List.mem_range] at hb
    rcases hb with ⟨_,ht,rfl⟩ | ⟨_,ht,rfl⟩ <;> exact ht
  rw [endpoint_vote K j R b.1 b.2 y hj ht]

#print axioms grid_endpoint_ratio

end NestedGrid

namespace NestedSharpness
/-- Explicit equally weighted ordered histories of independently sampled rows. -/
def histories {A : Type} (rows : List A) : Nat → List (List A)
  | 0 => [[]]
  | n+1 => rows.flatMap fun a => (histories rows n).map (a :: ·)

private theorem sum_const {A : Type} (xs : List A) (c : Nat) :
    (xs.map (fun _ => c)).sum = xs.length*c := by
  induction xs with
  | nil => simp
  | cons a xs ih => simp [ih, Nat.succ_mul, Nat.add_comm]

theorem number_of_histories {A : Type} (rows : List A) (n : Nat) :
    (histories rows n).length = rows.length^n := by
  induction n with
  | zero => simp [histories]
  | succ n ih =>
    simp only [histories, List.length_flatMap, List.length_map, ih, sum_const,
      Nat.pow_succ, Nat.mul_comm]

private theorem count_flatMap {A B : Type} (p : B → Bool) (xs : List A)
    (f : A → List B) :
    (xs.flatMap f).countP p = (xs.map fun x => (f x).countP p).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih, List.countP_append]

private theorem count_two_branches {A : Type} (xs : List A) (p : A → Bool) (a b : Nat) :
    (xs.map fun x => if p x then a else b).sum =
      xs.countP p * a + xs.countP (fun x => !(p x)) * b := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases h : p x <;> simp [h, ih, List.countP_cons, Nat.add_mul] <;> omega

private theorem count_complement {A : Type} (xs : List A) (p : A → Bool) :
    xs.countP p + xs.countP (fun x => !(p x)) = xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases h : p x <;> simp [h, List.countP_cons] <;> omega

private theorem histories_count {A : Type} (rows : List A) (p : A → Bool)
    (n k x : Nat) :
    ((histories rows n).countP (fun w => decide (k ≤ x+w.countP p)) : Int) =
      hitWalk (rows.countP p) (rows.countP (fun a => !(p a)))
        (fun i => if (k:Int) ≤ i then 1 else 0) n x := by
  induction n generalizing x with
  | zero =>
    by_cases h : k ≤ x <;> simp [histories, hitWalk, h]
  | succ n ih =>
    let next := fun y : Nat => (histories rows n).countP (fun w => decide (k≤y+w.countP p))
    have unfold_h : (histories rows (n+1)).countP (fun w => decide (k≤x+w.countP p)) =
       rows.countP p * next (x+1) + rows.countP (fun a => !(p a)) * next x := by
      rw [histories, count_flatMap, ← count_two_branches]
      congr 1
      apply List.map_congr_left
      intro a _
      rw [List.countP_map]
      cases h : p a
      · simp [next, h, List.countP_cons, Function.comp_def]
      · simp only [next, h, if_true]
        apply List.countP_congr
        intro w _
        simp [Function.comp_def, List.countP_cons, h]
        omega
    rw [unfold_h]
    simp only [Int.ofNat_add, Int.ofNat_mul, next, ih, hitWalk, Int.natCast_succ]

/-- Count precisely those histories in which enough actual upper endpoints
reach a positive test label. The test mask is complete and its rank is j. -/
def positiveCovers (K Q R j n k : Nat) : Nat :=
    (histories (NestedGrid.gridRows K Q) n).countP (fun w => decide (k ≤
      w.countP (fun row => decide (((2*K : Nat) : Int) ≤ NestedGrid.upperEndpoint K j R row))))

theorem product_grid_count (K Q R j n k : Nat) (hj : j<K) (hR : R≤Q) :
    (positiveCovers K Q R j n k : Int) =
       atLeast (R*(K+1)) (2*K*Q-R*(K+1)) n k := by
  let rows := NestedGrid.gridRows K Q
  let p := fun row => decide (((2*K : Nat) : Int) ≤ NestedGrid.upperEndpoint K j R row)
  have ⟨h1,h2⟩ := NestedGrid.grid_endpoint_ratio K j R Q hj hR
  have hhit : rows.countP p = R*(K+1) := h1
  have hlen : rows.length = 2*K*Q := h2
  have hc := count_complement rows p
  have hmiss : rows.countP (fun a => !(p a)) = 2*K*Q-R*(K+1) := by omega
  have h := histories_count rows p n k 0
  simpa only [Nat.zero_add, hhit, hmiss, atLeast, positiveCovers] using h

/-- For every test rank in the fully observed mask, the exact integer count of
positive-label failures alone exceeds the target probability u/v, after multiplying
by R/Q. Thus it lower bounds the miscoverage over the independent test label. -/
theorem sharpness_for_actual_endpoints (a b u v : Nat) (ha : 0<a) (hv : 0<v)
    (hlevel : 2*a<b) (htarget : u*b<2*a*v) :
    ∃ R Q K L : Nat, 0<R ∧ R<Q ∧ 0<K ∧ 0<L ∧ ∀ j<K,
      let B : Int := (histories (NestedGrid.gridRows K Q) (b*L)).length
      (u:Int)*Q*B < (v:Int)*R*(B-positiveCovers K Q R j (b*L) ((b*L+1)*a/b)) := by
  obtain ⟨R,Q,K,L,hR,hQ,hK,hL,h⟩ := sharp_grid_error a b u v ha hv hlevel htarget
  refine ⟨R,Q,K,L,hR,hQ,hK,hL,fun j hj => ?_⟩
  dsimp only
  have hz := (NestedGrid.grid_endpoint_ratio K j R Q hj (Nat.le_of_lt hQ)).2
  rw [number_of_histories, hz, product_grid_count K Q R j _ _ hj (Nat.le_of_lt hQ)]
  simp only [Int.natCast_pow]
  exact h

end NestedSharpness
#print axioms NestedSharpness.sharpness_for_actual_endpoints
