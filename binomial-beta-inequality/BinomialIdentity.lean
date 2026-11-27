import Std

/-!
A coefficient proof for the derivative of a binomial mean excess.
We represent a homogeneous polynomial of degree n by its integer coefficients:
entry j multiplies x^j y^(n-j). Along x=p and y=1-p, differentiation is
the difference of the two formal partial derivatives.
-/
namespace BinomialIdentity

/-- Pascal's definition of the binomial coefficient, also defined for j > n. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, j+1 => choose n j + choose n (j+1)

private theorem pascal (n j : Nat) : choose (n+1) (j+1) = choose n j + choose n (j+1) := rfl

/-- Mark one of j+1 selected positions in a set of size n+1. -/
theorem marked_selected (n j : Nat) :
    (j+1) * choose (n+1) (j+1) = (n+1) * choose n j := by
  induction n generalizing j with
  | zero => cases j <;> simp [choose]
  | succ n ih =>
    cases j with
    | zero =>
      have h := ih 0
      simp only [choose, Nat.one_mul, Nat.mul_one] at h ⊢
      omega
    | succ j =>
      have h1 := ih j
      have h2 := ih (j+1)
      rw [pascal (n+1) (j+1), Nat.mul_add, Nat.succ_mul (j+1)]
      rw [h1, h2, Nat.succ_mul (n+1), pascal n j, Nat.mul_add]
      omega

/-- Mark one of the n+1-j unselected positions. -/
theorem marked_unselected (n j : Nat) :
    (n+1-j) * choose (n+1) j = (n+1) * choose n j := by
  cases j with
  | zero => simp [choose]
  | succ j =>
    have h := marked_selected n j
    rw [Nat.sub_mul, h, pascal n j, Nat.mul_add]
    omega

/-- j-th coefficient in the ordinary monomial basis of the Bernstein sum
Σⱼ u(j) C(n,j) x^j y^(n-j). -/
def coeff (n : Nat) (u : Nat → Int) (j : Nat) : Int := (choose n j : Int) * u j

/-- For degree n+1, the coefficient of x^j y^(n-j) in (∂x−∂y)P.
Only indices j ≤ n describe monomials of the result. -/
def derivativeCoeff (n : Nat) (c : Nat → Int) (j : Nat) : Int :=
  ((j+1 : Nat) : Int) * c (j+1) - ((n+1-j : Nat) : Int) * c j

/-- Differentiating a Bernstein sum replaces its weights by forward differences. -/
theorem bernstein_derivative (n : Nat) (u : Nat → Int) (j : Nat) :
    derivativeCoeff n (coeff (n+1) u) j =
    ((n+1 : Nat) : Int) * coeff n (fun i => u (i+1) - u i) j := by
  have selected : ((j+1 : Nat) : Int) * (choose (n+1) (j+1) : Int) =
      ((n+1 : Nat) : Int) * (choose n j : Int) := by
    rw [← Int.natCast_mul, ← Int.natCast_mul, marked_selected]
  have unselected : ((n+1-j : Nat) : Int) * (choose (n+1) j : Int) =
      ((n+1 : Nat) : Int) * (choose n j : Int) := by
    rw [← Int.natCast_mul, ← Int.natCast_mul, marked_unselected]
  unfold derivativeCoeff coeff
  simp only [← Int.mul_assoc, selected, unselected, Int.mul_sub]

/-- On natural counts, subtraction truncated at zero is the positive part. -/
def excess (k j : Nat) : Int := ((j - k : Nat) : Int)

theorem excess_difference (k j : Nat) :
    excess k (j+1) - excess k j = if k ≤ j then 1 else 0 := by
  unfold excess
  split <;> omega

/-- For X~Bin(n+1,p), the polynomial derivative of E[(X-k)⁺] is (n+1)
times the degree-n Bernstein sum with weights 1_{j≥k}. This latter sum at
(x,y)=(p,1-p) is precisely P(Bin(n,p)≥k). -/
theorem mean_excess_derivative (n k j : Nat) :
    derivativeCoeff n (coeff (n+1) (excess k)) j =
    ((n+1 : Nat) : Int) * coeff n (fun i => if k ≤ i then 1 else 0) j := by
  rw [bernstein_derivative]
  simp only [excess_difference]

/-- Differentiating a binomial upper tail leaves a single beta-density
monomial. Threshold k+1 is positive, so the tail polynomial is zero at p=0. -/
theorem tail_derivative (n k j : Nat) :
    derivativeCoeff n (coeff (n+1) (fun i => if k+1 ≤ i then 1 else 0)) j =
    (if j = k then (((n+1) * choose n k : Nat) : Int) else 0) := by
  rw [bernstein_derivative]
  unfold coeff
  by_cases h : j = k
  · subst j
    have hk : ¬ k+1 ≤ k := by omega
    simp [Int.natCast_mul, hk]
  · by_cases hk : k+1 ≤ j
    · have hk' : k+1 ≤ j+1 := by omega
      simp [h, hk, hk']
    · have hk' : ¬ k+1 ≤ j+1 := by omega
      simp [h, hk, hk']

#print axioms tail_derivative
#print axioms marked_selected
#print axioms marked_unselected
#print axioms bernstein_derivative
#print axioms mean_excess_derivative

end BinomialIdentity
