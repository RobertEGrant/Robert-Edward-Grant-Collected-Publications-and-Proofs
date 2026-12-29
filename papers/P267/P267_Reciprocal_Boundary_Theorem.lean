/-
  Paper ID: P267
  Title: Reciprocal Boundary Theorem
  Author: Robert Edward Grant (The Institute of Unified Mathematics)
  Lean Version: Lean 4.20.0 (Core Prelude Only, Zero External Imports)

  Description:
  Standalone, machine-checked formalization of the Reciprocal Boundary Theorem
  and its core algebraic, order-theoretic, and Pythagorean invariants in exact
  cleared-denominator integer arithmetic.
-/

namespace PolymathBfn.P267

/-! ### Core Algebraic Helpers -/

private theorem sq_nonneg (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -a := by omega
    have hmul : 0 ≤ (-a) * (-a) := Int.mul_nonneg hneg hneg
    rw [Int.neg_mul_neg] at hmul
    exact hmul

private theorem sq_eq_zero_iff (a : Int) : a * a = 0 ↔ a = 0 := by
  constructor
  · intro h
    cases Int.mul_eq_zero.mp h with
    | inl h0 => exact h0
    | inr h0 => exact h0
  · intro h
    rw [h]
    rfl

private theorem sub_sq_expand (p q : Int) :
    (p - q) * (p - q) = p * p + q * q - 2 * (p * q) := by
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
  have hcomm : q * p = p * q := Int.mul_comm q p
  rw [hcomm]
  omega

private theorem add_sq_expand (p q : Int) :
    (p + q) * (p + q) = p * p + q * q + 2 * (p * q) := by
  rw [Int.add_mul, Int.mul_add, Int.mul_add]
  have hcomm : q * p = p * q := Int.mul_comm q p
  rw [hcomm]
  omega

/-! ### Main Theorems of the Reciprocal Boundary Theorem (P267) -/

/-- Theorem 1: Reciprocal Product Invariance.
    In cleared-denominator form for `x = p / q` and `1 / x = q / p`,
    the product `p * q = q * p` is invariant and satisfies `(p * q)^2 = p^2 * q^2`. -/
theorem reciprocal_product_identity (p q : Int) :
    p * q = q * p ∧ (p * q) * (p * q) = (p * p) * (q * q) := by
  constructor
  · exact Int.mul_comm p q
  · calc
      (p * q) * (p * q) = p * (q * (p * q)) := by rw [Int.mul_assoc]
      _ = p * ((q * p) * q) := by rw [← Int.mul_assoc q p q]
      _ = p * ((p * q) * q) := by rw [Int.mul_comm q p]
      _ = p * (p * (q * q)) := by rw [Int.mul_assoc p q q]
      _ = (p * p) * (q * q) := by rw [← Int.mul_assoc]

/-- Theorem 2: Reciprocal Sum Lower Bound.
    For all integers `p, q`, `p^2 + q^2 ≥ 2 * p * q`, corresponding to
    `p / q + q / p ≥ 2` for `p, q > 0`. -/
theorem reciprocal_sum_lower_bound (p q : Int) :
    2 * (p * q) ≤ p * p + q * q := by
  have hsq : 0 ≤ (p - q) * (p - q) := sq_nonneg (p - q)
  rw [sub_sq_expand] at hsq
  omega

/-- Theorem 3: Reciprocal Boundary Characterization.
    The reciprocal sum attains its lower bound `p^2 + q^2 = 2 * p * q`
    if and only if `p = q` (the reciprocal boundary `x = 1 / x = 1`). -/
theorem reciprocal_boundary_characterization (p q : Int) :
    p * p + q * q = 2 * (p * q) ↔ p = q := by
  have hexp := sub_sq_expand p q
  constructor
  · intro heq
    have hzero : (p - q) * (p - q) = 0 := by omega
    have hsub : p - q = 0 := (sq_eq_zero_iff (p - q)).mp hzero
    omega
  · intro heq
    subst heq
    omega

/-- Theorem 4: Reciprocal Difference Factorization.
    The numerator of the reciprocal gap `q / p - p / q = (q^2 - p^2) / (p * q)`
    factors as `(q - p) * (q + p)`. -/
theorem reciprocal_difference_factorization (p q : Int) :
    q * q - p * p = (q - p) * (q + p) := by
  rw [Int.sub_mul, Int.mul_add, Int.mul_add, Int.mul_comm p q]
  omega

/-- Theorem 5: Strict Positivity Across the Reciprocal Boundary.
    For `0 < p < q`, the reciprocal gap numerator `q^2 - p^2` is strictly positive. -/
theorem reciprocal_difference_pos (p q : Int) (hp : 0 < p) (hpq : p < q) :
    0 < q * q - p * p := by
  rw [reciprocal_difference_factorization]
  have h1 : 0 < q - p := by omega
  have h2 : 0 < q + p := by omega
  exact Int.mul_pos h1 h2

/-- Theorem 6: Reciprocal Sum-Difference Pythagorean Identity.
    Cleared-denominator form of `(x + 1/x)^2 = (x - 1/x)^2 + 4`:
    `(p^2 + q^2)^2 = (q^2 - p^2)^2 + (2 * p * q)^2`. -/
theorem reciprocal_sum_diff_pythagorean_identity (p q : Int) :
    (p * p + q * q) * (p * p + q * q) =
      (q * q - p * p) * (q * q - p * p) + (2 * (p * q)) * (2 * (p * q)) := by
  have hadd := add_sq_expand (p * p) (q * q)
  have hsub := sub_sq_expand (q * q) (p * p)
  have hcomm : (q * q) * (p * p) = (p * p) * (q * q) := Int.mul_comm (q * q) (p * p)
  have hprod := (reciprocal_product_identity p q).2
  have h2 : (2 * (p * q)) * (2 * (p * q)) = 4 * ((p * p) * (q * q)) := by
    calc
      (2 * (p * q)) * (2 * (p * q))
          = 2 * ((p * q) * (2 * (p * q))) := by rw [Int.mul_assoc]
      _ = 2 * (2 * ((p * q) * (p * q))) := by
            rw [← Int.mul_assoc (p * q) 2 (p * q), Int.mul_comm (p * q) 2, Int.mul_assoc]
      _ = (2 * 2) * ((p * q) * (p * q)) := by rw [← Int.mul_assoc]
      _ = 4 * ((p * p) * (q * q)) := by rw [hprod]; rfl
  rw [hadd, hsub, hcomm, h2]
  omega

/-- Theorem 7: Arithmetic-Harmonic Mean Bridge.
    Cleared-denominator form of `AM(p, q) ≥ HM(p, q)`:
    `(p + q)^2 - 4 * p * q = (p - q)^2 ≥ 0`. -/
theorem reciprocal_am_hm_bridge (p q : Int) :
    (p + q) * (p + q) - 4 * (p * q) = (p - q) * (p - q) ∧
    4 * (p * q) ≤ (p + q) * (p + q) := by
  have hadd := add_sq_expand p q
  have hsub := sub_sq_expand p q
  have hsq : 0 ≤ (p - q) * (p - q) := sq_nonneg (p - q)
  constructor
  · omega
  · omega

/-- Theorem 8: Symmetric-Antisymmetric Reciprocal Decomposition.
    The reciprocal sum `p^2 + q^2` and difference `q^2 - p^2` recover
    `2 * q^2` and `2 * p^2` by addition and subtraction. -/
theorem reciprocal_involution_decomposition (p q : Int) :
    (p * p + q * q) + (q * q - p * p) = 2 * (q * q) ∧
    (p * p + q * q) - (q * q - p * p) = 2 * (p * p) := by
  constructor <;> omega

/-- Theorem 9: P267 Master Synthesis (Reciprocal Boundary Theorem).
    Combines the product invariance, lower bound, exact boundary characterization,
    Pythagorean sum-difference identity, AM-HM bridge, and gap factorization. -/
theorem p267_master_synthesis (p q : Int) :
    (2 * (p * q) ≤ p * p + q * q) ∧
    (p * p + q * q = 2 * (p * q) ↔ p = q) ∧
    ((p * p + q * q) * (p * p + q * q) =
      (q * q - p * p) * (q * q - p * p) + (2 * (p * q)) * (2 * (p * q))) ∧
    (4 * (p * q) ≤ (p + q) * (p + q)) ∧
    (q * q - p * p = (q - p) * (q + p)) := by
  refine ⟨reciprocal_sum_lower_bound p q,
          reciprocal_boundary_characterization p q,
          reciprocal_sum_diff_pythagorean_identity p q,
          (reciprocal_am_hm_bridge p q).2,
          reciprocal_difference_factorization p q⟩

end PolymathBfn.P267
