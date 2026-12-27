/-
  Paper ID: P275
  Title: A First-Principles Mathematical Framework Connecting Dimensionless Constants
         through Reciprocal Geometry and the Real Operator J
  Author: Robert Edward Grant (The Institute of Unified Mathematics)
  Lean Version: 4.20.0 (Standalone core prelude, zero external imports)
-/

namespace PolymathBfn.P275

/-! ## Section 1: Metallic Discriminants and Irrationality (Sections 2–3) -/

/-- The discriminant `D_n = n^2 + 4` of the metallic polynomial `X^2 - nX - 1`. -/
def metallicDisc (n : Nat) : Nat := n * n + 4

/-- Lemma 3.3: For every positive integer `n ≥ 1`, `D_n = n^2 + 4` is never a perfect square. -/
theorem discriminant_not_square (n : Nat) (hn : n ≥ 1) (k : Nat) :
    k * k ≠ metallicDisc n := by
  unfold metallicDisc
  intro h
  by_cases h1 : n = 1
  · subst h1
    by_cases hk : k ≤ 2
    · have hle : k * k ≤ 4 := by
        cases k with
        | zero => omega
        | succ k1 =>
          cases k1 with
          | zero => omega
          | succ k2 =>
            cases k2 with
            | zero => omega
            | succ _ => omega
      omega
    · have hge : k ≥ 3 := by omega
      have hsq : k * k ≥ 9 := by
        have ha : 3 * 3 ≤ k * 3 := Nat.mul_le_mul_right 3 hge
        have hb : k * 3 ≤ k * k := Nat.mul_le_mul_left k hge
        omega
      omega
  · have hn2 : n ≥ 2 := by omega
    by_cases hk : k ≤ n
    · have ha : k * k ≤ n * k := Nat.mul_le_mul_right k hk
      have hb : n * k ≤ n * n := Nat.mul_le_mul_left n hk
      omega
    · have hge : k ≥ n + 1 := by omega
      have ha : (n + 1) * (n + 1) ≤ k * (n + 1) := Nat.mul_le_mul_right (n + 1) hge
      have hb : k * (n + 1) ≤ k * k := Nat.mul_le_mul_left k hge
      have hexp : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add]
        omega
      omega

/-! ## Section 2: Quadratic and Reciprocal Identities in `Z[√D_n]` (Section 3) -/

/-- Exact element `a + b√D` in the quadratic ring `Z[√D]`. -/
structure QuadElem where
  a : Int
  b : Int
  deriving Repr, DecidableEq

def qAdd (x y : QuadElem) : QuadElem := ⟨x.a + y.a, x.b + y.b⟩
def qSub (x y : QuadElem) : QuadElem := ⟨x.a - y.a, x.b - y.b⟩
def qScale (c : Int) (x : QuadElem) : QuadElem := ⟨c * x.a, c * x.b⟩
def qMul (D : Int) (x y : QuadElem) : QuadElem :=
  ⟨x.a * y.a + D * (x.b * y.b), x.a * y.b + x.b * y.a⟩

/-- Lemma 3.1 (Quadratic identity): `2λ_n = n + √(n^2 + 4)` satisfies `(2λ_n)^2 - 2n(2λ_n) - 4 = 0`. -/
theorem metallic_quadratic_ring (n : Int) :
    let D := n * n + 4
    let twoLambda : QuadElem := ⟨n, 1⟩
    qSub (qSub (qMul D twoLambda twoLambda) (qScale (2 * n) twoLambda)) ⟨4, 0⟩ = ⟨0, 0⟩ := by
  simp only [qSub, qMul, qScale, Int.mul_one, Int.one_mul, Int.mul_assoc]
  congr 1 <;> omega

/-- Lemma 3.1 & Theorem 3.4 (Reciprocal identity): `(2λ_n)(2λ_n⁻¹) = 4` and `2λ_n - 2λ_n⁻¹ = 2n`. -/
theorem metallic_reciprocal_ring (n : Int) :
    let D := n * n + 4
    let twoLambda : QuadElem := ⟨n, 1⟩
    let twoInv : QuadElem := ⟨-n, 1⟩
    qMul D twoLambda twoInv = ⟨4, 0⟩ ∧ qSub twoLambda twoInv = ⟨2 * n, 0⟩ := by
  constructor
  · simp only [qMul, Int.mul_one, Int.one_mul, Int.mul_neg]
    congr 1 <;> omega
  · simp only [qSub]
    congr 1 <;> omega

/-- Section 4.1 (Unit constant uniqueness): For `T_c = h + √(h^2 + c)`, `T_c(T_c - 2h) = c`,
    so `T_c(T_c - 2h) = 1` holds if and only if `c = 1`. -/
theorem generalized_unit_injection (h c : Int) :
    let D := h * h + c
    let Tc : QuadElem := ⟨h, 1⟩
    qMul D Tc (qSub Tc ⟨2 * h, 0⟩) = ⟨c, 0⟩ ∧
      (qMul D Tc (qSub Tc ⟨2 * h, 0⟩) = ⟨1, 0⟩ ↔ c = 1) := by
  have hprod : qMul (h * h + c) ⟨h, 1⟩ (qSub ⟨h, 1⟩ ⟨2 * h, 0⟩) = ⟨c, 0⟩ := by
    simp only [qMul, qSub, Int.mul_one, Int.one_mul, Int.sub_zero]
    have hsub : h * (h - 2 * h) = -(h * h) := by
      have h1 : h - 2 * h = -h := by omega
      rw [h1, Int.mul_neg]
    rw [hsub]
    congr 1 <;> omega
  refine ⟨hprod, ?_⟩
  rw [hprod]
  constructor
  · intro heq
    cases heq
    rfl
  · intro hc
    subst hc
    rfl

/-! ## Section 3: The Infinite Consecutive-Closure Family (Section 4.2) -/

/-- Hypotenuse-square function `H(m) = m^2 + 1`. -/
def H (m : Int) : Int := m * m + 1

/-- Theorem 4.2: For every integer `m`, `H(m) H(m + 1) = H(m^2 + m + 1)`. -/
theorem consecutive_closure (m : Int) :
    H m * H (m + 1) = H (m * m + m + 1) := by
  unfold H
  have h1 : (m + 1) * (m + 1) = m * m + 2 * m + 1 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    omega
  rw [h1]
  have h2 : (m * m + 1) * (m * m + 2 * m + 1 + 1) =
      m * (m * (m * m)) + 2 * (m * (m * m)) + 3 * (m * m) + 2 * m + 2 := by
    simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one, Int.mul_assoc]
    have hcomm : m * (m * (2 * m)) = 2 * (m * (m * m)) := by
      rw [Int.mul_left_comm m 2 m, Int.mul_left_comm m 2 (m * m)]
    rw [hcomm]
    omega
  have h3 : (m * m + m + 1) * (m * m + m + 1) + 1 =
      m * (m * (m * m)) + 2 * (m * (m * m)) + 3 * (m * m) + 2 * m + 2 := by
    simp only [Int.add_mul, Int.mul_add, Int.one_mul, Int.mul_one, Int.mul_assoc]
    omega
  rw [h2, h3]

/-- First and second positive-integer closure instances: `H(1)H(2) = H(3) = 10` and `H(2)H(3) = H(7) = 50`. -/
theorem first_and_second_closure :
    H 1 * H 2 = H 3 ∧ H 3 = 10 ∧ H 2 * H 3 = H 7 ∧ H 7 = 50 ∧ H 3 * H 4 = H 13 ∧ H 13 = 170 := by
  decide

/-! ## Section 4: Golden Cube and Echo (Section 5) -/

/-- Proposition 5.1: With `2φ = 1 + √5` and `2λ_4 = 4 + 2√5` in `Z[√5]`,
    `(2φ)^3 = 4(2λ_4)` (i.e. `φ^3 = λ_4 = 2 + √5`) and `D_4 = 4 D_1`. -/
theorem golden_cube_echo :
    let twoPhi : QuadElem := ⟨1, 1⟩
    let twoLambda4 : QuadElem := ⟨4, 2⟩
    qMul 5 (qMul 5 twoPhi twoPhi) twoPhi = qScale 4 twoLambda4 ∧
      metallicDisc 4 = 4 * metallicDisc 1 := by
  decide

/-! ## Section 5: Hyperbolic Realization and Reciprocal Chart (Section 6) -/

/-- Theorem 6.1 & Definition 6.2: For any rational `u = p / q`, the reciprocal chart
    `Φ(u) = ((p^2 + q^2)/(2pq), (p^2 - q^2)/(2pq))` lies on the unit hyperbola `x^2 - y^2 = 1`. -/
theorem reciprocal_chart_hyperbola (p q : Int) :
    (p * p + q * q) * (p * p + q * q) - (p * p - q * q) * (p * p - q * q) =
      (2 * p * q) * (2 * p * q) := by
  have h1 : (p * p + q * q) * (p * p + q * q) =
      p * p * (p * p) + 2 * (p * p * (q * q)) + q * q * (q * q) := by
    have hcomm : q * q * (p * p) = p * p * (q * q) := Int.mul_comm (q * q) (p * p)
    rw [Int.add_mul, Int.mul_add, Int.mul_add, hcomm]
    omega
  have h2 : (p * p - q * q) * (p * p - q * q) =
      p * p * (p * p) - 2 * (p * p * (q * q)) + q * q * (q * q) := by
    have hcomm : q * q * (p * p) = p * p * (q * q) := Int.mul_comm (q * q) (p * p)
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, hcomm]
    omega
  have h3 : (2 * p * q) * (2 * p * q) = 4 * (p * p * (q * q)) := by
    calc (2 * p * q) * (2 * p * q)
        = 2 * (p * (q * (2 * (p * q)))) := by simp only [Int.mul_assoc]
      _ = 2 * (p * (2 * (q * (p * q)))) := by rw [Int.mul_left_comm q 2 (p * q)]
      _ = 2 * (2 * (p * (q * (p * q)))) := by rw [Int.mul_left_comm p 2 (q * (p * q))]
      _ = 4 * (p * (p * (q * q))) := by
          rw [Int.mul_left_comm q p q, ← Int.mul_assoc 2 2]
          rfl
      _ = 4 * (p * p * (q * q)) := by rw [Int.mul_assoc p p (q * q)]
  rw [h1, h2, h3]
  omega

/-- Hyperbola–semicircle reciprocal correspondence: `(x/d, y/d)` lies on `x^2 - y^2 = 1`
    if and only if its reciprocal image `(d/x, y/x)` lies on the unit circle `u^2 + v^2 = 1`. -/
theorem reciprocal_circle_correspondence (x y d : Int) :
    x * x - y * y = d * d ↔ d * d + y * y = x * x := by
  omega

/-! ## Section 6: The Real Operator `J_r` and Boost Generator `K_r` (Section 7.2) -/

/-- Exact `2 × 2` integer matrix. -/
structure Mat2 where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving Repr, DecidableEq

def matMul (M N : Mat2) : Mat2 :=
  ⟨M.a * N.a + M.b * N.c, M.a * N.b + M.b * N.d,
   M.c * N.a + M.d * N.c, M.c * N.b + M.d * N.d⟩

def matAdd (M N : Mat2) : Mat2 :=
  ⟨M.a + N.a, M.b + N.b, M.c + N.c, M.d + N.d⟩

def matScale (s : Int) (M : Mat2) : Mat2 :=
  ⟨s * M.a, s * M.b, s * M.c, s * M.d⟩

def matI : Mat2 := ⟨1, 0, 0, 1⟩

/-- Scaled reciprocal rotation generator `r J_r = [[0, r^2], [-1, 0]]`. -/
def scaledJ (r : Int) : Mat2 := ⟨0, r * r, -1, 0⟩

/-- Scaled reciprocal boost generator `r K_r = [[0, r^2], [1, 0]]`. -/
def scaledK (r : Int) : Mat2 := ⟨0, r * r, 1, 0⟩

/-- Theorem 7.3 (Operator squares): `(r J_r)^2 = -r^2 I` and `(r K_r)^2 = r^2 I`,
    representing `J_r^2 = -I` and `K_r^2 = I`. -/
theorem J_and_K_square (r : Int) :
    matMul (scaledJ r) (scaledJ r) = matScale (-(r * r)) matI ∧
    matMul (scaledK r) (scaledK r) = matScale (r * r) matI := by
  constructor <;>
    simp only [matMul, matScale, scaledJ, scaledK, matI,
               Int.zero_mul, Int.mul_zero, Int.mul_neg, Int.neg_mul,
               Int.mul_one, Int.one_mul, Int.zero_add, Int.add_zero, Int.neg_zero]

/-- Weighted quadratic form `r^2 Q_r(x, y) = x^2 + r^2 y^2`. -/
def weightedNorm (r x y : Int) : Int := x * x + (r * r) * (y * y)

/-- Theorem 7.3 (Invariant quadratic form): `Q_r(J_r(x, y)) = Q_r(x, y)` in cleared-denominator form. -/
theorem J_preserves_weighted_norm (r x y : Int) :
    weightedNorm r (r * r * y) (-x) = (r * r) * weightedNorm r x y := by
  unfold weightedNorm
  have h1 : (r * r * y) * (r * r * y) = (r * r) * ((r * r) * (y * y)) := by
    calc (r * r * y) * (r * r * y)
        = (r * r) * (y * ((r * r) * y)) := by simp only [Int.mul_assoc]
      _ = (r * r) * ((r * r) * (y * y)) := by rw [Int.mul_left_comm y (r * r) y]
  have h2 : (-x) * (-x) = x * x := by
    rw [Int.neg_mul_neg]
  rw [h1, h2, Int.mul_add]
  omega

/-- Scaled two-parameter real matrix algebra element `r(a I + b J_r)`. -/
def opAlg (r a b : Int) : Mat2 :=
  matAdd (matScale (a * r) matI) (matScale b (scaledJ r))

/-- Section 7.2 (Operator algebra multiplication):
    `(a I + b J_r)(c I + d J_r) = (ac - bd) I + (ad + bc) J_r` in scaled form. -/
theorem operator_multiplication (r a b c d : Int) :
    matMul (opAlg r a b) (opAlg r c d) =
      matScale r (opAlg r (a * c - b * d) (a * d + b * c)) := by
  simp only [matMul, matScale, matAdd, opAlg, scaledJ, matI,
             Int.mul_zero, Int.zero_mul, Int.mul_one, Int.one_mul,
             Int.zero_add, Int.add_zero, Int.mul_neg]
  congr 1
  · have h1 : a * r * (c * r) = a * c * (r * r) := by
      simp only [Int.mul_assoc]
      rw [Int.mul_left_comm r c r]
    have h2 : b * (r * r) * d = b * d * (r * r) := by
      rw [Int.mul_assoc, Int.mul_comm (r * r) d, ← Int.mul_assoc]
    have h3 : r * ((a * c - b * d) * r) = (a * c - b * d) * (r * r) := by
      rw [Int.mul_left_comm]
    rw [h1, h2, h3, Int.sub_mul]
    omega
  · have h1 : a * r * (d * (r * r)) = r * (a * d * (r * r)) := by
      simp only [Int.mul_assoc]
      rw [Int.mul_left_comm a r (d * (r * r))]
    have h2 : b * (r * r) * (c * r) = r * (b * c * (r * r)) := by
      rw [Int.mul_comm (b * (r * r)) (c * r), Int.mul_comm c r,
          Int.mul_assoc, Int.mul_left_comm c b (r * r), ← Int.mul_assoc b c (r * r)]
    rw [h1, h2, ← Int.mul_add, ← Int.add_mul]
  · rw [Int.neg_mul]
    have h1 : b * (c * r) = r * (b * c) := by
      rw [Int.mul_comm c r, ← Int.mul_assoc, Int.mul_comm b r, Int.mul_assoc]
    have h2 : a * r * d = r * (a * d) := by
      rw [Int.mul_comm a r, Int.mul_assoc]
    rw [h1, h2, Int.mul_add]
    omega
  · rw [Int.neg_mul]
    have h1 : a * r * (c * r) = a * c * (r * r) := by
      simp only [Int.mul_assoc]
      rw [Int.mul_left_comm r c r]
    have h2 : b * (d * (r * r)) = b * d * (r * r) := by
      rw [← Int.mul_assoc]
    have h3 : r * ((a * c - b * d) * r) = (a * c - b * d) * (r * r) := by
      rw [Int.mul_left_comm]
    rw [h1, h2, h3, Int.sub_mul]
    omega

/-! ## Section 7: The Sixth Metallic Station and the Alphahedron (Sections 8 & 13.7) -/

/-- Proposition 8.1: At `n = 6`, `D_6 = 40 = 4 · 10`, `(3 + √10)(√10 - 3) = 1`,
    hyperbolic station `(√10, 3)` satisfies `10 - 3^2 = 1`, and circular image `(1/√10, 3/√10)` satisfies `1^2 + 3^2 = 10`. -/
theorem sixth_metallic_station :
    metallicDisc 6 = 4 * 10 ∧
    qMul 10 ⟨3, 1⟩ ⟨-3, 1⟩ = ⟨1, 0⟩ ∧
    (10 : Int) - 3 * 3 = 1 ∧
    (1 : Int) * 1 + 3 * 3 = 10 := by
  decide

/-- Section 1.2 & Section 13.7: The Alphahedron point `(cosh(log 5), sinh(log 5)) = (13/5, 12/5)`
    lies on the unit hyperbola (`13^2 - 12^2 = 5^2`), and the first three metallic discriminants
    `(D_1, D_2, D_3) = (5, 8, 13)` match `(a, c - a, c)` for `(a, b, c) = (5, 12, 13)`. -/
theorem alphahedron_discriminants :
    let a : Nat := 5
    let b : Nat := 12
    let c : Nat := 13
    c * c - b * b = a * a ∧
    metallicDisc 1 = a ∧
    metallicDisc 2 = c - a ∧
    metallicDisc 3 = c ∧
    (5 * 5 + 1 * 1 = 2 * c) ∧
    (5 * 5 - 1 * 1 = 2 * b) := by
  decide

/-! ## Section 8: Master Synthesis Capstone Theorem -/

/-- Master Synthesis for P275: Combines the universal metallic discriminant non-squareness,
    the infinite consecutive-closure law `H(m)H(m+1) = H(m^2+m+1)`, the distinguished sixth
    station `H(1)H(2) = H(3) = 10`, the real operator laws `J_r^2 = -I` and `K_r^2 = I`,
    and the Alphahedron discriminant triangle `(D_1, D_2, D_3) = (5, 8, 13)`. -/
theorem p275_master_synthesis :
    (∀ n : Nat, n ≥ 1 → ∀ k : Nat, k * k ≠ metallicDisc n) ∧
    (∀ m : Int, H m * H (m + 1) = H (m * m + m + 1)) ∧
    (H 1 * H 2 = H 3 ∧ H 3 = 10) ∧
    (∀ r : Int, matMul (scaledJ r) (scaledJ r) = matScale (-(r * r)) matI ∧
                matMul (scaledK r) (scaledK r) = matScale (r * r) matI) ∧
    (metallicDisc 1 = 5 ∧ metallicDisc 2 = 8 ∧ metallicDisc 3 = 13 ∧
     13 * 13 - 12 * 12 = 5 * 5) := by
  refine ⟨discriminant_not_square, consecutive_closure, ?_, J_and_K_square, ?_⟩
  · exact ⟨by decide, by decide⟩
  · decide

end PolymathBfn.P275
