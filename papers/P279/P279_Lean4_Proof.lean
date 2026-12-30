/-!
Paper ID: P279
Title: Harmonic Theory of Everything Quantized Gravity
Author: Robert Edward Grant (The Institute of Unified Mathematics)
Lean Version: 4.20.0 (core prelude only, zero external imports)

Formalizes the core algebraic, geometric, and quantum-curvature invariants of
the Harmonic Theory of Everything (HTOE):
  - Decimal conic station (sinh θ₀ = 3, cosh θ₀ = √10) and reciprocal closure in ℤ[√10]
  - Selected Razavy / double-sinh-Gordon scalar potential U(θ) and its 720 normalization
  - Real operator J (J² = -I), phase algebra, and norm/probability conservation
  - Reciprocal-coordinate Lorentz kinematics (r = e^θ)
  - Nonminimal gravitational coupling H(θ) = M²[1 + κ U(θ)] and cancellation domain
  - Curvature-dependent canonical scalar mass m_eff² = m² - κ M² R₀ / (2 f²)
  - Scalar one-loop heat-kernel curvature-squared coefficient and denominator 72
-/

namespace PolymathBfn.P279

/-! ### Helper Lemmas (Core Prelude) -/

private theorem int_sq_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -x := by omega
    have hsq : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    rw [← hsq]
    exact Int.mul_nonneg h' h'

/-! ### Part I: Decimal Conic Station and Reciprocal Closure in ℤ[√10] -/

/-- Quadratic integer `a + b√10` representing exact reciprocal coordinates at the decimal station. -/
structure Quad10 where
  a : Int
  b : Int
  deriving DecidableEq, Repr

def Quad10.one : Quad10 := ⟨1, 0⟩

def Quad10.add (x y : Quad10) : Quad10 :=
  ⟨x.a + y.a, x.b + y.b⟩

def Quad10.sub (x y : Quad10) : Quad10 :=
  ⟨x.a - y.a, x.b - y.b⟩

def Quad10.mul (x y : Quad10) : Quad10 :=
  ⟨x.a * y.a + 10 * (x.b * y.b), x.a * y.b + x.b * y.a⟩

/-- Positive reciprocal station coordinate `r₀ = e^{θ₀} = 3 + √10`. -/
def r0 : Quad10 := ⟨3, 1⟩

/-- Inverse reciprocal station coordinate `r₀⁻¹ = e^{-θ₀} = -3 + √10`. -/
def r0Inv : Quad10 := ⟨-3, 1⟩

/-- Theorem 1: Decimal station hyperbolic identities `cosh²θ₀ - sinh²θ₀ = 1` and
    double-angle identity `cosh(2θ₀) = 19`, `19² - (6√10)² = 1`. -/
theorem decimal_station_hyperbolic_identity :
    10 - 3 * 3 = 1 ∧ 2 * (3 * 3) + 1 = 19 ∧ 19 * 19 - 36 * 10 = 1 := by
  omega

/-- Theorem 2: Exact reciprocal closure of the decimal station in `ℤ[√10]`:
    `r₀ · r₀⁻¹ = 1` and `r₀⁻¹ · r₀ = 1`. -/
theorem quad10_reciprocal_closure :
    Quad10.mul r0 r0Inv = Quad10.one ∧ Quad10.mul r0Inv r0 = Quad10.one := by
  decide

/-- Theorem 3: Sum and difference of reciprocal station coordinates recover
    `2 cosh θ₀ = 2√10` and `2 sinh θ₀ = 6`. -/
theorem quad10_station_sum_diff :
    Quad10.add r0 r0Inv = ⟨0, 2⟩ ∧ Quad10.sub r0 r0Inv = ⟨6, 0⟩ := by
  decide

/-! ### Part II: Selected Scalar Potential U(θ) and Station Normalization -/

/-- Numerator of the selected scalar potential `U(θ) = (sinh²θ - 9)² / 720`. -/
def potentialNum (s : Int) : Int :=
  (s * s - 9) * (s * s - 9)

/-- Second-derivative numerator `720 · U''(θ)` as a function of `s² = sinh²θ` and `c² = cosh²θ`. -/
def potentialD2Num (s2 c2 : Int) : Int :=
  4 * c2 * (s2 - 9) + 4 * s2 * (s2 - 9) + 8 * s2 * c2

/-- Theorem 4: Razavy / double-sinh-Gordon identity
    `U(θ) = (sinh²θ - 9)² / 720 = (cosh 2θ - 19)² / 2880`. -/
theorem razavy_potential_identity (s2 : Int) :
    let c2 := 2 * s2 + 1
    4 * ((s2 - 9) * (s2 - 9)) = (c2 - 19) * (c2 - 19) ∧ 4 * 720 = 2880 := by
  dsimp
  constructor
  · have h : 2 * s2 + 1 - 19 = 2 * (s2 - 9) := by omega
    rw [h]
    calc
      4 * ((s2 - 9) * (s2 - 9))
          = (2 * 2) * ((s2 - 9) * (s2 - 9)) := rfl
      _   = 2 * (2 * ((s2 - 9) * (s2 - 9))) := by rw [Int.mul_assoc]
      _   = 2 * ((2 * (s2 - 9)) * (s2 - 9)) := by rw [Int.mul_assoc]
      _   = 2 * ((s2 - 9) * (2 * (s2 - 9))) := by rw [Int.mul_comm (2 * (s2 - 9)) (s2 - 9)]
      _   = (2 * (s2 - 9)) * (2 * (s2 - 9)) := by rw [Int.mul_assoc]
  · omega

/-- Theorem 5: The scalar potential vanishes at both reciprocal vacua `sinh θ = ±3`. -/
theorem potential_vanishes_at_reciprocal_vacua :
    potentialNum 3 = 0 ∧ potentialNum (-3) = 0 := by
  decide

/-- Theorem 6: The scalar potential numerator is globally nonnegative. -/
theorem potential_nonneg (s : Int) : 0 ≤ potentialNum s := by
  unfold potentialNum
  exact int_sq_nonneg (s * s - 9)

/-- Theorem 7: Station-based normalization fixes the denominator `720`:
    at `sinh²θ₀ = 9, cosh²θ₀ = 10`, `720 · U''(±θ₀) = 720`, so `U''(±θ₀) = 1`. -/
theorem potential_station_normalization_720 :
    potentialD2Num 9 10 = 720 := by
  decide

/-! ### Part III: Real Operator J, Phase Algebra, and Probability Conservation -/

/-- `2 × 2` integer matrix for the real-J operator algebra. -/
structure Mat2 where
  m11 : Int
  m12 : Int
  m21 : Int
  m22 : Int
  deriving DecidableEq, Repr

def mat2Id : Mat2 := ⟨1, 0, 0, 1⟩

def mat2J : Mat2 := ⟨0, -1, 1, 0⟩

def mat2Neg (A : Mat2) : Mat2 :=
  ⟨-A.m11, -A.m12, -A.m21, -A.m22⟩

def mat2Mul (A B : Mat2) : Mat2 :=
  ⟨A.m11 * B.m11 + A.m12 * B.m21,
   A.m11 * B.m12 + A.m12 * B.m22,
   A.m21 * B.m11 + A.m22 * B.m21,
   A.m21 * B.m12 + A.m22 * B.m22⟩

def mat2Det (A : Mat2) : Int :=
  A.m11 * A.m22 - A.m12 * A.m21

/-- Real-J phase element `a I + b J`. -/
def phaseMat (a b : Int) : Mat2 :=
  ⟨a, -b, b, a⟩

/-- Theorem 8: Fundamental real-operator identity `J² = -I`. -/
theorem real_J_square_neg_id :
    mat2Mul mat2J mat2J = mat2Neg mat2Id := by
  decide

/-- Theorem 9: Period-4 closure `J⁴ = I`. -/
theorem real_J_fourth_id :
    mat2Mul (mat2Mul mat2J mat2J) (mat2Mul mat2J mat2J) = mat2Id := by
  decide

/-- Theorem 10: Real-J phase algebra preserves norms / probabilities multiplicatively:
    `det((a₁I + b₁J)(a₂I + b₂J)) = det(a₁I + b₁J) · det(a₂I + b₂J)`. -/
theorem real_J_phase_norm_multiplicative (a1 b1 a2 b2 : Int) :
    mat2Det (mat2Mul (phaseMat a1 b1) (phaseMat a2 b2)) =
    mat2Det (phaseMat a1 b1) * mat2Det (phaseMat a2 b2) := by
  unfold mat2Det mat2Mul phaseMat
  dsimp
  have h0 : b1 * -b2 + a1 * a2 = a1 * a2 + -b1 * b2 := by
    rw [Int.mul_neg, Int.neg_mul, Int.add_comm]
  rw [h0]
  have h1 : (a1 * a2 + -b1 * b2) * (a1 * a2 + -b1 * b2) =
      (a1 * a1) * (a2 * a2) - 2 * (a1 * b1 * a2 * b2) + (b1 * b1) * (b2 * b2) := by
    have ha : a1 * a2 + -b1 * b2 = a1 * a2 - b1 * b2 := by
      rw [Int.neg_mul]; rfl
    rw [ha, Int.sub_mul, Int.mul_sub, Int.mul_sub]
    have t1 : (a1 * a2) * (a1 * a2) = (a1 * a1) * (a2 * a2) := by
      calc (a1 * a2) * (a1 * a2) = a1 * (a2 * (a1 * a2)) := by rw [Int.mul_assoc]
        _ = a1 * ((a2 * a1) * a2) := by rw [Int.mul_assoc]
        _ = a1 * ((a1 * a2) * a2) := by rw [Int.mul_comm a2 a1]
        _ = a1 * (a1 * (a2 * a2)) := by rw [Int.mul_assoc]
        _ = (a1 * a1) * (a2 * a2) := by rw [Int.mul_assoc]
    have t2 : (a1 * a2) * (b1 * b2) = a1 * b1 * a2 * b2 := by
      calc (a1 * a2) * (b1 * b2) = a1 * (a2 * (b1 * b2)) := by rw [Int.mul_assoc]
        _ = a1 * ((a2 * b1) * b2) := by rw [Int.mul_assoc]
        _ = a1 * ((b1 * a2) * b2) := by rw [Int.mul_comm a2 b1]
        _ = (a1 * (b1 * a2)) * b2 := by rw [← Int.mul_assoc]
        _ = ((a1 * b1) * a2) * b2 := by rw [← Int.mul_assoc]
    have t3 : (b1 * b2) * (a1 * a2) = a1 * b1 * a2 * b2 := by
      rw [Int.mul_comm (b1 * b2) (a1 * a2), t2]
    have t4 : (b1 * b2) * (b1 * b2) = (b1 * b1) * (b2 * b2) := by
      calc (b1 * b2) * (b1 * b2) = b1 * (b2 * (b1 * b2)) := by rw [Int.mul_assoc]
        _ = b1 * ((b2 * b1) * b2) := by rw [Int.mul_assoc]
        _ = b1 * ((b1 * b2) * b2) := by rw [Int.mul_comm b2 b1]
        _ = b1 * (b1 * (b2 * b2)) := by rw [Int.mul_assoc]
        _ = (b1 * b1) * (b2 * b2) := by rw [Int.mul_assoc]
    rw [t1, t2, t3, t4]
    omega
  have h2 : -(a1 * -b2 + -b1 * a2) * (b1 * a2 + a1 * b2) =
      (a1 * a1) * (b2 * b2) + 2 * (a1 * b1 * a2 * b2) + (b1 * b1) * (a2 * a2) := by
    have hb : -(a1 * -b2 + -b1 * a2) = a1 * b2 + b1 * a2 := by
      rw [Int.mul_neg, Int.neg_mul]
      omega
    have hc : b1 * a2 + a1 * b2 = a1 * b2 + b1 * a2 := Int.add_comm _ _
    rw [hb, hc, Int.add_mul, Int.mul_add, Int.mul_add]
    have t1 : (a1 * b2) * (a1 * b2) = (a1 * a1) * (b2 * b2) := by
      calc (a1 * b2) * (a1 * b2) = a1 * (b2 * (a1 * b2)) := by rw [Int.mul_assoc]
        _ = a1 * ((b2 * a1) * b2) := by rw [Int.mul_assoc]
        _ = a1 * ((a1 * b2) * b2) := by rw [Int.mul_comm b2 a1]
        _ = a1 * (a1 * (b2 * b2)) := by rw [Int.mul_assoc]
        _ = (a1 * a1) * (b2 * b2) := by rw [Int.mul_assoc]
    have t2 : (a1 * b2) * (b1 * a2) = a1 * b1 * a2 * b2 := by
      calc (a1 * b2) * (b1 * a2) = a1 * (b2 * (b1 * a2)) := by rw [Int.mul_assoc]
        _ = a1 * ((b1 * a2) * b2) := by rw [Int.mul_comm b2 (b1 * a2)]
        _ = (a1 * (b1 * a2)) * b2 := by rw [← Int.mul_assoc]
        _ = ((a1 * b1) * a2) * b2 := by rw [← Int.mul_assoc]
    have t3 : (b1 * a2) * (a1 * b2) = a1 * b1 * a2 * b2 := by
      rw [Int.mul_comm (b1 * a2) (a1 * b2), t2]
    have t4 : (b1 * a2) * (b1 * a2) = (b1 * b1) * (a2 * a2) := by
      calc (b1 * a2) * (b1 * a2) = b1 * (a2 * (b1 * a2)) := by rw [Int.mul_assoc]
        _ = b1 * ((a2 * b1) * a2) := by rw [Int.mul_assoc]
        _ = b1 * ((b1 * a2) * a2) := by rw [Int.mul_comm a2 b1]
        _ = b1 * (b1 * (a2 * a2)) := by rw [Int.mul_assoc]
        _ = (b1 * b1) * (a2 * a2) := by rw [Int.mul_assoc]
    rw [t1, t2, t3, t4]
    omega
  have h3 : (a1 * a1 - -b1 * b1) * (a2 * a2 - -b2 * b2) =
      (a1 * a1) * (a2 * a2) + (a1 * a1) * (b2 * b2) +
      (b1 * b1) * (a2 * a2) + (b1 * b1) * (b2 * b2) := by
    have p1 : a1 * a1 - -b1 * b1 = a1 * a1 + b1 * b1 := by
      rw [Int.neg_mul]; omega
    have p2 : a2 * a2 - -b2 * b2 = a2 * a2 + b2 * b2 := by
      rw [Int.neg_mul]; omega
    rw [p1, p2, Int.add_mul, Int.mul_add, Int.mul_add]
    omega
  have hsub : (a1 * a2 + -b1 * b2) * (a1 * a2 + -b1 * b2) -
      (a1 * -b2 + -b1 * a2) * (b1 * a2 + a1 * b2) =
      (a1 * a2 + -b1 * b2) * (a1 * a2 + -b1 * b2) +
      -(a1 * -b2 + -b1 * a2) * (b1 * a2 + a1 * b2) := by
    rw [Int.neg_mul (a1 * -b2 + -b1 * a2) (b1 * a2 + a1 * b2)]
    omega
  rw [hsub, h1, h2, h3]
  omega

/-! ### Part IV: Reciprocal Kinematics and Lorentz Invariance -/

/-- Theorem 11: Exact reciprocal-coordinate Lorentz identity
    `((r² + 1)² - (r² - 1)²) = 4 r²`, corresponding to `cosh²θ - sinh²θ = 1` for `r = e^θ`. -/
theorem reciprocal_lorentz_identity (r : Int) :
    (r * r + 1) * (r * r + 1) - (r * r - 1) * (r * r - 1) = 4 * (r * r) := by
  have h1 : (r * r + 1) * (r * r + 1) = (r * r) * (r * r) + (r * r) + (r * r) + 1 := by
    rw [Int.add_mul, Int.mul_add, Int.mul_add]
    omega
  have h2 : (r * r - 1) * (r * r - 1) = (r * r) * (r * r) - (r * r) - (r * r) + 1 := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]
    omega
  rw [h1, h2]
  omega

/-! ### Part V: Gravitational Coupling H(θ), Scalar Mass, and One-Loop Cancellation -/

/-- Cleared-denominator nonminimal gravitational coupling `720 · H(θ) = M² [720 + κ · (s² - 9)²]`. -/
def gravCouplingNum (M κ s : Int) : Int :=
  (M * M) * (720 + κ * potentialNum s)

/-- Cleared-denominator canonical scalar mass `2 f² m_eff² = 2 f² m² - κ M² R₀`. -/
def effScalarMassNum (f m2 κ M R0 : Int) : Int :=
  2 * (f * f) * m2 - κ * (M * M) * R0

/-- Cleared-denominator scalar one-loop `R²` coefficient `72 · (ξ - 1/6)² / 2 = (6ξ - 1)²`. -/
def heatKernelR2Num (xi6 : Int) : Int :=
  (xi6 - 1) * (xi6 - 1)

/-- Theorem 12: Positive gravitational coupling at both reciprocal vacua `sinh θ = ±3`:
    `720 · H(±θ₀) = 720 M² > 0` for `M > 0`. -/
theorem gravitational_coupling_positive_at_vacua (M κ : Int) (hM : 0 < M) :
    gravCouplingNum M κ 3 = 720 * (M * M) ∧
    gravCouplingNum M κ (-3) = 720 * (M * M) ∧
    0 < gravCouplingNum M κ 3 := by
  have hM2 : 0 < M * M := Int.mul_pos hM hM
  unfold gravCouplingNum potentialNum
  constructor
  · omega
  · constructor
    · omega
    · omega

/-- Theorem 13: Cancellation-branch positive-coupling domain:
    for `M > 0` and `κ < 0`, `H(θ) > 0` whenever `(-κ) · (sinh²θ - 9)² < 720`. -/
theorem gravitational_coupling_cancellation_domain (M κ s : Int)
    (hM : 0 < M) (hthresh : (-κ) * potentialNum s < 720) :
    0 < gravCouplingNum M κ s := by
  unfold gravCouplingNum
  have hM2 : 0 < M * M := Int.mul_pos hM hM
  have hneg : (-κ) * potentialNum s = -(κ * potentialNum s) := Int.neg_mul κ (potentialNum s)
  have hpos : 0 < 720 + κ * potentialNum s := by omega
  exact Int.mul_pos hM2 hpos

/-- Theorem 14: Curvature-dependent canonical scalar mass recovers the bare mass `m²`
    in flat vacuum (`R₀ = 0`) or minimal coupling (`κ = 0`). -/
theorem effective_scalar_mass_flat_and_minimal (f m2 κ M R0 : Int) :
    effScalarMassNum f m2 κ M 0 = 2 * (f * f) * m2 ∧
    effScalarMassNum f m2 0 M R0 = 2 * (f * f) * m2 := by
  unfold effScalarMassNum
  constructor <;> simp

/-- Theorem 15: Scalar one-loop curvature-squared coefficient:
    minimal coupling (`6ξ = 0`) yields numerator `1` (coefficient `1/72`),
    conformal cancellation (`6ξ = 1`) yields `0`, and `720 = 10 · 72`. -/
theorem one_loop_curvature_coeff_72 :
    heatKernelR2Num 0 = 1 ∧ heatKernelR2Num 1 = 0 ∧ 720 = 10 * 72 := by
  decide

/-! ### Part VI: Master Synthesis Capstone -/

/-- Theorem 16 (Master Synthesis): Unified conjunction of the HTOE decimal station,
    reciprocal closure in `ℤ[√10]`, Razavy potential normalization, real-`J` algebra,
    reciprocal Lorentz invariance, and scalar one-loop `1/72` cancellation structure. -/
theorem p279_master_synthesis :
    (10 - 3 * 3 = 1) ∧
    (Quad10.mul r0 r0Inv = Quad10.one) ∧
    (potentialNum 3 = 0 ∧ potentialNum (-3) = 0) ∧
    (potentialD2Num 9 10 = 720) ∧
    (mat2Mul mat2J mat2J = mat2Neg mat2Id) ∧
    (heatKernelR2Num 0 = 1 ∧ heatKernelR2Num 1 = 0 ∧ 720 = 10 * 72) := by
  refine ⟨by omega, ?_, potential_vanishes_at_reciprocal_vacua,
    potential_station_normalization_720, real_J_square_neg_id, one_loop_curvature_coeff_72⟩
  exact quad10_reciprocal_closure.1

end PolymathBfn.P279
