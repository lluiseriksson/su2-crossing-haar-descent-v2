import Init.Grind.Ring

/-!
# Su2CrossingDescent: Standalone Zero-Mathlib Lean 4.36.0 Formalization

Self-contained algebraic, Lie-theoretic, gauge-quotient, compensated-flow,
trace-skein, discrepancy, outer-vertex gauge, and polynomial S^3 Haar formalization
for ARR-2026-5V5K6T6DQT9J8SY6 (v2):
  "Self-Contained Haar and Differential Descent at an SU(2) Crossing:
   Gauge-Compensated Flows, the Exact C_q-C_DHK Obstruction, and a Four-Edge Ward Identity"

Author: Lluis Eriksson (Independent Researcher, Ostersund, Sweden)
Record: ARR-2026-5V5K6T6DQT9J8SY6 (v2)
License: MIT
-/

namespace Su2CrossingDescent

open Lean.Grind

-- ============================================================================
-- SECTION 1: COMPLEX NUMBERS, 2x2 MATRICES, AND SU(2) QUATERNION ISOMORPHISM
-- ============================================================================

section CoreAlgebra

variable {F : Type} [CommRing F]

/-- Complexification `F[i]` over a commutative ring `F`. -/
structure Cpx (F : Type) where
  re : F
  im : F
deriving DecidableEq

def Cpx.add (z w : Cpx F) : Cpx F := ⟨z.re + w.re, z.im + w.im⟩
def Cpx.sub (z w : Cpx F) : Cpx F := ⟨z.re - w.re, z.im - w.im⟩
def Cpx.neg (z : Cpx F) : Cpx F := ⟨-z.re, -z.im⟩
def Cpx.mul (z w : Cpx F) : Cpx F := ⟨z.re * w.re - z.im * w.im, z.re * w.im + z.im * w.re⟩
def Cpx.conj (z : Cpx F) : Cpx F := ⟨z.re, -z.im⟩
def Cpx.ofReal (x : F) : Cpx F := ⟨x, 0⟩

/-- 2x2 matrices over `Cpx F`. -/
structure Mat2C (F : Type) where
  a : Cpx F
  b : Cpx F
  c : Cpx F
  d : Cpx F
deriving DecidableEq

def Mat2C.mul (M N : Mat2C F) : Mat2C F :=
  ⟨Cpx.add (Cpx.mul M.a N.a) (Cpx.mul M.b N.c),
   Cpx.add (Cpx.mul M.a N.b) (Cpx.mul M.b N.d),
   Cpx.add (Cpx.mul M.c N.a) (Cpx.mul M.d N.c),
   Cpx.add (Cpx.mul M.c N.b) (Cpx.mul M.d N.d)⟩

def Mat2C.add (M N : Mat2C F) : Mat2C F :=
  ⟨Cpx.add M.a N.a, Cpx.add M.b N.b, Cpx.add M.c N.c, Cpx.add M.d N.d⟩

def Mat2C.adj (M : Mat2C F) : Mat2C F :=
  ⟨Cpx.conj M.a, Cpx.conj M.c, Cpx.conj M.b, Cpx.conj M.d⟩

def Mat2C.trace (M : Mat2C F) : Cpx F := Cpx.add M.a M.d

def Mat2C.det (M : Mat2C F) : Cpx F :=
  Cpx.sub (Cpx.mul M.a M.d) (Cpx.mul M.b M.c)

/-- Quaternion / SU(2) coordinate model `g(q) = q0 I + i (q1 sigma_1 + q2 sigma_2 + q3 sigma_3)`. -/
structure Quat (F : Type) where
  q0 : F
  q1 : F
  q2 : F
  q3 : F
deriving DecidableEq

def Quat.one : Quat F := ⟨1, 0, 0, 0⟩
def Quat.zero : Quat F := ⟨0, 0, 0, 0⟩
def Quat.neg (q : Quat F) : Quat F := ⟨-q.q0, -q.q1, -q.q2, -q.q3⟩
def Quat.add (p q : Quat F) : Quat F := ⟨p.q0 + q.q0, p.q1 + q.q1, p.q2 + q.q2, p.q3 + q.q3⟩
def Quat.sub (p q : Quat F) : Quat F := ⟨p.q0 - q.q0, p.q1 - q.q1, p.q2 - q.q2, p.q3 - q.q3⟩
def Quat.smul (c : F) (q : Quat F) : Quat F := ⟨c * q.q0, c * q.q1, c * q.q2, c * q.q3⟩
def Quat.conj (q : Quat F) : Quat F := ⟨q.q0, -q.q1, -q.q2, -q.q3⟩
def Quat.normSq (q : Quat F) : F := q.q0 * q.q0 + q.q1 * q.q1 + q.q2 * q.q2 + q.q3 * q.q3
def Quat.tr2 (q : Quat F) : F := q.q0

/-- Multiplication matching `g(p) * g(q)` in `M_2(C)` for `g(q) = q0 I + i (q1 s1 + q2 s2 + q3 s3)`. -/
def Quat.mul (p q : Quat F) : Quat F :=
  ⟨p.q0 * q.q0 - p.q1 * q.q1 - p.q2 * q.q2 - p.q3 * q.q3,
   p.q0 * q.q1 + p.q1 * q.q0 - p.q2 * q.q3 + p.q3 * q.q2,
   p.q0 * q.q2 + p.q2 * q.q0 - p.q3 * q.q1 + p.q1 * q.q3,
   p.q0 * q.q3 + p.q3 * q.q0 - p.q1 * q.q2 + p.q2 * q.q1⟩

/-- Explicit isomorphism `toMat2 : Quat F -> Mat2C F`. -/
def Quat.toMat2 (q : Quat F) : Mat2C F :=
  ⟨⟨q.q0, q.q3⟩, ⟨q.q2, q.q1⟩, ⟨-q.q2, q.q1⟩, ⟨q.q0, -q.q3⟩⟩

/-- Predicate `IsUnit q`: `q ∈ SU(2)` iff `normSq q = 1`. -/
def IsUnit (q : Quat F) : Prop := q.normSq = 1

/-- Theorem 1: `toMat2` is an exact algebra homomorphism preserving multiplication, adjoint, determinant, and trace. -/
theorem quat_toMat2_hom (p q : Quat F) :
    (Quat.mul p q).toMat2 = Mat2C.mul p.toMat2 q.toMat2 ∧
    p.conj.toMat2 = Mat2C.adj p.toMat2 ∧
    p.toMat2.det = Cpx.ofReal p.normSq ∧
    p.toMat2.trace = Cpx.ofReal (p.tr2 + p.tr2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases p; cases q
    simp [Quat.mul, Quat.toMat2, Mat2C.mul, Cpx.add, Cpx.mul]
    grind
  · cases p
    simp [Quat.conj, Quat.toMat2, Mat2C.adj, Cpx.conj]
    grind
  · cases p
    simp [Quat.toMat2, Mat2C.det, Cpx.sub, Cpx.mul, Cpx.ofReal, Quat.normSq]
    grind
  · cases p
    simp [Quat.toMat2, Mat2C.trace, Cpx.add, Cpx.ofReal, Quat.tr2]
    grind

/-- Theorem 2: Associativity, unit laws, anti-involution, and multiplicative norm on `Quat F`. -/
theorem quat_ring_laws (p q r : Quat F) :
    Quat.mul (Quat.mul p q) r = Quat.mul p (Quat.mul q r) ∧
    Quat.mul Quat.one p = p ∧
    Quat.mul p Quat.one = p ∧
    (Quat.mul p q).conj = Quat.mul q.conj p.conj ∧
    (Quat.mul p q).normSq = p.normSq * q.normSq := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> (cases p; cases q; cases r <;>
    simp [Quat.mul, Quat.one, Quat.conj, Quat.normSq] <;> grind)

/-- Theorem 3: Unit quaternions form a group: `q * conj q = 1 = conj q * q`, closed under `mul` and `conj`. -/
theorem su2_group_laws {p q : Quat F} (hp : IsUnit p) (hq : IsUnit q) :
    Quat.mul p p.conj = Quat.one ∧
    Quat.mul p.conj p = Quat.one ∧
    IsUnit (Quat.mul p q) ∧
    IsUnit p.conj := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases p; simp [IsUnit, Quat.normSq] at hp; simp [Quat.mul, Quat.conj, Quat.one]; grind
  · cases p; simp [IsUnit, Quat.normSq] at hp; simp [Quat.mul, Quat.conj, Quat.one]; grind
  · have h := (quat_ring_laws p q p).2.2.2.2
    simp [IsUnit] at hp hq ⊢; grind
  · cases p; simp [IsUnit, Quat.normSq, Quat.conj] at hp ⊢; grind

/-- Theorem 4: Trace cyclicity, inversion invariance, Cayley-Hamilton, and SU(2) trace-product identity. -/
theorem su2_trace_and_cayley_hamilton (p q : Quat F) :
    (Quat.mul p q).tr2 = (Quat.mul q p).tr2 ∧
    p.conj.tr2 = p.tr2 ∧
    Quat.add p p.conj = Quat.smul (p.tr2 + p.tr2) Quat.one ∧
    (Quat.mul p q).tr2 + (Quat.mul p q.conj).tr2 = 2 * p.tr2 * q.tr2 := by
  cases p; cases q
  simp [Quat.mul, Quat.conj, Quat.tr2, Quat.add, Quat.smul, Quat.one]
  grind

end CoreAlgebra

-- ============================================================================
-- SECTION 2: EXPLICIT PAULI BASIS X_k = (i/2) sigma_k, LIE BRACKETS, FIERZ LAW
-- ============================================================================

section PauliFierz

variable {F : Type} [Field F] [IsCharP F 0]

def half : F := (2 : F)⁻¹
def quarter : F := (4 : F)⁻¹

/-- Anti-Hermitian Pauli basis `X_k = (i/2) sigma_k` represented in `Quat F`. -/
def pauliX1 : Quat F := ⟨0, half, 0, 0⟩
def pauliX2 : Quat F := ⟨0, 0, half, 0⟩
def pauliX3 : Quat F := ⟨0, 0, 0, half⟩

def Quat.comm (A B : Quat F) : Quat F := Quat.sub (Quat.mul A B) (Quat.mul B A)

/-- Theorem 5: Exact Pauli normalization `X_k^2 = -(1/4) I`, `tr_2(X_j X_k) = -(1/4) delta_{jk}`, and anti-Hermiticity. -/
theorem pauli_normalization_and_orthogonality :
    Quat.mul (pauliX1 (F := F)) pauliX1 = Quat.smul (-quarter) Quat.one ∧
    Quat.mul (pauliX2 (F := F)) pauliX2 = Quat.smul (-quarter) Quat.one ∧
    Quat.mul (pauliX3 (F := F)) pauliX3 = Quat.smul (-quarter) Quat.one ∧
    (Quat.mul (pauliX1 (F := F)) pauliX2).tr2 = 0 ∧
    (Quat.mul (pauliX2 (F := F)) pauliX3).tr2 = 0 ∧
    (Quat.mul (pauliX3 (F := F)) pauliX1).tr2 = 0 ∧
    (pauliX1 (F := F)).conj = Quat.neg pauliX1 ∧
    (pauliX2 (F := F)).conj = Quat.neg pauliX2 ∧
    (pauliX3 (F := F)).conj = Quat.neg pauliX3 := by
  simp [pauliX1, pauliX2, pauliX3, Quat.mul, Quat.smul, Quat.one, Quat.tr2, Quat.conj, Quat.neg, half, quarter]
  grind

/-- Theorem 6: Exact Lie brackets `[X_1, X_2] = -X_3`, `[X_2, X_3] = -X_1`, `[X_3, X_1] = -X_2`. -/
theorem pauli_lie_brackets :
    Quat.comm (pauliX1 (F := F)) pauliX2 = Quat.neg pauliX3 ∧
    Quat.comm (pauliX2 (F := F)) pauliX3 = Quat.neg pauliX1 ∧
    Quat.comm (pauliX3 (F := F)) pauliX1 = Quat.neg pauliX2 := by
  simp [Quat.comm, Quat.sub, Quat.mul, Quat.neg, pauliX1, pauliX2, pauliX3, half]
  grind

/-- Scaled Pauli contraction `sum_{k=1}^3 tr_2(U (lam X_k) V (lam X_k))`. -/
def pauliContractionScaled (lam : F) (U V : Quat F) : F :=
  let s1 := Quat.smul lam (pauliX1 (F := F))
  let s2 := Quat.smul lam (pauliX2 (F := F))
  let s3 := Quat.smul lam (pauliX3 (F := F))
  (Quat.mul (Quat.mul U s1) (Quat.mul V s1)).tr2 +
  (Quat.mul (Quat.mul U s2) (Quat.mul V s2)).tr2 +
  (Quat.mul (Quat.mul U s3) (Quat.mul V s3)).tr2

/-- Theorem 7: Universal scaled SU(2) Fierz trace-skein and factorized identities for any `lam : F`. -/
theorem su2_fierz_scaled (lam : F) (U V : Quat F) :
    pauliContractionScaled lam U V =
      lam * lam * (-quarter * (Quat.mul U V).tr2 - half * (Quat.mul U V.conj).tr2) ∧
    pauliContractionScaled lam U V =
      lam * lam * (quarter * (Quat.mul U V).tr2 - U.tr2 * V.tr2) := by
  cases U; cases V
  simp [pauliContractionScaled, Quat.smul, Quat.mul, Quat.tr2, Quat.conj,
        pauliX1, pauliX2, pauliX3, half, quarter]
  grind

/-- Theorem 8: Specialization at `lam = 1` (`X_k = (i/2) sigma_k`) gives exact constants `(-1/4, -1/2)`; at `lam = 2` (`i sigma_k`) gives `(-1, -2)`. -/
theorem su2_fierz_normalizations (U V : Quat F) :
    pauliContractionScaled (1 : F) U V =
      -quarter * (Quat.mul U V).tr2 - half * (Quat.mul U V.conj).tr2 ∧
    pauliContractionScaled (2 : F) U V =
      -(Quat.mul U V).tr2 - 2 * (Quat.mul U V.conj).tr2 := by
  have h1 := (su2_fierz_scaled (1 : F) U V).1
  have h2 := (su2_fierz_scaled (2 : F) U V).1
  refine ⟨?_, ?_⟩
  · rw [h1]; grind
  · rw [h2]; simp [half, quarter]; grind

end PauliFierz

-- ============================================================================
-- SECTION 3: FOUR-EDGE CROSSING CHART, THREE-TIER GAUGE QUOTIENT, AND FLOWS
-- ============================================================================

section CrossingChart

variable {F : Type} [CommRing F]

/-- Four-edge crossing configuration `a = (a1, a2, a3, a4) ∈ SU(2)^4`. -/
structure FourEdge (F : Type) where
  a1 : Quat F
  a2 : Quat F
  a3 : Quat F
  a4 : Quat F
deriving DecidableEq

def FourEdge.IsSU2 (a : FourEdge F) : Prop :=
  IsUnit a.a1 ∧ IsUnit a.a2 ∧ IsUnit a.a3 ∧ IsUnit a.a4

/-- Full gauge-fixing chart `Psi(a) = (v0, v1, h, a3) = (a2 a4^{-1}, a1 a3^{-1}, a4 a3^{-1}, a3)`. -/
structure ChartCoords (F : Type) where
  v0 : Quat F
  v1 : Quat F
  h  : Quat F
  a3 : Quat F
deriving DecidableEq

def ChartCoords.IsSU2 (c : ChartCoords F) : Prop :=
  IsUnit c.v0 ∧ IsUnit c.v1 ∧ IsUnit c.h ∧ IsUnit c.a3

def psiChart (a : FourEdge F) : ChartCoords F :=
  ⟨Quat.mul a.a2 a.a4.conj, Quat.mul a.a1 a.a3.conj, Quat.mul a.a4 a.a3.conj, a.a3⟩

def psiInv (c : ChartCoords F) : FourEdge F :=
  ⟨Quat.mul c.v1 c.a3, Quat.mul (Quat.mul c.v0 c.h) c.a3, c.a3, Quat.mul c.h c.a3⟩

/-- Physical 1-vertex gauge quotient `pi_phys(a) = (v0, v1, h) ∈ SU(2)^3`. -/
def piPhys (a : FourEdge F) : Quat F × Quat F × Quat F :=
  (Quat.mul a.a2 a.a4.conj, Quat.mul a.a1 a.a3.conj, Quat.mul a.a4 a.a3.conj)

/-- Extended 2-parameter gauge quotient `r(a) = (v0, v1) = (a2 a4^{-1}, a1 a3^{-1}) ∈ SU(2)^2`. -/
def rQuot (a : FourEdge F) : Quat F × Quat F :=
  (Quat.mul a.a2 a.a4.conj, Quat.mul a.a1 a.a3.conj)

/-- Physical 1-vertex gauge action `a_i |-> a_i g`. -/
def physGaugeAct (g : Quat F) (a : FourEdge F) : FourEdge F :=
  ⟨Quat.mul a.a1 g, Quat.mul a.a2 g, Quat.mul a.a3 g, Quat.mul a.a4 g⟩

/-- Extended 2-parameter gauge action `(a1, a2, a3, a4) |-> (a1 g1, a2 g0, a3 g1, a4 g0)`. -/
def extGaugeAct (g0 g1 : Quat F) (a : FourEdge F) : FourEdge F :=
  ⟨Quat.mul a.a1 g1, Quat.mul a.a2 g0, Quat.mul a.a3 g1, Quat.mul a.a4 g0⟩

private theorem mul_cancel_right_unit {x y g : Quat F} (hg : IsUnit g) :
    Quat.mul (Quat.mul x g) (Quat.mul y g).conj = Quat.mul x y.conj := by
  have h2 := (quat_ring_laws y g y).2.2.2.1
  rw [h2]
  rw [(quat_ring_laws x g (Quat.mul g.conj y.conj)).1]
  rw [← (quat_ring_laws g g.conj y.conj).1]
  rw [(su2_group_laws hg hg).1]
  rw [(quat_ring_laws y.conj y.conj y.conj).2.1]

private theorem mul_conj_cancel_right {x y : Quat F} (hy : IsUnit y) :
    Quat.mul (Quat.mul x y.conj) y = x := by
  rw [(quat_ring_laws x y.conj y).1]
  rw [(su2_group_laws hy hy).2.1]
  exact (quat_ring_laws x x x).2.2.1

private theorem mul_mul_conj_cancel_right {x y : Quat F} (hy : IsUnit y) :
    Quat.mul (Quat.mul x y) y.conj = x := by
  rw [(quat_ring_laws x y y.conj).1]
  rw [(su2_group_laws hy hy).1]
  exact (quat_ring_laws x x x).2.2.1

private theorem conj_mul_cancel_left {x y : Quat F} (hy : IsUnit y) :
    Quat.mul y.conj (Quat.mul y x) = x := by
  rw [← (quat_ring_laws y.conj y x).1]
  rw [(su2_group_laws hy hy).2.1]
  exact (quat_ring_laws x x x).2.1

/-- Theorem 9: Exact bijection of the three-tier gauge chart `Psi : SU(2)^4 <-> SU(2)^4`. -/
theorem psiChart_bijection (a : FourEdge F) (c : ChartCoords F)
    (ha : a.IsSU2) (hc : c.IsSU2) :
    psiInv (psiChart a) = a ∧
    psiChart (psiInv c) = c ∧
    (psiChart a).IsSU2 ∧
    (psiInv c).IsSU2 := by
  rcases ha with ⟨ha1, ha2, ha3, ha4⟩
  rcases hc with ⟨hv0, hv1, hh, hc3⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · cases a with | mk a1 a2 a3 a4 =>
    simp only [psiInv, psiChart]
    have e1 : Quat.mul (Quat.mul a1 a3.conj) a3 = a1 := mul_conj_cancel_right ha3
    have e2 : Quat.mul (Quat.mul (Quat.mul a2 a4.conj) (Quat.mul a4 a3.conj)) a3 = a2 := by
      rw [(quat_ring_laws (Quat.mul a2 a4.conj) (Quat.mul a4 a3.conj) a3).1]
      rw [mul_conj_cancel_right ha3]
      exact mul_conj_cancel_right ha4
    have e4 : Quat.mul (Quat.mul a4 a3.conj) a3 = a4 := mul_conj_cancel_right ha3
    rw [e1, e2, e4]
  · cases c with | mk v0 v1 h a3 =>
    simp only [psiChart, psiInv]
    have e0 : Quat.mul (Quat.mul (Quat.mul v0 h) a3) (Quat.mul h a3).conj = v0 := by
      rw [mul_cancel_right_unit hc3]
      exact mul_mul_conj_cancel_right hh
    have e1 : Quat.mul (Quat.mul v1 a3) a3.conj = v1 := by
      rw [(quat_ring_laws v1 a3 a3.conj).1, (su2_group_laws hc3 hc3).1]
      exact (quat_ring_laws v1 v1 v1).2.2.1
    have e2 : Quat.mul (Quat.mul h a3) a3.conj = h := by
      rw [(quat_ring_laws h a3 a3.conj).1, (su2_group_laws hc3 hc3).1]
      exact (quat_ring_laws h h h).2.2.1
    rw [e0, e1, e2]
  · exact ⟨(su2_group_laws ha2 (su2_group_laws ha4 ha4).2.2.2).2.2.1,
           (su2_group_laws ha1 (su2_group_laws ha3 ha3).2.2.2).2.2.1,
           (su2_group_laws ha4 (su2_group_laws ha3 ha3).2.2.2).2.2.1,
           ha3⟩
  · exact ⟨(su2_group_laws hv1 hc3).2.2.1,
           (su2_group_laws (su2_group_laws hv0 hh).2.2.1 hc3).2.2.1,
           hc3,
           (su2_group_laws hh hc3).2.2.1⟩

/-- Theorem 10: Three-tier factorization `r = pr12 o pi_phys` and exact gauge-invariance hierarchy (`G_phys` vs `G_ext`). -/
theorem three_tier_gauge_hierarchy (a : FourEdge F) (g g0 g1 : Quat F)
    (hg : IsUnit g) (hg0 : IsUnit g0) (hg1 : IsUnit g1) :
    rQuot a = ((piPhys a).1, (piPhys a).2.1) ∧
    piPhys (physGaugeAct g a) = piPhys a ∧
    rQuot (extGaugeAct g0 g1 a) = rQuot a ∧
    (piPhys (extGaugeAct g0 g1 a)).2.2 = Quat.mul (Quat.mul a.a4 g0) (Quat.mul a.a3 g1).conj := by
  refine ⟨rfl, ?_, ?_, rfl⟩
  · simp only [piPhys, physGaugeAct, mul_cancel_right_unit hg]
  · simp only [rQuot, extGaugeAct, mul_cancel_right_unit hg0, mul_cancel_right_unit hg1]

/-- Crossing Wilson word `W_4^{alpha,beta}(a) = tr_2(a3^{-1} beta a2 a4^{-1} alpha a1)` and quotient word `W_2^{beta,alpha}(v0, v1) = tr_2(beta v0 alpha v1)`. -/
def W4 (alpha beta : Quat F) (a : FourEdge F) : F :=
  (Quat.mul (Quat.mul (Quat.mul a.a3.conj beta) (Quat.mul a.a2 a.a4.conj)) (Quat.mul alpha a.a1)).tr2

def W2 (beta alpha : Quat F) (v0 v1 : Quat F) : F :=
  (Quat.mul (Quat.mul beta v0) (Quat.mul alpha v1)).tr2

/-- Theorem 11: Exact crossing Wilson word descent `W_4^{alpha,beta}(a) = W_2^{beta,alpha}(r(a))`. -/
theorem wilson_word_descent (alpha beta : Quat F) (a : FourEdge F) :
    W4 alpha beta a = W2 beta alpha (rQuot a).1 (rQuot a).2 := by
  simp only [W4, W2, rQuot]
  have hcyc := (su2_trace_and_cayley_hamilton a.a3.conj
    (Quat.mul (Quat.mul beta (Quat.mul a.a2 a.a4.conj)) (Quat.mul alpha a.a1))).1
  have hassoc1 :
      Quat.mul (Quat.mul (Quat.mul a.a3.conj beta) (Quat.mul a.a2 a.a4.conj)) (Quat.mul alpha a.a1) =
      Quat.mul a.a3.conj (Quat.mul (Quat.mul beta (Quat.mul a.a2 a.a4.conj)) (Quat.mul alpha a.a1)) := by
    rw [(quat_ring_laws a.a3.conj beta (Quat.mul a.a2 a.a4.conj)).1]
    rw [(quat_ring_laws a.a3.conj (Quat.mul beta (Quat.mul a.a2 a.a4.conj)) (Quat.mul alpha a.a1)).1]
  rw [hassoc1, hcyc]
  have hassoc2 :
      Quat.mul (Quat.mul (Quat.mul beta (Quat.mul a.a2 a.a4.conj)) (Quat.mul alpha a.a1)) a.a3.conj =
      Quat.mul (Quat.mul beta (Quat.mul a.a2 a.a4.conj)) (Quat.mul alpha (Quat.mul a.a1 a.a3.conj)) := by
    rw [(quat_ring_laws (Quat.mul beta (Quat.mul a.a2 a.a4.conj)) (Quat.mul alpha a.a1) a.a3.conj).1]
    rw [(quat_ring_laws alpha a.a1 a.a3.conj).1]
  rw [hassoc2]

/-- Gauge-compensated four-edge flows `T_0^gamma` and `T_1^eta` on `SU(2)^4`. -/
def flowT0 (gam : Quat F) (a : FourEdge F) : FourEdge F :=
  ⟨a.a1, Quat.mul a.a2 (Quat.mul (Quat.mul a.a4.conj gam) a.a4), a.a3, a.a4⟩

def flowT1 (eta : Quat F) (a : FourEdge F) : FourEdge F :=
  ⟨Quat.mul a.a1 (Quat.mul (Quat.mul a.a3.conj eta) a.a3), a.a2, a.a3, a.a4⟩

/-- Theorem 12: Exact intertwining `r(T_0^gam a) = R_0^gam(r a)` and `r(T_1^eta a) = R_1^eta(r a)`. -/
theorem compensated_flow_intertwining (a : FourEdge F) (gam eta : Quat F) (ha : a.IsSU2) :
    rQuot (flowT0 gam a) = (Quat.mul (rQuot a).1 gam, (rQuot a).2) ∧
    rQuot (flowT1 eta a) = ((rQuot a).1, Quat.mul (rQuot a).2 eta) := by
  rcases ha with ⟨_, _, ha3, ha4⟩
  refine ⟨?_, ?_⟩
  · simp only [rQuot, flowT0]
    congr 1
    rw [(quat_ring_laws a.a2 (Quat.mul (Quat.mul a.a4.conj gam) a.a4) a.a4.conj).1]
    rw [(quat_ring_laws (Quat.mul a.a4.conj gam) a.a4 a.a4.conj).1]
    rw [(su2_group_laws ha4 ha4).1]
    rw [(quat_ring_laws (Quat.mul a.a4.conj gam) gam gam).2.2.1]
    rw [← (quat_ring_laws a.a2 a.a4.conj gam).1]
  · simp only [rQuot, flowT1]
    congr 1
    rw [(quat_ring_laws a.a1 (Quat.mul (Quat.mul a.a3.conj eta) a.a3) a.a3.conj).1]
    rw [(quat_ring_laws (Quat.mul a.a3.conj eta) a.a3 a.a3.conj).1]
    rw [(su2_group_laws ha3 ha3).1]
    rw [(quat_ring_laws (Quat.mul a.a3.conj eta) eta eta).2.2.1]
    rw [← (quat_ring_laws a.a1 a.a3.conj eta).1]

/-- Theorem 13: Exact commutation `T_0^gam o T_1^eta = T_1^eta o T_0^gam` and one-parameter group composition laws on all of `SU(2)^4`. -/
theorem compensated_flow_commutation_and_group_law (a : FourEdge F) (g1 g2 : Quat F) (ha : a.IsSU2) :
    flowT0 g1 (flowT1 g2 a) = flowT1 g2 (flowT0 g1 a) ∧
    flowT0 g2 (flowT0 g1 a) = flowT0 (Quat.mul g1 g2) a ∧
    flowT1 g2 (flowT1 g1 a) = flowT1 (Quat.mul g1 g2) a ∧
    flowT0 Quat.one a = a ∧
    flowT1 Quat.one a = a := by
  rcases ha with ⟨_, _, ha3, ha4⟩
  refine ⟨rfl, ?_, ?_, ?_, ?_⟩
  · simp only [flowT0]
    congr 1
    rw [(quat_ring_laws a.a2 (Quat.mul (Quat.mul a.a4.conj g1) a.a4) (Quat.mul (Quat.mul a.a4.conj g2) a.a4)).1]
    congr 1
    rw [(quat_ring_laws (Quat.mul a.a4.conj g1) a.a4 (Quat.mul (Quat.mul a.a4.conj g2) a.a4)).1]
    rw [← (quat_ring_laws a.a4 (Quat.mul a.a4.conj g2) a.a4).1]
    rw [← (quat_ring_laws a.a4 a.a4.conj g2).1]
    rw [(su2_group_laws ha4 ha4).1]
    rw [(quat_ring_laws g2 g2 g2).2.1]
    rw [← (quat_ring_laws (Quat.mul a.a4.conj g1) g2 a.a4).1]
    rw [(quat_ring_laws a.a4.conj g1 g2).1]
  · simp only [flowT1]
    congr 1
    rw [(quat_ring_laws a.a1 (Quat.mul (Quat.mul a.a3.conj g1) a.a3) (Quat.mul (Quat.mul a.a3.conj g2) a.a3)).1]
    congr 1
    rw [(quat_ring_laws (Quat.mul a.a3.conj g1) a.a3 (Quat.mul (Quat.mul a.a3.conj g2) a.a3)).1]
    rw [← (quat_ring_laws a.a3 (Quat.mul a.a3.conj g2) a.a3).1]
    rw [← (quat_ring_laws a.a3 a.a3.conj g2).1]
    rw [(su2_group_laws ha3 ha3).1]
    rw [(quat_ring_laws g2 g2 g2).2.1]
    rw [← (quat_ring_laws (Quat.mul a.a3.conj g1) g2 a.a3).1]
    rw [(quat_ring_laws a.a3.conj g1 g2).1]
  · simp only [flowT0]
    congr 1
    rw [(quat_ring_laws a.a4.conj a.a4.conj a.a4.conj).2.2.1]
    rw [(su2_group_laws ha4 ha4).2.1]
    exact (quat_ring_laws a.a2 a.a2 a.a2).2.2.1
  · simp only [flowT1]
    congr 1
    rw [(quat_ring_laws a.a3.conj a.a3.conj a.a3.conj).2.2.1]
    rw [(su2_group_laws ha3 ha3).2.1]
    exact (quat_ring_laws a.a1 a.a1 a.a1).2.2.1

/-- Theorem 14: Exact preservation of `SU(2)^4` membership by `flowT0` and `flowT1`. -/
theorem compensated_flow_preserves_su2 (a : FourEdge F) (g : Quat F)
    (ha : a.IsSU2) (hg : IsUnit g) :
    (flowT0 g a).IsSU2 ∧ (flowT1 g a).IsSU2 := by
  rcases ha with ⟨ha1, ha2, ha3, ha4⟩
  have hconj4 : IsUnit (Quat.mul (Quat.mul a.a4.conj g) a.a4) :=
    (su2_group_laws (su2_group_laws (su2_group_laws ha4 ha4).2.2.2 hg).2.2.1 ha4).2.2.1
  have hconj3 : IsUnit (Quat.mul (Quat.mul a.a3.conj g) a.a3) :=
    (su2_group_laws (su2_group_laws (su2_group_laws ha3 ha3).2.2.2 hg).2.2.1 ha3).2.2.1
  exact ⟨⟨ha1, (su2_group_laws ha2 hconj4).2.2.1, ha3, ha4⟩,
         ⟨(su2_group_laws ha1 hconj3).2.2.1, ha2, ha3, ha4⟩⟩

end CrossingChart

-- ============================================================================
-- SECTION 4: DIFFERENTIAL DESCENT (DUAL-NUMBER JET CALCULUS) & COUNTEREXAMPLE W4
-- ============================================================================

section DifferentialDescent

variable {F : Type} [CommRing F]

/-- Left-invariant first and mixed algebraic derivatives of `W_2` and four-edge `W_4` along tangents `A, B`. -/
def D2_0 (A beta alpha v0 v1 : Quat F) : F :=
  (Quat.mul (Quat.mul beta (Quat.mul v0 A)) (Quat.mul alpha v1)).tr2

def D2_10 (B A beta alpha v0 v1 : Quat F) : F :=
  (Quat.mul (Quat.mul beta (Quat.mul v0 A)) (Quat.mul alpha (Quat.mul v1 B))).tr2

/-- Direct four-edge compensated first derivative of `W_4` at `t=0` along `flowT0 (1 + t A)`. -/
def D4_0 (A alpha beta : Quat F) (a : FourEdge F) : F :=
  (Quat.mul (Quat.mul (Quat.mul a.a3.conj beta) (Quat.mul (Quat.mul a.a2 (Quat.mul (Quat.mul a.a4.conj A) a.a4)) a.a4.conj)) (Quat.mul alpha a.a1)).tr2

/-- Direct four-edge compensated mixed derivative of `W_4` at `t=s=0` along `flowT1 (1 + s B)` after `flowT0 (1 + t A)`. -/
def D4_10 (B A alpha beta : Quat F) (a : FourEdge F) : F :=
  (Quat.mul (Quat.mul (Quat.mul a.a3.conj beta) (Quat.mul (Quat.mul a.a2 (Quat.mul (Quat.mul a.a4.conj A) a.a4)) a.a4.conj))
            (Quat.mul alpha (Quat.mul a.a1 (Quat.mul (Quat.mul a.a3.conj B) a.a3)))).tr2

/-- Theorem 15: Exact first-order jet expansion `W_4(T_0^{1 + t A} a) = W_4(a) + t * D_{4,0}^A W_4(a)` and descent `D_{4,0}^A W_4(a) = (X^L_{0,A} W_2)(r a)`. -/
theorem first_derivative_descent (t : F) (A alpha beta : Quat F) (a : FourEdge F) (ha : a.IsSU2) :
    W4 alpha beta (flowT0 (Quat.add Quat.one (Quat.smul t A)) a) =
      W4 alpha beta a + t * D2_0 A beta alpha (rQuot a).1 (rQuot a).2 ∧
    D4_0 A alpha beta a = D2_0 A beta alpha (rQuot a).1 (rQuot a).2 := by
  have hinter := (compensated_flow_intertwining a (Quat.add Quat.one (Quat.smul t A)) Quat.one ha).1
  refine ⟨?_, ?_⟩
  · rw [wilson_word_descent, hinter]
    simp only [W2, D2_0, wilson_word_descent]
    cases (rQuot a).1; cases (rQuot a).2; cases A; cases alpha; cases beta
    simp [Quat.add, Quat.smul, Quat.one, Quat.mul, Quat.tr2]
    grind
  · rcases ha with ⟨_, _, _, ha4⟩
    have h4 : Quat.mul (Quat.mul a.a2 (Quat.mul (Quat.mul a.a4.conj A) a.a4)) a.a4.conj =
              Quat.mul (Quat.mul a.a2 a.a4.conj) A := by
      rw [(quat_ring_laws a.a2 (Quat.mul (Quat.mul a.a4.conj A) a.a4) a.a4.conj).1]
      rw [(quat_ring_laws (Quat.mul a.a4.conj A) a.a4 a.a4.conj).1]
      rw [(su2_group_laws ha4 ha4).1]
      rw [(quat_ring_laws (Quat.mul a.a4.conj A) A A).2.2.1]
      rw [← (quat_ring_laws a.a2 a.a4.conj A).1]
    simp only [D4_0, D2_0, rQuot, h4]
    have hcyc := (su2_trace_and_cayley_hamilton a.a3.conj
      (Quat.mul (Quat.mul beta (Quat.mul (Quat.mul a.a2 a.a4.conj) A)) (Quat.mul alpha a.a1))).1
    have ha1 :
        Quat.mul (Quat.mul (Quat.mul a.a3.conj beta) (Quat.mul (Quat.mul a.a2 a.a4.conj) A)) (Quat.mul alpha a.a1) =
        Quat.mul a.a3.conj (Quat.mul (Quat.mul beta (Quat.mul (Quat.mul a.a2 a.a4.conj) A)) (Quat.mul alpha a.a1)) := by
      rw [(quat_ring_laws a.a3.conj beta (Quat.mul (Quat.mul a.a2 a.a4.conj) A)).1]
      rw [(quat_ring_laws a.a3.conj (Quat.mul beta (Quat.mul (Quat.mul a.a2 a.a4.conj) A)) (Quat.mul alpha a.a1)).1]
    rw [ha1, hcyc]
    have ha2 :
        Quat.mul (Quat.mul (Quat.mul beta (Quat.mul (Quat.mul a.a2 a.a4.conj) A)) (Quat.mul alpha a.a1)) a.a3.conj =
        Quat.mul (Quat.mul beta (Quat.mul (Quat.mul a.a2 a.a4.conj) A)) (Quat.mul alpha (Quat.mul a.a1 a.a3.conj)) := by
      rw [(quat_ring_laws (Quat.mul beta (Quat.mul (Quat.mul a.a2 a.a4.conj) A)) (Quat.mul alpha a.a1) a.a3.conj).1]
      rw [(quat_ring_laws alpha a.a1 a.a3.conj).1]
    rw [ha2]

/-- Theorem 16: Exact mixed second-order descent `D_{4,1}^B D_{4,0}^A W_4(a) = (X^L_{1,B} X^L_{0,A} W_2)(r a)`. -/
theorem mixed_derivative_descent (B A alpha beta : Quat F) (a : FourEdge F) (ha : a.IsSU2) :
    D4_10 B A alpha beta a = D2_10 B A beta alpha (rQuot a).1 (rQuot a).2 := by
  rcases ha with ⟨_, _, ha3, ha4⟩
  have h4 : Quat.mul (Quat.mul a.a2 (Quat.mul (Quat.mul a.a4.conj A) a.a4)) a.a4.conj =
            Quat.mul (Quat.mul a.a2 a.a4.conj) A := by
    rw [(quat_ring_laws a.a2 (Quat.mul (Quat.mul a.a4.conj A) a.a4) a.a4.conj).1]
    rw [(quat_ring_laws (Quat.mul a.a4.conj A) a.a4 a.a4.conj).1]
    rw [(su2_group_laws ha4 ha4).1]
    rw [(quat_ring_laws (Quat.mul a.a4.conj A) A A).2.2.1]
    rw [← (quat_ring_laws a.a2 a.a4.conj A).1]
  have h3 : Quat.mul (Quat.mul a.a1 (Quat.mul (Quat.mul a.a3.conj B) a.a3)) a.a3.conj =
            Quat.mul (Quat.mul a.a1 a.a3.conj) B := by
    rw [(quat_ring_laws a.a1 (Quat.mul (Quat.mul a.a3.conj B) a.a3) a.a3.conj).1]
    rw [(quat_ring_laws (Quat.mul a.a3.conj B) a.a3 a.a3.conj).1]
    rw [(su2_group_laws ha3 ha3).1]
    rw [(quat_ring_laws (Quat.mul a.a3.conj B) B B).2.2.1]
    rw [← (quat_ring_laws a.a1 a.a3.conj B).1]
  simp only [D4_10, D2_10, rQuot, h4]
  let M := Quat.mul beta (Quat.mul (Quat.mul a.a2 a.a4.conj) A)
  let N := Quat.mul a.a1 (Quat.mul (Quat.mul a.a3.conj B) a.a3)
  have hcyc := (su2_trace_and_cayley_hamilton a.a3.conj (Quat.mul M (Quat.mul alpha N))).1
  have ha1 :
      Quat.mul (Quat.mul (Quat.mul a.a3.conj beta) (Quat.mul (Quat.mul a.a2 a.a4.conj) A)) (Quat.mul alpha N) =
      Quat.mul a.a3.conj (Quat.mul M (Quat.mul alpha N)) := by
    rw [(quat_ring_laws a.a3.conj beta (Quat.mul (Quat.mul a.a2 a.a4.conj) A)).1]
    rw [(quat_ring_laws a.a3.conj M (Quat.mul alpha N)).1]
  rw [ha1, hcyc]
  have ha2 :
      Quat.mul (Quat.mul M (Quat.mul alpha N)) a.a3.conj =
      Quat.mul M (Quat.mul alpha (Quat.mul N a.a3.conj)) := by
    rw [(quat_ring_laws M (Quat.mul alpha N) a.a3.conj).1]
    rw [(quat_ring_laws alpha N a.a3.conj).1]
  rw [ha2, h3]

end DifferentialDescent

section WitnessW4

variable {F : Type} [Field F] [IsCharP F 0]

/-- Theorem 17: Explicit Witness W4 showing necessity of `gamma(0) = I` for nonlinear `F(v) = tr_2(v)^2`.
    At `v0 = I`, `g_base = (3/5, 4/5, 0, 0) ∈ SU(2)`, the left-invariant derivative along `X_1` is `0`,
    while the shifted curve `g_base * (I + t X_1)` has linear coefficient `-12/25 != 0`. -/
theorem witness_W4_gamma0_necessity (t : F) :
    let gBase : Quat F := ⟨3 / 5, 4 / 5, 0, 0⟩
    IsUnit gBase ∧
    ((Quat.add Quat.one (Quat.smul t (pauliX1 (F := F)))).tr2) ^ 2 = 1 ∧
    ((Quat.mul gBase (Quat.add Quat.one (Quat.smul t (pauliX1 (F := F))))).tr2) ^ 2 =
      9 / 25 - (12 / 25) * t + (4 / 25) * t ^ 2 := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simp [IsUnit, Quat.normSq]; grind
  · simp [Quat.add, Quat.smul, Quat.one, pauliX1, Quat.tr2, half]; grind
  · simp [Quat.mul, Quat.add, Quat.smul, Quat.one, pauliX1, Quat.tr2, half]; grind

end WitnessW4

-- ============================================================================
-- SECTION 5: C_q vs C_DHK CLOSURE, EXACT DISCREPANCY, AND OUTER GAUGE DICHOTOMY
-- ============================================================================

section OperatorComparison

variable {F : Type} [Field F] [IsCharP F 0]

/-- Direct and both reverse trace resolutions (`W_{q,rev}` and `W_{DHK,rev}`). -/
def W4Dir (alpha beta : Quat F) (a : FourEdge F) : F := W4 alpha beta a

def WqRev (alpha beta : Quat F) (a : FourEdge F) : F :=
  (Quat.mul (Quat.mul beta (rQuot a).1) (Quat.mul (rQuot a).2.conj alpha.conj)).tr2

def WdhkRev (alpha beta : Quat F) (a : FourEdge F) : F :=
  (Quat.mul (Quat.mul (Quat.mul a.a3.conj beta) a.a2)
            (Quat.mul (Quat.mul a.a1.conj alpha.conj) a.a4)).tr2

/-- Quotient-lifted compensated operator `C_q(a)` and Driver-Hall-Kemp ordinary-edge operator `C_DHK(a)`. -/
def opCq (alpha beta : Quat F) (a : FourEdge F) : F :=
  D4_10 pauliX1 pauliX1 alpha beta a +
  D4_10 pauliX2 pauliX2 alpha beta a +
  D4_10 pauliX3 pauliX3 alpha beta a

def Ddhk (A alpha beta : Quat F) (a : FourEdge F) : F :=
  (Quat.mul (Quat.mul (Quat.mul (Quat.mul a.a3.conj beta) a.a2) A)
            (Quat.mul (Quat.mul (Quat.mul a.a4.conj alpha) a.a1) A)).tr2

def opCdhk (alpha beta : Quat F) (a : FourEdge F) : F :=
  Ddhk pauliX1 alpha beta a + Ddhk pauliX2 alpha beta a + Ddhk pauliX3 alpha beta a

/-- Theorem 18: Exact Pauli trace-skein closure for `C_q(a) = -(1/4) W_{4,dir} - (1/2) W_{q,rev}` and factorized form. -/
theorem opCq_pauli_closure (alpha beta : Quat F) (a : FourEdge F) (ha : a.IsSU2) :
    opCq alpha beta a = -quarter * W4Dir alpha beta a - half * WqRev alpha beta a ∧
    opCq alpha beta a = quarter * W4Dir alpha beta a -
      (Quat.mul beta (rQuot a).1).tr2 * (Quat.mul alpha (rQuot a).2).tr2 := by
  have h1 := mixed_derivative_descent (pauliX1 (F := F)) pauliX1 alpha beta a ha
  have h2 := mixed_derivative_descent (pauliX2 (F := F)) pauliX2 alpha beta a ha
  have h3 := mixed_derivative_descent (pauliX3 (F := F)) pauliX3 alpha beta a ha
  have hf := su2_fierz_scaled (1 : F) (Quat.mul beta (rQuot a).1) (Quat.mul alpha (rQuot a).2)
  have hconj : (Quat.mul alpha (rQuot a).2).conj = Quat.mul (rQuot a).2.conj alpha.conj :=
    (quat_ring_laws alpha (rQuot a).2 alpha).2.2.2.1
  have hsum : opCq alpha beta a =
      pauliContractionScaled (1 : F) (Quat.mul beta (rQuot a).1) (Quat.mul alpha (rQuot a).2) := by
    simp only [opCq, h1, h2, h3, D2_10, pauliContractionScaled]
    cases beta; cases alpha; cases (rQuot a).1; cases (rQuot a).2
    simp [Quat.mul, Quat.smul, Quat.tr2, pauliX1, pauliX2, pauliX3, half]
    grind
  rw [hsum]
  refine ⟨?_, ?_⟩
  · rw [hf.1, hconj]
    simp only [W4Dir, WqRev, wilson_word_descent, W2]
    grind
  · rw [hf.2]
    simp only [W4Dir, wilson_word_descent, W2]
    grind

/-- Theorem 19: Exact Pauli trace-skein closure for `C_DHK(a) = -(1/4) W_{4,dir} - (1/2) W_{DHK,rev}` and factorized form. -/
theorem opCdhk_pauli_closure (alpha beta : Quat F) (a : FourEdge F) :
    opCdhk alpha beta a = -quarter * W4Dir alpha beta a - half * WdhkRev alpha beta a ∧
    opCdhk alpha beta a = quarter * W4Dir alpha beta a -
      (Quat.mul (Quat.mul a.a3.conj beta) a.a2).tr2 * (Quat.mul (Quat.mul a.a4.conj alpha) a.a1).tr2 := by
  let U := Quat.mul (Quat.mul a.a3.conj beta) a.a2
  let V := Quat.mul (Quat.mul a.a4.conj alpha) a.a1
  have hf := su2_fierz_scaled (1 : F) U V
  have hsum : opCdhk alpha beta a = pauliContractionScaled (1 : F) U V := by
    simp only [opCdhk, Ddhk, pauliContractionScaled, U, V]
    cases (Quat.mul (Quat.mul a.a3.conj beta) a.a2)
    cases (Quat.mul (Quat.mul a.a4.conj alpha) a.a1)
    simp [Quat.mul, Quat.smul, Quat.tr2, pauliX1, pauliX2, pauliX3, half]
    grind
  have hW4 : (Quat.mul U V).tr2 = W4Dir alpha beta a := by
    simp only [W4Dir, W4, U, V]
    congr 1
    rw [(quat_ring_laws (Quat.mul a.a3.conj beta) a.a2 (Quat.mul (Quat.mul a.a4.conj alpha) a.a1)).1]
    rw [← (quat_ring_laws a.a2 (Quat.mul a.a4.conj alpha) a.a1).1]
    rw [← (quat_ring_laws a.a2 a.a4.conj alpha).1]
    rw [(quat_ring_laws (Quat.mul a.a2 a.a4.conj) alpha a.a1).1]
    rw [← (quat_ring_laws (Quat.mul a.a3.conj beta) (Quat.mul a.a2 a.a4.conj) (Quat.mul alpha a.a1)).1]
  have hVconj : V.conj = Quat.mul (Quat.mul a.a1.conj alpha.conj) a.a4 := by
    simp only [V]
    rw [(quat_ring_laws (Quat.mul a.a4.conj alpha) a.a1 a.a1).2.2.2.1]
    rw [(quat_ring_laws a.a4.conj alpha alpha).2.2.2.1]
    rw [← (quat_ring_laws a.a1.conj alpha.conj a.a4.conj.conj).1]
    cases a.a4; simp [Quat.conj]; grind
  rw [hsum]
  refine ⟨?_, ?_⟩
  · rw [hf.1, hW4, hVconj]; simp only [WdhkRev, U]; grind
  · rw [hf.2, hW4]; grind

/-- Theorem 20: Expressing `W_{DHK,rev}` and `C_q - C_DHK` purely in physical 1-vertex quotient coordinates `(v0, v1, h)`. -/
theorem discrepancy_in_physical_coords (alpha beta : Quat F) (a : FourEdge F) (ha : a.IsSU2) :
    let v0 := (piPhys a).1
    let v1 := (piPhys a).2.1
    let h  := (piPhys a).2.2
    WdhkRev alpha beta a = (Quat.mul (Quat.mul (Quat.mul h beta) (Quat.mul v0 h)) (Quat.mul v1.conj alpha.conj)).tr2 ∧
    opCq alpha beta a - opCdhk alpha beta a =
      (Quat.mul (Quat.mul beta v0) h).tr2 * (Quat.mul (Quat.mul alpha v1) h.conj).tr2 -
      (Quat.mul beta v0).tr2 * (Quat.mul alpha v1).tr2 ∧
    opCq alpha beta a - opCdhk alpha beta a =
      -half * (WqRev alpha beta a - WdhkRev alpha beta a) := by
  rcases ha with ⟨ha1, ha2, ha3, ha4⟩
  have hha : a.IsSU2 := ⟨ha1, ha2, ha3, ha4⟩
  have hCq := opCq_pauli_closure alpha beta a hha
  have hCdhk := opCdhk_pauli_closure alpha beta a
  have ha2_eq : a.a2 = Quat.mul (Quat.mul (piPhys a).1 (piPhys a).2.2) a.a3 := by
    simp only [piPhys]
    rw [(quat_ring_laws (Quat.mul a.a2 a.a4.conj) (Quat.mul a.a4 a.a3.conj) a.a3).1]
    rw [mul_conj_cancel_right ha3, mul_conj_cancel_right ha4]
  have ha1_eq : a.a1 = Quat.mul (piPhys a).2.1 a.a3 := (mul_conj_cancel_right ha3).symm
  have ha4_eq : a.a4 = Quat.mul (piPhys a).2.2 a.a3 := (mul_conj_cancel_right ha3).symm
  have htr1 : (Quat.mul (Quat.mul a.a3.conj beta) a.a2).tr2 = (Quat.mul (Quat.mul beta (piPhys a).1) (piPhys a).2.2).tr2 := by
    rw [ha2_eq]
    let X := Quat.mul (Quat.mul beta (piPhys a).1) (piPhys a).2.2
    have h1 : Quat.mul (Quat.mul a.a3.conj beta) (Quat.mul (Quat.mul (piPhys a).1 (piPhys a).2.2) a.a3) =
              Quat.mul a.a3.conj (Quat.mul X a.a3) := by
      simp only [X]
      rw [(quat_ring_laws a.a3.conj beta (Quat.mul (Quat.mul (piPhys a).1 (piPhys a).2.2) a.a3)).1]
      rw [← (quat_ring_laws beta (Quat.mul (piPhys a).1 (piPhys a).2.2) a.a3).1]
      rw [← (quat_ring_laws beta (piPhys a).1 (piPhys a).2.2).1]
    rw [h1, (su2_trace_and_cayley_hamilton a.a3.conj (Quat.mul X a.a3)).1]
    rw [(quat_ring_laws X a.a3 a.a3.conj).1, (su2_group_laws ha3 ha3).1, (quat_ring_laws X X X).2.2.1]
  have htr2 : (Quat.mul (Quat.mul a.a4.conj alpha) a.a1).tr2 = (Quat.mul (Quat.mul alpha (piPhys a).2.1) (piPhys a).2.2.conj).tr2 := by
    have h4inv : Quat.mul a.a1 a.a4.conj = Quat.mul (piPhys a).2.1 (piPhys a).2.2.conj := by
      rw [ha1_eq, ha4_eq]
      exact mul_cancel_right_unit ha3
    have h1 : Quat.mul (Quat.mul a.a4.conj alpha) a.a1 = Quat.mul a.a4.conj (Quat.mul alpha a.a1) :=
      (quat_ring_laws a.a4.conj alpha a.a1).1
    rw [h1, (su2_trace_and_cayley_hamilton a.a4.conj (Quat.mul alpha a.a1)).1]
    rw [(quat_ring_laws alpha a.a1 a.a4.conj).1, h4inv]
    rw [← (quat_ring_laws alpha (piPhys a).2.1 (piPhys a).2.2.conj).1]
  refine ⟨?_, ?_, ?_⟩
  · simp only [WdhkRev]
    have h1_conj : a.a1.conj = Quat.mul a.a3.conj (piPhys a).2.1.conj := by
      rw [ha1_eq]; exact (quat_ring_laws (piPhys a).2.1 a.a3 a.a3).2.2.2.1
    let U1 := Quat.mul (Quat.mul beta (piPhys a).1) (piPhys a).2.2
    let V1 := Quat.mul (piPhys a).2.1.conj alpha.conj
    have hA : Quat.mul (Quat.mul (Quat.mul a.a3.conj beta) a.a2) (Quat.mul (Quat.mul a.a1.conj alpha.conj) a.a4) =
              Quat.mul a.a3.conj (Quat.mul (Quat.mul U1 V1) (Quat.mul (piPhys a).2.2 a.a3)) := by
      rw [ha2_eq, h1_conj, ha4_eq]
      have hc : Quat.mul (Quat.mul a.a3.conj beta) (Quat.mul (Quat.mul (piPhys a).1 (piPhys a).2.2) a.a3) =
                Quat.mul (Quat.mul a.a3.conj U1) a.a3 := by
        simp only [U1]
        rw [(quat_ring_laws a.a3.conj beta (Quat.mul (Quat.mul (piPhys a).1 (piPhys a).2.2) a.a3)).1]
        rw [← (quat_ring_laws beta (Quat.mul (piPhys a).1 (piPhys a).2.2) a.a3).1]
        rw [← (quat_ring_laws beta (piPhys a).1 (piPhys a).2.2).1]
        rw [← (quat_ring_laws a.a3.conj (Quat.mul (Quat.mul beta (piPhys a).1) (piPhys a).2.2) a.a3).1]
      rw [hc]
      rw [(quat_ring_laws (Quat.mul a.a3.conj U1) a.a3 (Quat.mul (Quat.mul (Quat.mul a.a3.conj (piPhys a).2.1.conj) alpha.conj) (Quat.mul (piPhys a).2.2 a.a3))).1]
      rw [← (quat_ring_laws a.a3 (Quat.mul (Quat.mul a.a3.conj (piPhys a).2.1.conj) alpha.conj) (Quat.mul (piPhys a).2.2 a.a3)).1]
      rw [← (quat_ring_laws a.a3 (Quat.mul a.a3.conj (piPhys a).2.1.conj) alpha.conj).1]
      rw [← (quat_ring_laws a.a3 a.a3.conj (piPhys a).2.1.conj).1]
      rw [(su2_group_laws ha3 ha3).1]
      rw [(quat_ring_laws (piPhys a).2.1.conj alpha.conj alpha.conj).2.1]
      rw [(quat_ring_laws a.a3.conj U1 (Quat.mul V1 (Quat.mul (piPhys a).2.2 a.a3))).1]
      rw [← (quat_ring_laws U1 V1 (Quat.mul (piPhys a).2.2 a.a3)).1]
    rw [hA, (su2_trace_and_cayley_hamilton a.a3.conj (Quat.mul (Quat.mul U1 V1) (Quat.mul (piPhys a).2.2 a.a3))).1]
    rw [(quat_ring_laws (Quat.mul U1 V1) (Quat.mul (piPhys a).2.2 a.a3) a.a3.conj).1]
    rw [(quat_ring_laws (piPhys a).2.2 a.a3 a.a3.conj).1, (su2_group_laws ha3 ha3).1]
    rw [(quat_ring_laws (piPhys a).2.2 a.a3 a.a3).2.2.1]
    rw [(su2_trace_and_cayley_hamilton (Quat.mul U1 V1) (piPhys a).2.2).1]
    simp only [U1, V1]
    congr 1
    rw [← (quat_ring_laws (piPhys a).2.2 (Quat.mul (Quat.mul beta (piPhys a).1) (piPhys a).2.2) (Quat.mul (piPhys a).2.1.conj alpha.conj)).1]
    congr 1
    rw [← (quat_ring_laws (piPhys a).2.2 (Quat.mul beta (piPhys a).1) (piPhys a).2.2).1]
    rw [← (quat_ring_laws (piPhys a).2.2 beta (piPhys a).1).1]
    rw [(quat_ring_laws (Quat.mul (piPhys a).2.2 beta) (piPhys a).1 (piPhys a).2.2).1]
  · rw [hCq.2, hCdhk.2, htr1, htr2]; simp only [rQuot, piPhys]; grind
  · rw [hCq.1, hCdhk.1]; grind

/-- Theorem 21: Exact coincidence `C_q(a) = C_DHK(a)` whenever `h = a4 a3^{-1} ∈ {+I, -I}` (center `Z_2`). -/
theorem discrepancy_vanishes_at_center (alpha beta : Quat F) (a : FourEdge F) (ha : a.IsSU2)
    (hcenter : (piPhys a).2.2 = Quat.one ∨ (piPhys a).2.2 = Quat.neg Quat.one) :
    opCq alpha beta a = opCdhk alpha beta a ∧ WqRev alpha beta a = WdhkRev alpha beta a := by
  have hd := discrepancy_in_physical_coords alpha beta a ha
  rcases hcenter with h1 | hm1
  · have heq : WdhkRev alpha beta a = WqRev alpha beta a := by
      rw [hd.1, h1]; simp only [WqRev, rQuot, piPhys]
      cases beta; cases alpha; cases (Quat.mul a.a2 a.a4.conj); cases (Quat.mul a.a1 a.a3.conj)
      simp [Quat.mul, Quat.one, Quat.conj, Quat.tr2]; grind
    refine ⟨?_, heq.symm⟩
    have hdiff := hd.2.2; rw [heq] at hdiff; grind
  · have heq : WdhkRev alpha beta a = WqRev alpha beta a := by
      rw [hd.1, hm1]; simp only [WqRev, rQuot, piPhys]
      cases beta; cases alpha; cases (Quat.mul a.a2 a.a4.conj); cases (Quat.mul a.a1 a.a3.conj)
      simp [Quat.mul, Quat.one, Quat.neg, Quat.conj, Quat.tr2]; grind
    refine ⟨?_, heq.symm⟩
    have hdiff := hd.2.2; rw [heq] at hdiff; grind

/-- Outer-vertex gauge transformation `(h1, h2, h3, h4) ∈ SU(2)^4` acting on `(alpha, beta, a)`. -/
def outerGaugeEdges (h1 h2 h3 h4 : Quat F) (a : FourEdge F) : FourEdge F :=
  ⟨Quat.mul h1 a.a1, Quat.mul h2 a.a2, Quat.mul h3 a.a3, Quat.mul h4 a.a4⟩

def outerGaugeAlpha (h1 h4 alpha : Quat F) : Quat F := Quat.mul (Quat.mul h4 alpha) h1.conj
def outerGaugeBeta (h2 h3 beta : Quat F) : Quat F := Quat.mul (Quat.mul h3 beta) h2.conj

/-- Theorem 22: Strict outer-vertex gauge invariance of `W_4`, `W_{DHK,rev}`, and `C_DHK` under ALL `(h1, h2, h3, h4) ∈ SU(2)^4`. -/
theorem dhk_outer_vertex_gauge_invariant (h1 h2 h3 h4 alpha beta : Quat F) (a : FourEdge F)
    (hh1 : IsUnit h1) (hh2 : IsUnit h2) (hh3 : IsUnit h3) (hh4 : IsUnit h4) :
    let a' := outerGaugeEdges h1 h2 h3 h4 a
    let al' := outerGaugeAlpha h1 h4 alpha
    let be' := outerGaugeBeta h2 h3 beta
    W4 al' be' a' = W4 alpha beta a ∧
    WdhkRev al' be' a' = WdhkRev alpha beta a ∧
    opCdhk al' be' a' = opCdhk alpha beta a := by
  dsimp only
  have hp1 : Quat.mul (Quat.mul (Quat.mul h3 a.a3).conj (outerGaugeBeta h2 h3 beta)) (Quat.mul h2 a.a2) =
             Quat.mul (Quat.mul a.a3.conj beta) a.a2 := by
    simp only [outerGaugeBeta]
    rw [(quat_ring_laws h3 a.a3 a.a3).2.2.2.1]
    rw [(quat_ring_laws a.a3.conj h3.conj (Quat.mul (Quat.mul h3 beta) h2.conj)).1]
    rw [← (quat_ring_laws h3.conj (Quat.mul h3 beta) h2.conj).1]
    rw [conj_mul_cancel_left hh3]
    rw [(quat_ring_laws a.a3.conj (Quat.mul beta h2.conj) (Quat.mul h2 a.a2)).1]
    rw [(quat_ring_laws beta h2.conj (Quat.mul h2 a.a2)).1]
    rw [conj_mul_cancel_left hh2]
    rw [← (quat_ring_laws a.a3.conj beta a.a2).1]
  have hp2 : Quat.mul (Quat.mul (Quat.mul h4 a.a4).conj (outerGaugeAlpha h1 h4 alpha)) (Quat.mul h1 a.a1) =
             Quat.mul (Quat.mul a.a4.conj alpha) a.a1 := by
    simp only [outerGaugeAlpha]
    rw [(quat_ring_laws h4 a.a4 a.a4).2.2.2.1]
    rw [(quat_ring_laws a.a4.conj h4.conj (Quat.mul (Quat.mul h4 alpha) h1.conj)).1]
    rw [← (quat_ring_laws h4.conj (Quat.mul h4 alpha) h1.conj).1]
    rw [conj_mul_cancel_left hh4]
    rw [(quat_ring_laws a.a4.conj (Quat.mul alpha h1.conj) (Quat.mul h1 a.a1)).1]
    rw [(quat_ring_laws alpha h1.conj (Quat.mul h1 a.a1)).1]
    rw [conj_mul_cancel_left hh1]
    rw [← (quat_ring_laws a.a4.conj alpha a.a1).1]
  have hCdhk : opCdhk (outerGaugeAlpha h1 h4 alpha) (outerGaugeBeta h2 h3 beta) (outerGaugeEdges h1 h2 h3 h4 a) =
               opCdhk alpha beta a := by
    simp only [opCdhk, Ddhk, outerGaugeEdges, hp1, hp2]
  have hW4 : W4 (outerGaugeAlpha h1 h4 alpha) (outerGaugeBeta h2 h3 beta) (outerGaugeEdges h1 h2 h3 h4 a) =
             W4 alpha beta a := by
    have h2 : W4 (outerGaugeAlpha h1 h4 alpha) (outerGaugeBeta h2 h3 beta) (outerGaugeEdges h1 h2 h3 h4 a) =
              (Quat.mul (Quat.mul (Quat.mul (Quat.mul h3 a.a3).conj (outerGaugeBeta h2 h3 beta)) (Quat.mul h2 a.a2))
                        (Quat.mul (Quat.mul (Quat.mul h4 a.a4).conj (outerGaugeAlpha h1 h4 alpha)) (Quat.mul h1 a.a1))).tr2 := by
      simp only [W4, outerGaugeEdges]
      congr 1
      let A3 := (Quat.mul h3 a.a3).conj
      let A4 := (Quat.mul h4 a.a4).conj
      let A2 := Quat.mul h2 a.a2
      let A1 := Quat.mul h1 a.a1
      let AL := outerGaugeAlpha h1 h4 alpha
      let BE := outerGaugeBeta h2 h3 beta
      change Quat.mul (Quat.mul (Quat.mul A3 BE) (Quat.mul A2 A4)) (Quat.mul AL A1) =
             Quat.mul (Quat.mul (Quat.mul A3 BE) A2) (Quat.mul (Quat.mul A4 AL) A1)
      rw [(quat_ring_laws (Quat.mul A3 BE) A2 (Quat.mul (Quat.mul A4 AL) A1)).1]
      rw [← (quat_ring_laws A2 (Quat.mul A4 AL) A1).1]
      rw [← (quat_ring_laws A2 A4 AL).1]
      rw [(quat_ring_laws (Quat.mul A2 A4) AL A1).1]
      rw [← (quat_ring_laws (Quat.mul A3 BE) (Quat.mul A2 A4) (Quat.mul AL A1)).1]
    have h3 : W4 alpha beta a =
              (Quat.mul (Quat.mul (Quat.mul a.a3.conj beta) a.a2)
                        (Quat.mul (Quat.mul a.a4.conj alpha) a.a1)).tr2 := by
      simp only [W4]
      congr 1
      rw [(quat_ring_laws (Quat.mul a.a3.conj beta) a.a2 (Quat.mul (Quat.mul a.a4.conj alpha) a.a1)).1]
      rw [← (quat_ring_laws a.a2 (Quat.mul a.a4.conj alpha) a.a1).1]
      rw [← (quat_ring_laws a.a2 a.a4.conj alpha).1]
      rw [(quat_ring_laws (Quat.mul a.a2 a.a4.conj) alpha a.a1).1]
      rw [← (quat_ring_laws (Quat.mul a.a3.conj beta) (Quat.mul a.a2 a.a4.conj) (Quat.mul alpha a.a1)).1]
    rw [h2, hp1, hp2, ← h3]
  have hWdhk : WdhkRev (outerGaugeAlpha h1 h4 alpha) (outerGaugeBeta h2 h3 beta) (outerGaugeEdges h1 h2 h3 h4 a) =
               WdhkRev alpha beta a := by
    have h1eq := (opCdhk_pauli_closure (outerGaugeAlpha h1 h4 alpha) (outerGaugeBeta h2 h3 beta) (outerGaugeEdges h1 h2 h3 h4 a)).1
    have h2eq := (opCdhk_pauli_closure alpha beta a).1
    simp only [W4Dir] at h1eq h2eq
    rw [hCdhk, hW4] at h1eq
    have hhalf : -half * WdhkRev (outerGaugeAlpha h1 h4 alpha) (outerGaugeBeta h2 h3 beta) (outerGaugeEdges h1 h2 h3 h4 a) =
                 -half * WdhkRev alpha beta a := by grind
    simp only [half] at hhalf
    grind
  exact ⟨hW4, hWdhk, hCdhk⟩

omit [IsCharP F 0] in
private theorem quat_conj_conj (x : Quat F) : x.conj.conj = x := by
  cases x; simp [Quat.conj]; grind

omit [IsCharP F 0] in
private theorem quat_mul_assoc (x y z : Quat F) :
    Quat.mul (Quat.mul x y) z = Quat.mul x (Quat.mul y z) :=
  (quat_ring_laws x y z).1

omit [IsCharP F 0] in
private theorem wqRev_outerGauge_formula (h1 h2 h3 h4 alpha beta : Quat F) (a : FourEdge F)
    (hh1 : IsUnit h1) (hh2 : IsUnit h2) :
    WqRev (outerGaugeAlpha h1 h4 alpha) (outerGaugeBeta h2 h3 beta) (outerGaugeEdges h1 h2 h3 h4 a) =
    (Quat.mul (Quat.mul (Quat.mul (Quat.mul (Quat.mul h4.conj h3) beta) (rQuot a).1)
                        (Quat.mul h4.conj h3))
              (Quat.mul (rQuot a).2.conj alpha.conj)).tr2 := by
  simp only [WqRev, rQuot, outerGaugeEdges, outerGaugeAlpha, outerGaugeBeta]
  have hL : Quat.mul (Quat.mul (Quat.mul h3 beta) h2.conj) (Quat.mul (Quat.mul h2 a.a2) (Quat.mul h4 a.a4).conj) =
            Quat.mul (Quat.mul (Quat.mul h3 beta) (Quat.mul a.a2 a.a4.conj)) h4.conj := by
    rw [(quat_ring_laws h4 a.a4 a.a4).2.2.2.1]
    rw [← quat_mul_assoc (Quat.mul h2 a.a2) a.a4.conj h4.conj]
    rw [← quat_mul_assoc (Quat.mul (Quat.mul h3 beta) h2.conj) (Quat.mul (Quat.mul h2 a.a2) a.a4.conj) h4.conj]
    congr 1
    rw [quat_mul_assoc (Quat.mul h3 beta) h2.conj (Quat.mul (Quat.mul h2 a.a2) a.a4.conj)]
    rw [← quat_mul_assoc h2.conj (Quat.mul h2 a.a2) a.a4.conj]
    rw [conj_mul_cancel_left hh2]
  have hR : Quat.mul (Quat.mul (Quat.mul h1 a.a1) (Quat.mul h3 a.a3).conj).conj
                     (Quat.mul (Quat.mul h4 alpha) h1.conj).conj =
            Quat.mul (Quat.mul h3 (Quat.mul (Quat.mul a.a1 a.a3.conj).conj alpha.conj)) h4.conj := by
    rw [(quat_ring_laws (Quat.mul h1 a.a1) (Quat.mul h3 a.a3).conj a.a1).2.2.2.1]
    rw [(quat_ring_laws (Quat.mul h4 alpha) h1.conj alpha).2.2.2.1]
    rw [(quat_ring_laws h1 a.a1 a.a1).2.2.2.1]
    rw [(quat_ring_laws h4 alpha alpha).2.2.2.1]
    rw [quat_conj_conj (Quat.mul h3 a.a3), quat_conj_conj h1]
    have hca : (Quat.mul a.a1 a.a3.conj).conj = Quat.mul a.a3 a.a1.conj := by
      rw [(quat_ring_laws a.a1 a.a3.conj a.a1).2.2.2.1, quat_conj_conj a.a3]
    rw [hca]
    rw [quat_mul_assoc (Quat.mul h3 a.a3) (Quat.mul a.a1.conj h1.conj) (Quat.mul h1 (Quat.mul alpha.conj h4.conj))]
    rw [quat_mul_assoc a.a1.conj h1.conj (Quat.mul h1 (Quat.mul alpha.conj h4.conj))]
    rw [conj_mul_cancel_left hh1]
    rw [← quat_mul_assoc a.a1.conj alpha.conj h4.conj]
    rw [quat_mul_assoc h3 a.a3 (Quat.mul (Quat.mul a.a1.conj alpha.conj) h4.conj)]
    rw [← quat_mul_assoc a.a3 (Quat.mul a.a1.conj alpha.conj) h4.conj]
    rw [← quat_mul_assoc a.a3 a.a1.conj alpha.conj]
    rw [← quat_mul_assoc h3 (Quat.mul (Quat.mul a.a3 a.a1.conj) alpha.conj) h4.conj]
  rw [hL, hR]
  let X := Quat.mul (Quat.mul h3 beta) (Quat.mul a.a2 a.a4.conj)
  let Y := Quat.mul (Quat.mul a.a1 a.a3.conj).conj alpha.conj
  change (Quat.mul (Quat.mul X h4.conj) (Quat.mul (Quat.mul h3 Y) h4.conj)).tr2 = _
  rw [← quat_mul_assoc (Quat.mul X h4.conj) (Quat.mul h3 Y) h4.conj]
  rw [(su2_trace_and_cayley_hamilton (Quat.mul (Quat.mul X h4.conj) (Quat.mul h3 Y)) h4.conj).1]
  simp only [X, Y]
  congr 1
  simp only [quat_mul_assoc]

/-- Theorem 22b: Outer-vertex gauge dichotomy for `W_{q,rev}`:
    Setting `k := h4^* h3`, if `k ∈ {+I, -I}` then `W_{q,rev}` is strictly invariant for ALL `(alpha, beta, a)`;
    conversely, invariance at `alpha = beta = a_i = I` forces `k.q1^2 + k.q2^2 + k.q3^2 = 0` (so `k = ±I` over `R`). -/
theorem wqRev_outer_vertex_gauge_iff (h1 h2 h3 h4 alpha beta : Quat F) (a : FourEdge F)
    (hh1 : IsUnit h1) (hh2 : IsUnit h2) (hh3 : IsUnit h3) (hh4 : IsUnit h4) :
    let a' := outerGaugeEdges h1 h2 h3 h4 a
    let al' := outerGaugeAlpha h1 h4 alpha
    let be' := outerGaugeBeta h2 h3 beta
    let k := Quat.mul h4.conj h3
    ((k = Quat.one ∨ k = Quat.neg Quat.one) → WqRev al' be' a' = WqRev alpha beta a) ∧
    (WqRev (outerGaugeAlpha h1 h4 Quat.one) (outerGaugeBeta h2 h3 Quat.one)
           (outerGaugeEdges h1 h2 h3 h4 ⟨Quat.one, Quat.one, Quat.one, Quat.one⟩) = 1 →
      k.q1 * k.q1 + k.q2 * k.q2 + k.q3 * k.q3 = 0) := by
  dsimp only
  refine ⟨?_, ?_⟩
  · intro hk
    rw [wqRev_outerGauge_formula h1 h2 h3 h4 alpha beta a hh1 hh2]
    rcases hk with hpos | hneg
    · rw [hpos]; simp only [WqRev]
      cases beta; cases alpha; cases (rQuot a).1; cases (rQuot a).2
      simp [Quat.mul, Quat.one, Quat.conj, Quat.tr2]; grind
    · rw [hneg]; simp only [WqRev]
      cases beta; cases alpha; cases (rQuot a).1; cases (rQuot a).2
      simp [Quat.mul, Quat.one, Quat.neg, Quat.conj, Quat.tr2]; grind
  · intro hinv
    rw [wqRev_outerGauge_formula h1 h2 h3 h4 Quat.one Quat.one ⟨Quat.one, Quat.one, Quat.one, Quat.one⟩ hh1 hh2] at hinv
    have hkunit : IsUnit (Quat.mul h4.conj h3) :=
      (su2_group_laws (su2_group_laws hh4 hh4).2.2.2 hh3).2.2.1
    cases h : Quat.mul h4.conj h3 with | mk q0 q1 q2 q3 =>
    rw [h] at hinv hkunit
    simp [IsUnit, Quat.normSq, rQuot, Quat.mul, Quat.one, Quat.conj, Quat.tr2] at hinv hkunit
    grind

/-- Theorem 23: Explicit Witness W3 — maximal pointwise discrepancy `C_q - C_DHK = -1` at `h = i sigma_1`
    and explicit outer-vertex gauge breaking `W_{q,rev}` shifted by `-32/25` under `h3 = (3/5, 4/5, 0, 0)`. -/
theorem witness_W3_discrepancy_and_outer_gauge_break :
    let hW3 : Quat F := ⟨0, 1, 0, 0⟩
    let aW3 : FourEdge F := ⟨Quat.one, hW3, Quat.one, hW3⟩
    let h3OG : Quat F := ⟨3 / 5, 4 / 5, 0, 0⟩
    let aOG : FourEdge F := outerGaugeEdges Quat.one Quat.one h3OG Quat.one ⟨Quat.one, Quat.one, Quat.one, Quat.one⟩
    aW3.IsSU2 ∧
    W4Dir Quat.one Quat.one aW3 = 1 ∧
    WqRev Quat.one Quat.one aW3 = 1 ∧
    WdhkRev Quat.one Quat.one aW3 = -1 ∧
    opCq Quat.one Quat.one aW3 = -(3 : F) / 4 ∧
    opCdhk Quat.one Quat.one aW3 = (1 : F) / 4 ∧
    opCq Quat.one Quat.one aW3 - opCdhk Quat.one Quat.one aW3 = -1 ∧
    IsUnit h3OG ∧
    WqRev Quat.one (outerGaugeBeta Quat.one h3OG Quat.one) aOG = -(7 : F) / 25 ∧
    WqRev Quat.one (outerGaugeBeta Quat.one h3OG Quat.one) aOG - 1 = -(32 : F) / 25 := by
  dsimp only
  let hW3 : Quat F := ⟨0, 1, 0, 0⟩
  let aW3 : FourEdge F := ⟨Quat.one, hW3, Quat.one, hW3⟩
  have haW3 : aW3.IsSU2 := by
    simp [aW3, hW3, FourEdge.IsSU2, IsUnit, Quat.normSq, Quat.one]; grind
  have hW4 : W4Dir Quat.one Quat.one aW3 = 1 := by
    simp [aW3, hW3, W4Dir, W4, Quat.one, Quat.conj, Quat.mul, Quat.tr2]; grind
  have hWq : WqRev Quat.one Quat.one aW3 = 1 := by
    simp [aW3, hW3, WqRev, rQuot, Quat.one, Quat.conj, Quat.mul, Quat.tr2]; grind
  have hWdhk : WdhkRev Quat.one Quat.one aW3 = -1 := by
    simp [aW3, hW3, WdhkRev, Quat.one, Quat.conj, Quat.mul, Quat.tr2]; grind
  have hCq := (opCq_pauli_closure Quat.one Quat.one aW3 haW3).1
  have hCdhk := (opCdhk_pauli_closure Quat.one Quat.one aW3).1
  rw [hW4, hWq] at hCq
  rw [hW4, hWdhk] at hCdhk
  refine ⟨haW3, hW4, hWq, hWdhk, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change opCq Quat.one Quat.one aW3 = -(3 : F) / 4; rw [hCq]; simp [half, quarter]; grind
  · change opCdhk Quat.one Quat.one aW3 = (1 : F) / 4; rw [hCdhk]; simp [half, quarter]; grind
  · change opCq Quat.one Quat.one aW3 - opCdhk Quat.one Quat.one aW3 = -1; rw [hCq, hCdhk]; simp [half, quarter]; grind
  · simp [IsUnit, Quat.normSq]; grind
  · simp [WqRev, rQuot, outerGaugeEdges, outerGaugeBeta, Quat.one, Quat.conj, Quat.mul, Quat.tr2]; grind
  · simp [WqRev, rQuot, outerGaugeEdges, outerGaugeBeta, Quat.one, Quat.conj, Quat.mul, Quat.tr2]; grind

end OperatorComparison

-- ============================================================================
-- SECTION 6: EXACT POLYNOMIAL S^3 HAAR FUNCTIONAL, SYMPLECTIC LEMMA & COLLAPSE
-- ============================================================================

section SymplecticHaarAndCollapse

variable {F : Type} [Field F] [IsCharP F 0]

/-- Exact normalized S^3 Haar integral on all polynomials of degree <= 3 via the
    canonical 8-vertex 16-cell spherical 3-design `{+-e0, +-e1, +-e2, +-e3} subset S^3`:
      `int_{S^3} f(q) d mu_H(q) = (1/8) sum_{k=0}^3 (f(e_k) + f(-e_k))`
    which is algebraically exact for EVERY polynomial of total degree <= 3 in `(q0, q1, q2, q3)`. -/
def e0 : Quat F := ⟨1, 0, 0, 0⟩
def e1 : Quat F := ⟨0, 1, 0, 0⟩
def e2 : Quat F := ⟨0, 0, 1, 0⟩
def e3 : Quat F := ⟨0, 0, 0, 1⟩
def eighth : F := (8 : F)⁻¹

/-- Exact normalized S^3 Haar functional on all degree-<=3 scalar polynomials `f(g)`. -/
def haarQuad (f : Quat F → F) : F :=
  eighth * (f e0 + f (Quat.neg e0) + f e1 + f (Quat.neg e1) +
            f e2 + f (Quat.neg e2) + f e3 + f (Quat.neg e3))

/-- Exact normalized S^3 Haar functional on all degree-<=3 quaternion-valued polynomials `Phi(g)`. -/
def haarQuadQuat (Phi : Quat F → Quat F) : Quat F :=
  Quat.smul eighth
    (Quat.add
      (Quat.add (Quat.add (Phi e0) (Phi (Quat.neg e0))) (Quat.add (Phi e1) (Phi (Quat.neg e1))))
      (Quat.add (Quat.add (Phi e2) (Phi (Quat.neg e2))) (Quat.add (Phi e3) (Phi (Quat.neg e3)))))

/-- Theorem 24: Exactness of `haarQuad` on all degree-<=3 S^3 moments:
    `int 1 = 1`, `int q_a = 0`, `int q_a^2 = 1/4`, `int q_a q_b = 0` (`a != b`), `int q_0^3 = 0`, `int |q|^2 = 1`. -/
theorem haarQuad_moment_axioms :
    haarQuad (fun _ : Quat F => (1 : F)) = 1 ∧
    haarQuad (fun q : Quat F => q.q0) = 0 ∧
    haarQuad (fun q : Quat F => q.q1) = 0 ∧
    haarQuad (fun q : Quat F => q.q0 * q.q0) = quarter ∧
    haarQuad (fun q : Quat F => q.q1 * q.q1) = quarter ∧
    haarQuad (fun q : Quat F => q.q2 * q.q2) = quarter ∧
    haarQuad (fun q : Quat F => q.q3 * q.q3) = quarter ∧
    haarQuad (fun q : Quat F => q.q0 * q.q1) = 0 ∧
    haarQuad (fun q : Quat F => q.q0 * q.q0 * q.q0) = 0 ∧
    haarQuad (fun q : Quat F => q.normSq) = 1 := by
  simp [haarQuad, e0, e1, e2, e3, Quat.neg, Quat.normSq, eighth, quarter]
  grind

/-- Theorem 25 (Symplectic SU(2) Quadratic Haar Lemma):
    For EVERY `U, V ∈ Quat F`, `int_{SU(2)} g U g d mu_H(g) = -(1/2) U^*`
    and `int_{SU(2)} tr_2(g U g V) d mu_H(g) = -(1/2) tr_2(U^* V) = -(1/2) tr_2(U V^*)`. -/
theorem symplectic_haar_lemma (U V : Quat F) :
    haarQuadQuat (fun g => Quat.mul (Quat.mul g U) g) = Quat.smul (-half) U.conj ∧
    haarQuad (fun g => (Quat.mul (Quat.mul (Quat.mul g U) g) V).tr2) = -half * (Quat.mul U.conj V).tr2 ∧
    haarQuad (fun g => (Quat.mul (Quat.mul (Quat.mul g U) g) V).tr2) = -half * (Quat.mul U V.conj).tr2 := by
  cases U; cases V
  simp [haarQuadQuat, haarQuad, e0, e1, e2, e3, Quat.neg, Quat.mul, Quat.add, Quat.smul, Quat.conj, Quat.tr2, half, eighth]
  grind

/-- Theorem 26 (Quotient-Density Collapse of `C_DHK`):
    For EVERY `U = beta v0` and `W = alpha v1`, averaging `W_{DHK,rev}(h) = tr_2(h U h W^*)` over `h ∈ SU(2)`
    gives `-(1/2) tr_2(U W)`, forcing `E_{mu_H(dh)}[C_DHK | (v0, v1)] = 0` identically. -/
theorem orthogonal_collapse_Cdhk_given_quotient (U W : Quat F) :
    haarQuad (fun h => (Quat.mul (Quat.mul (Quat.mul h U) h) W.conj).tr2) = -half * (Quat.mul U W).tr2 ∧
    haarQuad (fun h => -quarter * (Quat.mul U W).tr2 - half * (Quat.mul (Quat.mul (Quat.mul h U) h) W.conj).tr2) = 0 := by
  cases U; cases W
  simp [haarQuad, e0, e1, e2, e3, Quat.neg, Quat.mul, Quat.conj, Quat.tr2, half, quarter, eighth]
  grind

/-- Theorem 27 (Single-Product Collapse of `C_q`):
    For EVERY single-product holonomy `W = beta v0 alpha v1`, averaging `W_{q,rev} = tr_2(W g^2)` over `g ∈ SU(2)`
    gives `-(1/2) tr_2(W)`, forcing `E_{mu_H}[C_q | beta v0 alpha v1 = W] = 0` identically. -/
theorem orthogonal_collapse_Cq_given_single_product (W : Quat F) :
    haarQuad (fun g => (Quat.mul W (Quat.mul g g)).tr2) = -half * W.tr2 ∧
    haarQuad (fun g => -quarter * W.tr2 - half * (Quat.mul W (Quat.mul g g)).tr2) = 0 := by
  cases W
  simp [haarQuad, e0, e1, e2, e3, Quat.neg, Quat.mul, Quat.tr2, half, quarter, eighth]
  grind

/-- Theorem 28 (Two-Petal Yang-Mills Obstruction for `C_q`):
    In two-petal coordinates `(u1, u2, h)`, `W_{q,rev} = tr_2(h^* u1 h^* u2^*)` averages over `h ∈ SU(2)`
    to `-(1/2) tr_2(u1 u2) = -(1/2) W_4`, forcing `E_{mu_H(dh)}[C_q | (u1, u2)] = 0` identically! -/
theorem two_petal_obstruction_Cq_collapse (u1 u2 : Quat F) :
    haarQuad (fun h => (Quat.mul (Quat.mul (Quat.mul h.conj u1) h.conj) u2.conj).tr2) = -half * (Quat.mul u1 u2).tr2 ∧
    haarQuad (fun h => -quarter * (Quat.mul u1 u2).tr2 -
                       half * (Quat.mul (Quat.mul (Quat.mul h.conj u1) h.conj) u2.conj).tr2) = 0 := by
  cases u1; cases u2
  simp [haarQuad, e0, e1, e2, e3, Quat.neg, Quat.mul, Quat.conj, Quat.tr2, half, quarter, eighth]
  grind

/-- Exact two-variable normalized S^3 x S^3 Haar functional on degree-(<=3, <=3) polynomials. -/
def haarQuad2 (f : Quat F → Quat F → F) : F :=
  haarQuad (fun x => haarQuad (fun y => f x y))

/-- Exact three-variable normalized S^3 x S^3 x S^3 Haar functional on `(x, y, h)`. -/
def haarQuad3 (f : Quat F → Quat F → Quat F → F) : F :=
  haarQuad (fun x => haarQuad (fun y => haarQuad (fun h => f x y h)))

/-- Theorem 29 (Non-Vacuous Compensated-Flow Ward Witness W1):
    For `rho_eps(v0, v1) = 1 + eps * tr_2(x) * tr_2(y)` (`x = beta v0`, `y = alpha v1`),
    `E[rho_eps] = 1`, literal four-edge Ward LHS `= E[L_{4,q}(rho_eps o r) * W_4] = -3*eps/64`,
    Ward RHS `= E[rho_eps * C_q] = -3*eps/64` (at `eps = 1/2`: `-3/128`), while `E[rho_eps * C_DHK] = 0`! -/
theorem witness_W1_compensated_ward (eps : F) :
    let rho := fun (x y : Quat F) => 1 + eps * x.tr2 * y.tr2
    let W4xy := fun (x y : Quat F) => (Quat.mul x y).tr2
    let WqRevxy := fun (x y : Quat F) => (Quat.mul x y.conj).tr2
    let L4qRho := fun (x y : Quat F) =>
      eps * ((Quat.mul x pauliX1).tr2 * (Quat.mul y pauliX1).tr2 +
             (Quat.mul x pauliX2).tr2 * (Quat.mul y pauliX2).tr2 +
             (Quat.mul x pauliX3).tr2 * (Quat.mul y pauliX3).tr2)
    let Cqxy := fun (x y : Quat F) => -quarter * W4xy x y - half * WqRevxy x y
    let Cdhkxyh := fun (x y h : Quat F) =>
      -quarter * W4xy x y - half * (Quat.mul (Quat.mul (Quat.mul h x) h) y.conj).tr2
    haarQuad2 (fun x y => rho x y) = 1 ∧
    haarQuad2 (fun x y => L4qRho x y * W4xy x y) = -(3 : F) * eps / 64 ∧
    haarQuad2 (fun x y => rho x y * Cqxy x y) = -(3 : F) * eps / 64 ∧
    haarQuad2 (fun x y => L4qRho x y * W4xy x y) = haarQuad2 (fun x y => rho x y * Cqxy x y) ∧
    haarQuad3 (fun x y h => rho x y * Cdhkxyh x y h) = 0 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [haarQuad2, haarQuad, e0, e1, e2, e3, Quat.neg, Quat.tr2, eighth]; grind
  · simp [haarQuad2, haarQuad, e0, e1, e2, e3, Quat.neg, pauliX1, pauliX2, pauliX3, Quat.mul, Quat.tr2, half, eighth]; grind
  · simp [haarQuad2, haarQuad, e0, e1, e2, e3, Quat.neg, Quat.mul, Quat.conj, Quat.tr2, half, quarter, eighth]; grind
  · simp [haarQuad2, haarQuad, e0, e1, e2, e3, Quat.neg, pauliX1, pauliX2, pauliX3, Quat.mul, Quat.conj, Quat.tr2, half, quarter, eighth]; grind
  · simp only [haarQuad3]
    have hinner : ∀ x y : Quat F,
        haarQuad (fun h => (1 + eps * x.tr2 * y.tr2) *
          (-quarter * (Quat.mul x y).tr2 - half * (Quat.mul (Quat.mul (Quat.mul h x) h) y.conj).tr2)) = 0 := by
      intro x y
      have hc := (orthogonal_collapse_Cdhk_given_quotient x y).2
      simp only [haarQuad] at hc ⊢
      grind
    simp only [hinner]
    simp [haarQuad, eighth]; grind

/-- Theorem 30 (Two-Petal Polynomial Contrast Witness W2):
    For `rho_petal(u1, u2) = (1 + eps1 tr_2(u1))(1 + eps2 tr_2(u2))`,
    `E[rho_petal] = 1`, `E[W_4] = E[W_{DHK,rev}] = eps1*eps2/16`, `E[W_{q,rev}] = -eps1*eps2/32`,
    `E[C_q] = 0` (exact collapse!), while `E[C_DHK] = E[L_DHK(rho_petal) * W_4] = -3*eps1*eps2/64`! -/
theorem witness_W2_two_petal_contrast (eps1 eps2 : F) :
    let rhoP := fun (u1 u2 : Quat F) => (1 + eps1 * u1.tr2) * (1 + eps2 * u2.tr2)
    let W4u := fun (u1 u2 : Quat F) => (Quat.mul u1 u2).tr2
    let WdhkRevu := fun (u1 u2 : Quat F) => (Quat.mul u1 u2.conj).tr2
    let WqRevuh := fun (u1 u2 h : Quat F) => (Quat.mul (Quat.mul (Quat.mul h.conj u1) h.conj) u2.conj).tr2
    let Cquh := fun (u1 u2 h : Quat F) => -quarter * W4u u1 u2 - half * WqRevuh u1 u2 h
    let Cdhku := fun (u1 u2 : Quat F) => -quarter * W4u u1 u2 - half * WdhkRevu u1 u2
    let LdhkRho := fun (u1 u2 : Quat F) =>
      eps1 * eps2 * ((Quat.mul u1 pauliX1).tr2 * (Quat.mul u2 pauliX1).tr2 +
                     (Quat.mul u1 pauliX2).tr2 * (Quat.mul u2 pauliX2).tr2 +
                     (Quat.mul u1 pauliX3).tr2 * (Quat.mul u2 pauliX3).tr2)
    haarQuad2 (fun u1 u2 => rhoP u1 u2) = 1 ∧
    haarQuad2 (fun u1 u2 => rhoP u1 u2 * W4u u1 u2) = eps1 * eps2 / 16 ∧
    haarQuad2 (fun u1 u2 => rhoP u1 u2 * WdhkRevu u1 u2) = eps1 * eps2 / 16 ∧
    haarQuad3 (fun u1 u2 h => rhoP u1 u2 * WqRevuh u1 u2 h) = -(eps1 * eps2) / 32 ∧
    haarQuad3 (fun u1 u2 h => rhoP u1 u2 * Cquh u1 u2 h) = 0 ∧
    haarQuad2 (fun u1 u2 => rhoP u1 u2 * Cdhku u1 u2) = -(3 : F) * eps1 * eps2 / 64 ∧
    haarQuad2 (fun u1 u2 => LdhkRho u1 u2 * W4u u1 u2) = haarQuad2 (fun u1 u2 => rhoP u1 u2 * Cdhku u1 u2) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [haarQuad2, haarQuad, e0, e1, e2, e3, Quat.neg, Quat.tr2, eighth]; grind
  · simp [haarQuad2, haarQuad, e0, e1, e2, e3, Quat.neg, Quat.mul, Quat.tr2, eighth]; grind
  · simp [haarQuad2, haarQuad, e0, e1, e2, e3, Quat.neg, Quat.mul, Quat.conj, Quat.tr2, eighth]; grind
  · simp only [haarQuad3]
    have hinner : ∀ u1 u2 : Quat F,
        haarQuad (fun h => (1 + eps1 * u1.tr2) * (1 + eps2 * u2.tr2) *
          (Quat.mul (Quat.mul (Quat.mul h.conj u1) h.conj) u2.conj).tr2) =
        (1 + eps1 * u1.tr2) * (1 + eps2 * u2.tr2) * (-half * (Quat.mul u1 u2).tr2) := by
      intro u1 u2
      have hc := (two_petal_obstruction_Cq_collapse u1 u2).1
      simp only [haarQuad] at hc ⊢
      grind
    simp only [hinner]
    simp [haarQuad, e0, e1, e2, e3, Quat.neg, Quat.mul, Quat.tr2, half, eighth]; grind
  · simp only [haarQuad3]
    have hinner : ∀ u1 u2 : Quat F,
        haarQuad (fun h => (1 + eps1 * u1.tr2) * (1 + eps2 * u2.tr2) *
          (-quarter * (Quat.mul u1 u2).tr2 - half * (Quat.mul (Quat.mul (Quat.mul h.conj u1) h.conj) u2.conj).tr2)) = 0 := by
      intro u1 u2
      have hc := (two_petal_obstruction_Cq_collapse u1 u2).2
      simp only [haarQuad] at hc ⊢
      grind
    simp only [hinner]
    simp [haarQuad, eighth]; grind
  · simp [haarQuad2, haarQuad, e0, e1, e2, e3, Quat.neg, Quat.mul, Quat.conj, Quat.tr2, half, quarter, eighth]; grind
  · simp [haarQuad2, haarQuad, e0, e1, e2, e3, Quat.neg, pauliX1, pauliX2, pauliX3, Quat.mul, Quat.conj, Quat.tr2, half, quarter, eighth]; grind

/-- Theorem 31 (Single-Product Polynomial Ward Collapse Witness):
    For `rho_sp(x, y) = 1 + eps * tr_2(x y)`, both the four-edge compensated Ward LHS
    and RHS evaluate identically to `0 = 0`, and `E[rho_sp * C_DHK] = 0`. -/
theorem witness_single_product_ward_collapse (eps : F) :
    let W4xy := fun (x y : Quat F) => (Quat.mul x y).tr2
    let WqRevxy := fun (x y : Quat F) => (Quat.mul x y.conj).tr2
    let Cqxy := fun (x y : Quat F) => -quarter * W4xy x y - half * WqRevxy x y
    let rhoSP := fun (x y : Quat F) => 1 + eps * W4xy x y
    let Cdhkxyh := fun (x y h : Quat F) =>
      -quarter * W4xy x y - half * (Quat.mul (Quat.mul (Quat.mul h x) h) y.conj).tr2
    haarQuad2 (fun x y => rhoSP x y) = 1 ∧
    haarQuad2 (fun x y => (eps * Cqxy x y) * W4xy x y) = 0 ∧
    haarQuad2 (fun x y => rhoSP x y * Cqxy x y) = 0 ∧
    haarQuad3 (fun x y h => rhoSP x y * Cdhkxyh x y h) = 0 := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp [haarQuad2, haarQuad, e0, e1, e2, e3, Quat.neg, Quat.mul, Quat.tr2, eighth]; grind
  · simp [haarQuad2, haarQuad, e0, e1, e2, e3, Quat.neg, Quat.mul, Quat.conj, Quat.tr2, half, quarter, eighth]; grind
  · simp [haarQuad2, haarQuad, e0, e1, e2, e3, Quat.neg, Quat.mul, Quat.conj, Quat.tr2, half, quarter, eighth]; grind
  · simp only [haarQuad3]
    have hinner : ∀ x y : Quat F,
        haarQuad (fun h => (1 + eps * (Quat.mul x y).tr2) *
          (-quarter * (Quat.mul x y).tr2 - half * (Quat.mul (Quat.mul (Quat.mul h x) h) y.conj).tr2)) = 0 := by
      intro x y
      have hc := (orthogonal_collapse_Cdhk_given_quotient x y).2
      simp only [haarQuad] at hc ⊢
      grind
    simp only [hinner]
    simp [haarQuad, eighth]; grind

/-- Theorem 32 (Exact Geodesic Discrepancy Law along `h = (c, s, 0, 0)` with `c^2 + s^2 = 1`):
    At `alpha = beta = v0 = v1 = I`, `C_q = -3/4`, `C_DHK = 1/4 - c^2`, and `C_q - C_DHK = -s^2`,
    vanishing iff `s = 0` (`h = ±I`) and attaining its minimum `-1` at `c = 0, s = ±1`. -/
theorem geodesic_discrepancy_law (c s : F) (hunit : c * c + s * s = 1) :
    let h : Quat F := ⟨c, s, 0, 0⟩
    let a : FourEdge F := ⟨Quat.one, h, Quat.one, h⟩
    a.IsSU2 ∧
    WdhkRev Quat.one Quat.one a = c * c - s * s ∧
    opCq Quat.one Quat.one a = -(3 : F) / 4 ∧
    opCdhk Quat.one Quat.one a = (1 : F) / 4 - c * c ∧
    opCq Quat.one Quat.one a - opCdhk Quat.one Quat.one a = -(s * s) := by
  dsimp only
  have ha : (⟨Quat.one, ⟨c, s, 0, 0⟩, Quat.one, ⟨c, s, 0, 0⟩⟩ : FourEdge F).IsSU2 := by
    simp [FourEdge.IsSU2, IsUnit, Quat.normSq, Quat.one]; grind
  have hW4 : W4Dir Quat.one Quat.one ⟨Quat.one, ⟨c, s, 0, 0⟩, Quat.one, ⟨c, s, 0, 0⟩⟩ = 1 := by
    simp [W4Dir, W4, Quat.one, Quat.conj, Quat.mul, Quat.tr2]; grind
  have hWq : WqRev Quat.one Quat.one ⟨Quat.one, ⟨c, s, 0, 0⟩, Quat.one, ⟨c, s, 0, 0⟩⟩ = 1 := by
    simp [WqRev, rQuot, Quat.one, Quat.conj, Quat.mul, Quat.tr2]; grind
  have hWdhk : WdhkRev Quat.one Quat.one ⟨Quat.one, ⟨c, s, 0, 0⟩, Quat.one, ⟨c, s, 0, 0⟩⟩ = c * c - s * s := by
    simp [WdhkRev, Quat.one, Quat.conj, Quat.mul, Quat.tr2]; grind
  have hCq := (opCq_pauli_closure Quat.one Quat.one ⟨Quat.one, ⟨c, s, 0, 0⟩, Quat.one, ⟨c, s, 0, 0⟩⟩ ha).1
  have hCdhk := (opCdhk_pauli_closure Quat.one Quat.one ⟨Quat.one, ⟨c, s, 0, 0⟩, Quat.one, ⟨c, s, 0, 0⟩⟩).1
  rw [hW4, hWq] at hCq
  rw [hW4, hWdhk] at hCdhk
  refine ⟨ha, hWdhk, ?_, ?_, ?_⟩
  · rw [hCq]; simp [half, quarter]; grind
  · rw [hCdhk]; simp [half, quarter]; grind
  · rw [hCq, hCdhk]; simp [half, quarter]; grind

end SymplecticHaarAndCollapse

end Su2CrossingDescent
