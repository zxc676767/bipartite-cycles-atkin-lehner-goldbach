/-
Paper 6, Module 4: Split O(2,2) Gram-Matrix Cycle Encoding, 5x5 Bordered Schur
Determinant Formula for N_{Kuz}, Level-1 Sp_4(Z) Cartan (+1, +2) Kloosterman
Factorization, (3,3) Eight-Prime Sparsity Wall, and Steinberg-Jacobi Parity
Trilemma (Theorem 1.7).

Formalizes Theorem 1.7 of Paper 6 in Lean 4 v4.15.0 + Mathlib4 v4.15.0 strictly
from ZFC (`{propext, Classical.choice, Quot.sound}`).
-/
import GoldbachZfcReduction.Paper6HaarAndCycles
import GoldbachZfcReduction.Paper6NormalCoordAndAtkinLehner
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

open scoped BigOperators Matrix

namespace GoldbachZfcReduction

/-
================================================================================
Section 4.1: Theorem 1.7(1) -- Split O(2,2) Gram-Matrix Cycle Encoding and
Prime-Separated 5x5 Bordered Schur Determinant Formula for N_{Kuz}
================================================================================
-/

/-- Split `O(2, 2)` quadratic form `Q_{2,2}(X) = det(X)` on `M₂(R)`. -/
def splitO22Quad {R : Type*} [CommRing R] (X : Matrix (Fin 2) (Fin 2) R) : R :=
  Matrix.det X

/-- Explicit `2 × 2` adjugate formula `adj([[a, b], [c, d]]) = [[d, -b], [-c, a]]`, proved equal to
Mathlib's `Matrix.adjugate`. -/
def mat2x2Adjugate {R : Type*} [CommRing R] (X : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin 2) (Fin 2) R :=
  mat2x2 (X 1 1) (- X 0 1) (- X 1 0) (X 0 0)

theorem mat2x2Adjugate_eq_adjugate {R : Type*} [CommRing R] (X : Matrix (Fin 2) (Fin 2) R) :
    mat2x2Adjugate X = Matrix.adjugate X := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [mat2x2Adjugate, mat2x2, Matrix.adjugate_fin_two]

private lemma mat2x2_trace {R : Type*} [AddCommMonoid R] (a b c d : R) :
    Matrix.trace (mat2x2 a b c d) = a + d := by
  simp [Matrix.trace, Fin.sum_univ_two, mat2x2]

/-- Split `O(2, 2)` bilinear pairing `⟨X, Y⟩ = Tr(X * Y^{adj})` on `M₂(R)`. -/
def splitO22Pair {R : Type*} [CommRing R] (X Y : Matrix (Fin 2) (Fin 2) R) : R :=
  Matrix.trace (X * Matrix.adjugate Y)

/-- Doubled split `O(2, 2)` Gram matrix `2 G_{Q_{2,2}}(X, Y) = [[2 Q(X), ⟨X, Y⟩], [⟨X, Y⟩, 2 Q(Y)]]`
over any commutative ring `R`. -/
def splitO22DoubledGram {R : Type*} [CommRing R] (X Y : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin 2) (Fin 2) R :=
  mat2x2 (2 * splitO22Quad X) (splitO22Pair X Y)
    (splitO22Pair X Y) (2 * splitO22Quad Y)

/-- Rational/real split `O(2, 2)` Gram matrix
`G_{Q_{2,2}}(X, Y) = [[Q(X), (1/2)⟨X, Y⟩], [(1/2)⟨X, Y⟩, Q(Y)]]`. -/
noncomputable def splitO22Gram (X Y : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  mat2x2 (splitO22Quad X) (((1 : ℝ) / 2) * splitO22Pair X Y)
    (((1 : ℝ) / 2) * splitO22Pair X Y) (splitO22Quad Y)

/-- Theorem 1.7(1a), equation `(1.20a)`: Split `O(2, 2)` Gram-matrix encoding of any closed
4-cycle `a₁ k₁ + b₁ k₂ = 2N`, `a₂ k₁' + b₂ k₂ = 2N`, `a₃ k₁' + b₃ k₂' = 2N`,
`a₄ k₁ + b₄ k₂' = 2N` with `Δ₄ = a₁ b₂ a₃ b₄ - b₁ a₂ b₃ a₄ = 2N ℓ` (`2N ≠ 0`):
for `v₁ = [[a₁ b₄, a₂ b₃], [a₄ b₁, a₃ b₂]]` and `v₂ = [[0, 0], [a₄ - a₁, a₃ - a₂]]`,
1. `Q_{2,2}(v₁) = det(v₁) = 2N ℓ` and `Q_{2,2}(v₂) = det(v₂) = 0`;
2. `⟨v₁, v₂⟩ = Tr(v₁ v₂^{adj}) = a₁ b₄ (a₃ - a₂) + b₃ a₂ (a₁ - a₄) = k₂ ℓ`;
3. `Ψ̃₂ = a₃ b₄ (b₂ - b₁) + a₂ b₁ (b₄ - b₃) = k₁ ℓ`;
4. `2 G_{Q_{2,2}}(v₁, v₂) = [[2 (2N ℓ), k₂ ℓ], [k₂ ℓ, 0]]` (and over `ℝ`,
   `G_{Q_{2,2}}(v₁, v₂) = ℓ • [[2N, (1/2) k₂], [(1/2) k₂, 0]]`);
5. Isotropic square discriminant `- det(2 G_{Q_{2,2}}(v₁, v₂)) = (k₂ ℓ)² ≥ 0`. -/
theorem paper6_thm1_7_split_o22_gram_cycle_identity
    {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ k₁ k₁' k₂ k₂' twoN ℓ : ℤ}
    (htwoN : twoN ≠ 0)
    (he1 : a₁ * k₁ + b₁ * k₂ = twoN)
    (he2 : a₂ * k₁' + b₂ * k₂ = twoN)
    (he3 : a₃ * k₁' + b₃ * k₂' = twoN)
    (he4 : a₄ * k₁ + b₄ * k₂' = twoN)
    (hΔ : a₁ * b₂ * a₃ * b₄ - b₁ * a₂ * b₃ * a₄ = twoN * ℓ) :
    let v₁ : Matrix (Fin 2) (Fin 2) ℤ := mat2x2 (a₁ * b₄) (a₂ * b₃) (a₄ * b₁) (a₃ * b₂)
    let v₂ : Matrix (Fin 2) (Fin 2) ℤ := mat2x2 0 0 (a₄ - a₁) (a₃ - a₂)
    let v₁R : Matrix (Fin 2) (Fin 2) ℝ :=
      mat2x2 ((a₁ * b₄ : ℤ) : ℝ) ((a₂ * b₃ : ℤ) : ℝ)
        ((a₄ * b₁ : ℤ) : ℝ) ((a₃ * b₂ : ℤ) : ℝ)
    let v₂R : Matrix (Fin 2) (Fin 2) ℝ :=
      mat2x2 0 0 (((a₄ - a₁ : ℤ) : ℝ)) (((a₃ - a₂ : ℤ) : ℝ))
    splitO22Quad v₁ = twoN * ℓ ∧
    splitO22Quad v₂ = 0 ∧
    splitO22Pair v₁ v₂ = a₁ * b₄ * (a₃ - a₂) + b₃ * a₂ * (a₁ - a₄) ∧
    splitO22Pair v₁ v₂ = k₂ * ℓ ∧
    a₃ * b₄ * (b₂ - b₁) + a₂ * b₁ * (b₄ - b₃) = k₁ * ℓ ∧
    splitO22DoubledGram v₁ v₂ = mat2x2 (2 * (twoN * ℓ)) (k₂ * ℓ) (k₂ * ℓ) 0 ∧
    splitO22Gram v₁R v₂R =
      (ℓ : ℝ) • mat2x2 (twoN : ℝ) (((1 : ℝ) / 2) * (k₂ : ℝ))
        (((1 : ℝ) / 2) * (k₂ : ℝ)) 0 ∧
    - Matrix.det (splitO22DoubledGram v₁ v₂) = (k₂ * ℓ) ^ 2 := by
  intro v₁ v₂ v₁R v₂R
  have hqv1 : splitO22Quad v₁ = twoN * ℓ := by
    unfold splitO22Quad
    rw [Matrix.det_fin_two]
    dsimp only [v₁, mat2x2, Matrix.of_apply]
    norm_num
    linear_combination hΔ
  have hqv2 : splitO22Quad v₂ = 0 := by
    unfold splitO22Quad
    rw [Matrix.det_fin_two]
    dsimp only [v₂, mat2x2, Matrix.of_apply]
    norm_num
  have hpair_poly : splitO22Pair v₁ v₂ = a₁ * b₄ * (a₃ - a₂) + b₃ * a₂ * (a₁ - a₄) := by
    unfold splitO22Pair
    rw [← mat2x2Adjugate_eq_adjugate]
    have hadj : mat2x2Adjugate v₂ = mat2x2 (a₃ - a₂) 0 (- (a₄ - a₁)) 0 := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [mat2x2Adjugate, v₂, mat2x2]
    rw [hadj]
    dsimp only [v₁]
    rw [mat2x2_mul, mat2x2_trace]
    ring
  -- Reuse `paper6_thm1_2_psi_phi_cramer_identities` from Module 1 (`k₂ Δ₄ = 2N Ψ₁`, `k₁ Δ₄ = 2N Φ₁`)
  have hcramer :=
    paper6_thm1_2_psi_phi_cramer_identities a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ k₁ k₁' k₂ k₂' twoN
      he1 he2 he3 he4
  have hk2_clean :
      twoN * (a₁ * b₄ * (a₃ - a₂) + b₃ * a₂ * (a₁ - a₄)) = twoN * (k₂ * ℓ) := by
    have hpsi1 := hcramer.2.2.2.2.1
    unfold delta4 cyclePsi1 at hpsi1
    linear_combination - hpsi1 + k₂ * hΔ
  have hpair_k2 : splitO22Pair v₁ v₂ = k₂ * ℓ := by
    rw [hpair_poly]
    exact mul_left_cancel₀ htwoN hk2_clean
  have hk1_clean :
      twoN * (a₃ * b₄ * (b₂ - b₁) + a₂ * b₁ * (b₄ - b₃)) = twoN * (k₁ * ℓ) := by
    have hphi1 := hcramer.2.2.2.2.2.2.1
    unfold delta4 cyclePhi1 at hphi1
    linear_combination - hphi1 + k₁ * hΔ
  have hpsi2_k1 : a₃ * b₄ * (b₂ - b₁) + a₂ * b₁ * (b₄ - b₃) = k₁ * ℓ :=
    mul_left_cancel₀ htwoN hk1_clean
  have hdgram :
      splitO22DoubledGram v₁ v₂ = mat2x2 (2 * (twoN * ℓ)) (k₂ * ℓ) (k₂ * ℓ) 0 := by
    unfold splitO22DoubledGram
    rw [hqv1, hqv2, hpair_k2, mul_zero]
  have hrgram :
      splitO22Gram v₁R v₂R =
        (ℓ : ℝ) • mat2x2 (twoN : ℝ) (((1 : ℝ) / 2) * (k₂ : ℝ))
          (((1 : ℝ) / 2) * (k₂ : ℝ)) 0 := by
    have hqv1R : splitO22Quad v₁R = ((twoN * ℓ : ℤ) : ℝ) := by
      unfold splitO22Quad
      rw [Matrix.det_fin_two]
      dsimp only [v₁R, mat2x2, Matrix.of_apply]
      norm_num
      have hcast : ((a₁ * b₂ * a₃ * b₄ - b₁ * a₂ * b₃ * a₄ : ℤ) : ℝ) = ((twoN * ℓ : ℤ) : ℝ) :=
        congrArg Int.cast hΔ
      push_cast at hcast ⊢
      linarith
    have hqv2R : splitO22Quad v₂R = 0 := by
      unfold splitO22Quad
      rw [Matrix.det_fin_two]
      dsimp only [v₂R, mat2x2, Matrix.of_apply]
      norm_num
    have hpairR : splitO22Pair v₁R v₂R = ((k₂ * ℓ : ℤ) : ℝ) := by
      unfold splitO22Pair
      rw [← mat2x2Adjugate_eq_adjugate]
      have hadjR : mat2x2Adjugate v₂R =
          mat2x2 (((a₃ - a₂ : ℤ) : ℝ)) 0 (- (((a₄ - a₁ : ℤ) : ℝ))) 0 := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [mat2x2Adjugate, v₂R, mat2x2]
      rw [hadjR]
      dsimp only [v₁R]
      rw [mat2x2_mul, mat2x2_trace]
      have hpsi_eq : a₁ * b₄ * (a₃ - a₂) + b₃ * a₂ * (a₁ - a₄) = k₂ * ℓ := by
        rw [← hpair_poly, hpair_k2]
      have hcast := congrArg (Int.cast : ℤ → ℝ) hpsi_eq
      push_cast at hcast ⊢
      linarith
    unfold splitO22Gram
    rw [hqv1R, hqv2R, hpairR, smul_mat2x2]
    push_cast
    have h1 : (ℓ : ℝ) * (twoN : ℝ) = (twoN : ℝ) * (ℓ : ℝ) := mul_comm _ _
    have h2 : (1 / 2 : ℝ) * ((k₂ : ℝ) * (ℓ : ℝ)) = (ℓ : ℝ) * ((1 / 2 : ℝ) * (k₂ : ℝ)) := by ring
    have h3 : (ℓ : ℝ) * 0 = 0 := mul_zero _
    rw [h1, h2, h3]
  have hdisc : - Matrix.det (splitO22DoubledGram v₁ v₂) = (k₂ * ℓ) ^ 2 := by
    rw [hdgram, Matrix.det_fin_two]
    dsimp only [mat2x2, Matrix.of_apply]
    norm_num
    ring
  exact ⟨hqv1, hqv2, hpair_poly, hpair_k2, hpsi2_k1, hdgram, hrgram, hdisc⟩

/-- The `5 × 5` prime-separated bordered Schur matrix
`[[a₁, 0, 0, 0, b₄^*], [0, a₂, 0, 0, -b₃^*], [0, 0, a₃, 0, b₃^*], [0, 0, 0, a₄, -b₄^*], [1, 1, 1, 1, 0]]`
from Theorem 1.7(1), equation `(1.20b)`. -/
def kuznetsovBorderedMatrix {R : Type*} [CommRing R] (a₁ a₂ a₃ a₄ b₃s b₄s : R) :
    Matrix (Fin 5) (Fin 5) R :=
  Matrix.of fun i j =>
    if i.val = 0 then
      if j.val = 0 then a₁ else if j.val = 4 then b₄s else 0
    else if i.val = 1 then
      if j.val = 1 then a₂ else if j.val = 4 then - b₃s else 0
    else if i.val = 2 then
      if j.val = 2 then a₃ else if j.val = 4 then b₃s else 0
    else if i.val = 3 then
      if j.val = 3 then a₄ else if j.val = 4 then - b₄s else 0
    else
      if j.val < 4 then 1 else 0

private lemma kuznetsovBorderedMatrix_det
    {R : Type*} [CommRing R] (x₁ x₂ x₃ x₄ y₃ y₄ : R) :
    Matrix.det (kuznetsovBorderedMatrix x₁ x₂ x₃ x₄ y₃ y₄) =
      x₂ * x₃ * (x₁ - x₄) * y₄ + x₁ * x₄ * (x₃ - x₂) * y₃ := by
  set M := kuznetsovBorderedMatrix x₁ x₂ x₃ x₄ y₃ y₄
  have hr00 : M 0 0 = x₁ := rfl
  have hr01 : M 0 1 = 0 := rfl
  have hr02 : M 0 2 = 0 := rfl
  have hr03 : M 0 3 = 0 := rfl
  have hr04 : M 0 4 = y₄ := rfl
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_five, hr00, hr01, hr02, hr03, hr04]
  simp only [mul_zero, zero_mul, add_zero, zero_add]
  set M₁ := M.submatrix Fin.succ (Fin.succAbove 0)
  set M₂ := M.submatrix Fin.succ (Fin.succAbove 4)
  have h1_0 : M₁ 0 0 = x₂ := rfl
  have h1_1 : M₁ 0 1 = 0 := rfl
  have h1_2 : M₁ 0 2 = 0 := rfl
  have h1_3 : M₁ 0 3 = - y₃ := rfl
  have h2_0 : M₂ 0 0 = 0 := rfl
  have h2_1 : M₂ 0 1 = x₂ := rfl
  have h2_2 : M₂ 0 2 = 0 := rfl
  have h2_3 : M₂ 0 3 = 0 := rfl
  rw [Matrix.det_succ_row_zero M₁, Matrix.det_succ_row_zero M₂,
    Fin.sum_univ_four, Fin.sum_univ_four,
    h1_0, h1_1, h1_2, h1_3, h2_0, h2_1, h2_2, h2_3]
  simp only [mul_zero, zero_mul, add_zero, zero_add]
  set N₁ := M₁.submatrix Fin.succ (Fin.succAbove 0)
  set N₂ := M₁.submatrix Fin.succ (Fin.succAbove 3)
  set N₃ := M₂.submatrix Fin.succ (Fin.succAbove 1)
  have e1 : N₁ 0 0 = x₃ := rfl
  have e2 : N₁ 0 1 = 0 := rfl
  have e3 : N₁ 0 2 = y₃ := rfl
  have e4 : N₁ 1 0 = 0 := rfl
  have e5 : N₁ 1 1 = x₄ := rfl
  have e6 : N₁ 1 2 = - y₄ := rfl
  have e7 : N₁ 2 0 = 1 := rfl
  have e8 : N₁ 2 1 = 1 := rfl
  have e9 : N₁ 2 2 = 0 := rfl
  have f1 : N₂ 0 0 = 0 := rfl
  have f2 : N₂ 0 1 = x₃ := rfl
  have f3 : N₂ 0 2 = 0 := rfl
  have f4 : N₂ 1 0 = 0 := rfl
  have f5 : N₂ 1 1 = 0 := rfl
  have f6 : N₂ 1 2 = x₄ := rfl
  have f7 : N₂ 2 0 = 1 := rfl
  have f8 : N₂ 2 1 = 1 := rfl
  have f9 : N₂ 2 2 = 1 := rfl
  have g1 : N₃ 0 0 = 0 := rfl
  have g2 : N₃ 0 1 = x₃ := rfl
  have g3 : N₃ 0 2 = 0 := rfl
  have g4 : N₃ 1 0 = 0 := rfl
  have g5 : N₃ 1 1 = 0 := rfl
  have g6 : N₃ 1 2 = x₄ := rfl
  have g7 : N₃ 2 0 = 1 := rfl
  have g8 : N₃ 2 1 = 1 := rfl
  have g9 : N₃ 2 2 = 1 := rfl
  rw [Matrix.det_fin_three N₁, Matrix.det_fin_three N₂, Matrix.det_fin_three N₃]
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9,
    f1, f2, f3, f4, f5, f6, f7, f8, f9,
    g1, g2, g3, g4, g5, g6, g7, g8, g9]
  have hv5_4 : ((4 : Fin 5) : ℕ) = 4 := rfl
  have hv4_3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  simp only [Fin.val_zero, Fin.val_one, hv5_4, hv4_3]
  norm_num
  ring

/-- Theorem 1.7(1b), equation `(1.20b)`: Over every commutative ring `R`, the `5 × 5` bordered
matrix `kuznetsovBorderedMatrix a₁ a₂ a₃ a₄ b₃^* b₄^*` has determinant identically equal to
`a₂ a₃ (a₁ - a₄) b₄^* + a₁ a₄ (a₃ - a₂) b₃^* = N_{Kuz}(b₃^*, b₄^*; a₁, a₂, a₃, a₄)`. -/
theorem paper6_thm1_7_bordered_5x5_schur_det_eq_nkuz
    {R : Type*} [CommRing R] (a₁ a₂ a₃ a₄ b₃s b₄s : R) :
    Matrix.det (kuznetsovBorderedMatrix a₁ a₂ a₃ a₄ b₃s b₄s) =
      a₂ * a₃ * (a₁ - a₄) * b₄s + a₁ * a₄ * (a₃ - a₂) * b₃s ∧
    (∀ (A₁ A₂ A₃ A₄ B₃ B₄ : ℤ),
      Matrix.det (kuznetsovBorderedMatrix A₁ A₂ A₃ A₄ B₃ B₄) =
        kuznetsovDualPoly B₃ B₄ A₁ A₂ A₃ A₄) := by
  refine ⟨kuznetsovBorderedMatrix_det a₁ a₂ a₃ a₄ b₃s b₄s, ?_⟩
  intro A₁ A₂ A₃ A₄ B₃ B₄
  rw [kuznetsovBorderedMatrix_det]
  rfl

/-
================================================================================
Section 4.2: Theorem 1.7(2) -- Level-1 Sp_4(Z) Cartan (+1, +2) Twist Exponents,
Symplectic Unipotent Preservation, and Long-Element Kloosterman Factorization
================================================================================
-/

/-- The `C₂` Cartan matrix `A_{C₂} = [[2, -1], [-2, 2]]` of `Sp₄(ℤ)`. -/
def sp4CartanMatrix : Matrix (Fin 2) (Fin 2) ℤ :=
  mat2x2 2 (-1) (-2) 2

/-- The `4 × 4` anti-diagonal symplectic form `J₄` of `Sp₄(R)` (`[[0,0,0,1],[0,0,1,0],[0,-1,0,0],[-1,0,0,0]]`). -/
def sp4FormJ4 {R : Type*} [CommRing R] : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun i j =>
    if i.val = 0 ∧ j.val = 3 then 1
    else if i.val = 1 ∧ j.val = 2 then 1
    else if i.val = 2 ∧ j.val = 1 then -1
    else if i.val = 3 ∧ j.val = 0 then -1
    else 0

/-- The `4 × 4` maximal unipotent parameterization `n(x, y, z, u)` of `Sp₄(R)` from Section 8 of
Paper 6: `[[1, x, z, u], [0, 1, y, z - x y], [0, 0, 1, -x], [0, 0, 0, 1]]`. -/
def sp4Unipotent {R : Type*} [CommRing R] (x y z u : R) : Matrix (Fin 4) (Fin 4) R :=
  Matrix.of fun i j =>
    if i.val = 0 then
      if j.val = 0 then 1 else if j.val = 1 then x else if j.val = 2 then z else u
    else if i.val = 1 then
      if j.val = 1 then 1 else if j.val = 2 then y else if j.val = 3 then z - x * y else 0
    else if i.val = 2 then
      if j.val = 2 then 1 else if j.val = 3 then - x else 0
    else
      if j.val = 3 then 1 else 0

/-- Theorem 1.7(2a):
1. Strictly positive `C₂` Cartan off-diagonal twist exponents `-A_{0,1} = +1`, `-A_{1,0} = +2`
   and `det A_{C₂} = 2`.
2. Exact symplectic invariance `n(x, y, z, u)ᵀ J₄ n(x, y, z, u) = J₄` over every commutative ring.
3. Long Bruhat cell integrality congruences `A₁ A₂ ≡ c₂ (mod c₁)` and `B₁ B₂ ≡ c₁² (mod c₂)`. -/
theorem paper6_thm1_7_sp4_cartan_and_bruhat_integrality :
    (- sp4CartanMatrix 0 1 = 1 ∧
     - sp4CartanMatrix 1 0 = 2 ∧
     Matrix.det sp4CartanMatrix = 2) ∧
    (∀ {R : Type*} [CommRing R] (x y z u : R),
      (sp4Unipotent x y z u).transpose * sp4FormJ4 * sp4Unipotent x y z u = sp4FormJ4) ∧
    (∀ {c₁ c₂ : ℕ} {A₁ A₂ B₁ B₂ w₁ C₂ : ℤ},
      (c₁ : ℤ) ∣ (A₁ * A₂ - (c₂ : ℤ)) →
      ((c₁ : ℤ) * (c₂ : ℤ)) ∣ ((c₁ : ℤ) ^ 2 - B₁ * B₂ - w₁ * C₂ * (c₂ : ℤ)) →
      A₁ * A₂ ≡ (c₂ : ℤ) [ZMOD (c₁ : ℤ)] ∧ B₁ * B₂ ≡ ((c₁ : ℤ) ^ 2) [ZMOD (c₂ : ℤ)]) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨by decide, by decide, ?_⟩
    rw [Matrix.det_fin_two]
    decide
  · intro R _ x y z u
    have hv4_3 : (3 : Fin 4).val = 3 := rfl
    have hmk2 : (⟨2, by decide⟩ : Fin 4).val = 2 := rfl
    have hmk3 : (⟨3, by decide⟩ : Fin 4).val = 3 := rfl
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
      sp4Unipotent, sp4FormJ4, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two, hv4_3]
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.val_zero, Fin.val_one, Fin.val_two,
        hv4_3, hmk2, hmk3] <;>
      norm_num <;>
      ring
  · intro c₁ c₂ A₁ A₂ B₁ B₂ w₁ C₂ hd1 hd2
    constructor
    · rw [Int.modEq_iff_dvd]
      rcases hd1 with ⟨q₁, hq₁⟩
      exact ⟨- q₁, by linarith⟩
    · rw [Int.modEq_iff_dvd]
      rcases hd2 with ⟨q₂, hq₂⟩
      refine ⟨(c₁ : ℤ) * q₂ + w₁ * C₂, ?_⟩
      linarith

/-- Level-1 `Sp₄(ℤ)` long-element Bruhat Kloosterman sum defined directly over the congruence
variety `{(A₁, A₂, B₁, B₂) ∈ (ℤ/c₁ℤ)² × (ℤ/c₂ℤ)² : A₁ A₂ ≡ c₂ (mod c₁) ∧ B₁ B₂ ≡ c₁² (mod c₂)}`. -/
noncomputable def sp4KloostermanSum
    (c₁ c₂ : ℕ) [NeZero c₁] [NeZero c₂]
    (m₁ m₂ n₁ n₂ : ℤ) : ℂ :=
  ∑ p ∈ (Finset.univ : Finset ((ZMod c₁ × ZMod c₁) × (ZMod c₂ × ZMod c₂))).filter
      (fun p => p.1.1 * p.1.2 = (c₂ : ZMod c₁) ∧ p.2.1 * p.2.2 = ((c₁ : ZMod c₂) ^ 2)),
    eZMod c₁ ((m₁ : ZMod c₁) * p.1.1 + (n₁ : ZMod c₁) * p.1.2) *
    eZMod c₂ ((m₂ : ZMod c₂) * p.2.1 + (n₂ : ZMod c₂) * p.2.2)

/-- Helper: bijection between `{(x, y) ∈ (ZMod c)² : x * y = u}` and `(ZMod c)ˣ` whenever
`u : (ZMod c)ˣ` is a unit, mapping `v ↦ (v, u * v⁻¹)`. -/
private lemma zmod_hyperbola_sum_eq_kloosterman
    {c : ℕ} [NeZero c] (u : (ZMod c)ˣ) (m n : ZMod c) :
    (∑ q ∈ (Finset.univ : Finset (ZMod c × ZMod c)).filter
        (fun q => q.1 * q.2 = (u : ZMod c)),
      eZMod c (m * q.1 + n * q.2)) =
    kloostermanSum c m (n * (u : ZMod c)) := by
  unfold kloostermanSum
  symm
  refine Finset.sum_bij
    (fun (v : (ZMod c)ˣ) _ => ((v : ZMod c), (u : ZMod c) * ((v⁻¹ : (ZMod c)ˣ) : ZMod c)))
    ?_ ?_ ?_ ?_
  · intro v _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    calc
      (v : ZMod c) * ((u : ZMod c) * ((v⁻¹ : (ZMod c)ˣ) : ZMod c))
        = ((v : ZMod c) * ((v⁻¹ : (ZMod c)ˣ) : ZMod c)) * (u : ZMod c) := by ring
      _ = (u : ZMod c) := by rw [Units.mul_inv, one_mul]
  · intro v₁ _ v₂ _ h
    exact Units.ext (Prod.mk.inj h).1
  · intro q hq
    have hmul : q.1 * q.2 = (u : ZMod c) := (Finset.mem_filter.mp hq).2
    have h1 : q.1 * (q.2 * ((u⁻¹ : (ZMod c)ˣ) : ZMod c)) = 1 := by
      calc
        q.1 * (q.2 * ((u⁻¹ : (ZMod c)ˣ) : ZMod c))
          = (q.1 * q.2) * ((u⁻¹ : (ZMod c)ˣ) : ZMod c) := by ring
        _ = (u : ZMod c) * ((u⁻¹ : (ZMod c)ˣ) : ZMod c) := by rw [hmul]
        _ = 1 := Units.mul_inv u
    let v : (ZMod c)ˣ :=
      ⟨q.1, q.2 * ((u⁻¹ : (ZMod c)ˣ) : ZMod c), h1, by rw [mul_comm]; exact h1⟩
    have hv_inv : ((v⁻¹ : (ZMod c)ˣ) : ZMod c) = q.2 * ((u⁻¹ : (ZMod c)ˣ) : ZMod c) := rfl
    refine ⟨v, Finset.mem_univ _, ?_⟩
    ext
    · rfl
    · dsimp only
      rw [hv_inv]
      calc
        (u : ZMod c) * (q.2 * ((u⁻¹ : (ZMod c)ˣ) : ZMod c))
          = q.2 * ((u : ZMod c) * ((u⁻¹ : (ZMod c)ˣ) : ZMod c)) := by ring
        _ = q.2 := by rw [Units.mul_inv, mul_one]
  · intro v _
    dsimp only
    congr 1
    ring

/-- Theorem 1.7(2b), equation `(1.21)`: Level-1 `Sp₄(ℤ)` long-element Cartan `(+1, +2)`
Kloosterman factorization: for coprime moduli `gcd(c₁, c₂) = 1` and all `(m₁, m₂, n₁, n₂) ∈ ℤ⁴`,
`Kl_{Sp₄}(m₁, m₂, n₁, n₂; c₁, c₂) = S(m₁, n₁ c₂^{+1}; c₁) * S(m₂, n₂ c₁^{+2}; c₂)`. -/
theorem paper6_thm1_7_sp4_kloosterman_cartan_factorization
    {c₁ c₂ : ℕ} [NeZero c₁] [NeZero c₂] (hcop : Nat.Coprime c₁ c₂)
    (m₁ m₂ n₁ n₂ : ℤ) :
    sp4KloostermanSum c₁ c₂ m₁ m₂ n₁ n₂ =
      kloostermanSum c₁ (m₁ : ZMod c₁) ((n₁ : ZMod c₁) * (c₂ : ZMod c₁)) *
      kloostermanSum c₂ (m₂ : ZMod c₂) ((n₂ : ZMod c₂) * ((c₁ : ZMod c₂) ^ 2)) := by
  let uc₂ : (ZMod c₁)ˣ := ZMod.unitOfCoprime c₂ hcop.symm
  let uc₁ : (ZMod c₂)ˣ := ZMod.unitOfCoprime c₁ hcop
  let uc₁_sq : (ZMod c₂)ˣ := uc₁ * uc₁
  have huc₂ : (uc₂ : ZMod c₁) = (c₂ : ZMod c₁) := ZMod.coe_unitOfCoprime c₂ hcop.symm
  have huc₁_sq : (uc₁_sq : ZMod c₂) = ((c₁ : ZMod c₂) ^ 2) := by
    dsimp only [uc₁_sq, uc₁]
    rw [Units.val_mul, ZMod.coe_unitOfCoprime, sq]
  let F₁ : Finset (ZMod c₁ × ZMod c₁) :=
    (Finset.univ : Finset (ZMod c₁ × ZMod c₁)).filter (fun q => q.1 * q.2 = (uc₂ : ZMod c₁))
  let F₂ : Finset (ZMod c₂ × ZMod c₂) :=
    (Finset.univ : Finset (ZMod c₂ × ZMod c₂)).filter (fun q => q.1 * q.2 = (uc₁_sq : ZMod c₂))
  have hfilter_prod :
      (Finset.univ : Finset ((ZMod c₁ × ZMod c₁) × (ZMod c₂ × ZMod c₂))).filter
        (fun p => p.1.1 * p.1.2 = (c₂ : ZMod c₁) ∧ p.2.1 * p.2.2 = ((c₁ : ZMod c₂) ^ 2)) =
      F₁ ×ˢ F₂ := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, F₁, F₂,
      huc₂, huc₁_sq]
  unfold sp4KloostermanSum
  rw [hfilter_prod, Finset.sum_product]
  dsimp only
  rw [← Finset.sum_mul_sum]
  rw [zmod_hyperbola_sum_eq_kloosterman uc₂ (m₁ : ZMod c₁) (n₁ : ZMod c₁),
    zmod_hyperbola_sum_eq_kloosterman uc₁_sq (m₂ : ZMod c₂) (n₂ : ZMod c₂),
    huc₂, huc₁_sq]

/-
================================================================================
Section 4.3: Theorem 1.7(3) -- Asymmetric (3,3) Eight-Prime Sparsity Wall,
Subvariety Parseval Excess, and Steinberg-Jacobi Parity Trilemma
================================================================================
-/

/-- Theorem 1.7(3a-b):
1. Asymmetric `(3, 3)` eight-prime active occupancy exponent `2 - 8 / 3 = -2 / 3`
   (`X² / X^{8/3} = X^{-2/3}` for `X > 0`).
2. Norm/polynomial subvariety Cauchy-Schwarz Parseval excess (`θ ∈ (0, 1)`):
   `(1 - θ / 2) - (1 - θ) = θ / 2 > 0`, `√(X^{1-θ} * X) / X^{1-θ} = X^{θ/2}`, and for `θ ≥ 1/4`
   across `[1/3, 0.451]²`, `2 α₁ + 2 α₂ - 4 θ < max(1 - θ, 1 + α₂ - 2 θ)`. -/
theorem paper6_thm1_7_asymmetric_33_sparsity_and_parseval_excess
    {X θ : ℝ} (hX : 0 < X) (hθ0 : 0 < θ) (_hθ1 : θ < 1) :
    ((2 : ℝ) - (8 : ℝ) / 3 = - ((2 : ℝ) / 3) ∧
     X ^ (2 : ℝ) / X ^ ((8 : ℝ) / 3) = X ^ (- ((2 : ℝ) / 3))) ∧
    ((1 - θ / 2) - (1 - θ) = θ / 2 ∧
     0 < θ / 2 ∧
     Real.sqrt (X ^ (1 - θ) * X) / X ^ (1 - θ) = X ^ (θ / 2)) ∧
    (∀ {α₁ α₂ : ℝ}, (1 : ℝ) / 3 ≤ α₁ → α₁ ≤ α₂ → α₂ ≤ (451 : ℝ) / 1000 →
      (1 : ℝ) / 4 ≤ θ →
      2 * α₁ + 2 * α₂ - 4 * θ < max (1 - θ) (1 + α₂ - 2 * θ)) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨by norm_num, ?_⟩
    rw [← Real.rpow_sub hX]
    norm_num
  · refine ⟨by ring, by linarith, ?_⟩
    have hpos : 0 < X ^ (1 - θ / 2) := Real.rpow_pos_of_pos hX _
    have hprod : X ^ (1 - θ) * X = X ^ (1 - θ / 2) * X ^ (1 - θ / 2) := by
      calc
        X ^ (1 - θ) * X = X ^ (1 - θ) * X ^ (1 : ℝ) := by rw [Real.rpow_one]
        _ = X ^ ((1 - θ) + 1) := (Real.rpow_add hX (1 - θ) 1).symm
        _ = X ^ ((1 - θ / 2) + (1 - θ / 2)) := by congr 1; ring
        _ = X ^ (1 - θ / 2) * X ^ (1 - θ / 2) := Real.rpow_add hX _ _
    rw [hprod, Real.sqrt_mul_self hpos.le, ← Real.rpow_sub hX]
    congr 1
    ring
  · intro α₁ α₂ h1 h12 h2 hθ4
    refine lt_of_lt_of_le ?_ (le_max_right (1 - θ) (1 + α₂ - 2 * θ))
    linarith

/-- Theorem 1.7(3c): Norm-reciprocity and Steinberg-Jacobi parity trilemma:
1. Uncoupled Gaussian/complex field norm conjugation invariance:
   `normSq (z * w) = normSq (z * conj w)` and `‖z * w‖ = ‖z * conj w‖`.
2. Unconditional ZFC Steinberg-Jacobi reciprocity on odd coprime `n₁ + n₂ = 2N`:
   `jacobiSym n₁ n₂ * jacobiSym n₂ n₁ = (-1)^((n₁ / 2) * (n₂ / 2)) = jacobiSym (2N) (n₁ * n₂)`.
3. Identical `+1` triple product across primes and odd composites alike on
   `m₁ k₁ + m₂ k₂ = 2N` (`gcd(2N, m₂) = 1`):
   `jacobiSym (2N) m₂ * jacobiSym m₁ m₂ * jacobiSym k₁ m₂ = 1`.
4. Top-collar Holder exponent conservation (`1/p + 1/q = 1 → c^{1/p} c^{1/q} = c` for `c > 0`)
   and constant root-number derivative erasure `d/ds (log_eps) = 0`. -/
theorem paper6_thm1_7_steinberg_jacobi_parity_invariance :
    (∀ z w : ℂ,
      Complex.normSq (z * w) = Complex.normSq (z * star w) ∧
      ‖z * w‖ = ‖z * star w‖) ∧
    (∀ {n₁ n₂ twoN : ℕ},
      Odd n₁ → Odd n₂ → Nat.Coprime n₁ n₂ → n₁ + n₂ = twoN →
      jacobiSym (n₁ : ℤ) n₂ * jacobiSym (n₂ : ℤ) n₁ =
        (-1 : ℤ) ^ ((n₁ / 2) * (n₂ / 2)) ∧
      jacobiSym (n₁ : ℤ) n₂ * jacobiSym (n₂ : ℤ) n₁ =
        jacobiSym (twoN : ℤ) (n₁ * n₂)) ∧
    (∀ {m₁ k₁ k₂ twoN : ℤ} {m₂ : ℕ},
      m₁ * k₁ + (m₂ : ℤ) * k₂ = twoN → Int.gcd twoN m₂ = 1 →
      jacobiSym twoN m₂ * jacobiSym m₁ m₂ * jacobiSym k₁ m₂ = 1) ∧
    (∀ {c p q : ℝ}, 0 < c → 1 / p + 1 / q = 1 →
      c ^ (1 / p) * c ^ (1 / q) = c) ∧
    (∀ (log_eps s : ℝ), deriv (fun _ : ℝ => log_eps) s = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro z w
    refine ⟨?_, ?_⟩
    · rw [RCLike.star_def, Complex.normSq_mul, Complex.normSq_mul, Complex.normSq_conj]
    · rw [norm_mul, norm_mul, norm_star]
  · intro n₁ n₂ twoN hn₁ hn₂ hcop hsum
    have hgcd21 : Int.gcd (n₂ : ℤ) n₁ = 1 := by
      rw [Int.gcd_natCast_natCast]
      exact hcop.symm
    have hqr :
        jacobiSym (n₁ : ℤ) n₂ * jacobiSym (n₂ : ℤ) n₁ =
          (-1 : ℤ) ^ ((n₁ / 2) * (n₂ / 2)) := by
      rw [jacobiSym.quadratic_reciprocity hn₁ hn₂, mul_assoc, ← sq,
        jacobiSym.sq_one hgcd21, mul_one]
    have hn₁_ne : n₁ ≠ 0 := by
      rintro rfl
      exact Nat.not_odd_zero hn₁
    have hn₂_ne : n₂ ≠ 0 := by
      rintro rfl
      exact Nat.not_odd_zero hn₂
    have hmod1 : (twoN : ℤ) % (n₂ : ℤ) = (n₁ : ℤ) % (n₂ : ℤ) := by
      have h1 : (twoN : ℤ) = (n₁ : ℤ) + (n₂ : ℤ) * 1 := by omega
      rw [h1, Int.add_mul_emod_self_left]
    have hmod2 : (twoN : ℤ) % (n₁ : ℤ) = (n₂ : ℤ) % (n₁ : ℤ) := by
      have h2 : (twoN : ℤ) = (n₂ : ℤ) + (n₁ : ℤ) * 1 := by omega
      rw [h2, Int.add_mul_emod_self_left]
    have hj_prod :
        jacobiSym (n₁ : ℤ) n₂ * jacobiSym (n₂ : ℤ) n₁ =
          jacobiSym (twoN : ℤ) (n₁ * n₂) := by
      rw [← jacobiSym.mod_left' hmod1, ← jacobiSym.mod_left' hmod2,
        mul_comm (jacobiSym (twoN : ℤ) n₂),
        ← jacobiSym.mul_right' (twoN : ℤ) hn₁_ne hn₂_ne]
    exact ⟨hqr, hj_prod⟩
  · intro m₁ k₁ k₂ twoN m₂ heq hgcd
    have hmod : (m₁ * k₁) % (m₂ : ℤ) = twoN % (m₂ : ℤ) := by
      have h1 : m₁ * k₁ = twoN + (m₂ : ℤ) * (- k₂) := by linarith
      rw [h1, Int.add_mul_emod_self_left]
    calc
      jacobiSym twoN m₂ * jacobiSym m₁ m₂ * jacobiSym k₁ m₂
        = jacobiSym twoN m₂ * (jacobiSym m₁ m₂ * jacobiSym k₁ m₂) := by ring
      _ = jacobiSym twoN m₂ * jacobiSym (m₁ * k₁) m₂ := by rw [← jacobiSym.mul_left]
      _ = jacobiSym twoN m₂ * jacobiSym twoN m₂ := by rw [jacobiSym.mod_left' hmod]
      _ = jacobiSym twoN m₂ ^ 2 := (sq _).symm
      _ = 1 := jacobiSym.sq_one hgcd
  · intro c p q hc hpq
    rw [← Real.rpow_add hc, hpq, Real.rpow_one]
  · intro log_eps s
    exact deriv_const s log_eps

end GoldbachZfcReduction
