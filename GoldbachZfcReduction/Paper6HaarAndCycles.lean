/-
Paper 6, Module 1: Finite-Field Shifted Mobius Bijection, 4-Variable Collar Operator Norm,
(Z/qZ)^x Haar Annihilation, and Universal 2r-Cycle Euclidean Divisibility (Theorems 1.1 and 1.2).

Formalizes Theorems 1.1 and 1.2 of Paper 6 in Lean 4 v4.15.0 + Mathlib4 v4.15.0 strictly from ZFC
(`{propext, Classical.choice, Quot.sound}`).
-/
import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.Exponential
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Nat.Factors
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.MeasureTheory.Integral.IntervalIntegral
import Mathlib.NumberTheory.Divisors
import Mathlib.NumberTheory.MulChar.Basic
import Mathlib.NumberTheory.MulChar.Lemmas

open scoped BigOperators Matrix
open MeasureTheory

namespace GoldbachZfcReduction

/-
================================================================================
Section 1.1: Theorem 1.1(1) -- Finite-Field Shifted Mobius Bijection and
One-Sided Non-Negative Comb Sequence
================================================================================
-/

/-- The shifted Mobius fractional-linear map `r ↦ (2N - m₁ r)(2N - m₂ r)⁻¹` over `ZMod p`. -/
noncomputable def shiftedMobiusMap {p : ℕ} (twoN m₁ m₂ r : ZMod p) : ZMod p :=
  (twoN - m₁ * r) * (twoN - m₂ * r)⁻¹

/-- Inverse of the shifted Mobius map on `𝔽_pˣ \ {m₁ m₂⁻¹}`:
`u ↦ 2N (1 - u)(m₁ - u m₂)⁻¹`. -/
noncomputable def shiftedMobiusInv {p : ℕ} (twoN m₁ m₂ u : ZMod p) : ZMod p :=
  twoN * (1 - u) * (m₁ - u * m₂)⁻¹

/-- When `2N, m₁, m₂` are nonzero in `𝔽_p` and `m₁ ≠ m₂`, the two affine roots
`r₁ = 2N m₁⁻¹` and `r₂ = 2N m₂⁻¹` are distinct. -/
theorem paper6_thm1_1_shifted_mobius_roots_ne {p : ℕ} [Fact p.Prime]
    {twoN m₁ m₂ : ZMod p} (hN : twoN ≠ 0) (_hm₁ : m₁ ≠ 0) (_hm₂ : m₂ ≠ 0) (h12 : m₁ ≠ m₂) :
    twoN * m₁⁻¹ ≠ twoN * m₂⁻¹ := by
  intro heq
  have hinv : m₁⁻¹ = m₂⁻¹ := mul_left_cancel₀ hN heq
  exact h12 (inv_injective hinv)

/-- Theorem 1.1(1a): Exact finite-field shifted Mobius bijection between
`𝔽_p \ {2N m₁⁻¹, 2N m₂⁻¹}` and `𝔽_pˣ \ {m₁ m₂⁻¹}`. -/
theorem paper6_thm1_1_shifted_mobius_bijection {p : ℕ} [Fact p.Prime]
    {twoN m₁ m₂ : ZMod p} (hN : twoN ≠ 0) (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0) (h12 : m₁ ≠ m₂) :
    (∀ r : ZMod p, r ≠ twoN * m₁⁻¹ → r ≠ twoN * m₂⁻¹ →
      shiftedMobiusMap twoN m₁ m₂ r ≠ 0 ∧
      shiftedMobiusMap twoN m₁ m₂ r ≠ m₁ * m₂⁻¹ ∧
      shiftedMobiusInv twoN m₁ m₂ (shiftedMobiusMap twoN m₁ m₂ r) = r) ∧
    (∀ u : ZMod p, u ≠ 0 → u ≠ m₁ * m₂⁻¹ →
      shiftedMobiusInv twoN m₁ m₂ u ≠ twoN * m₁⁻¹ ∧
      shiftedMobiusInv twoN m₁ m₂ u ≠ twoN * m₂⁻¹ ∧
      shiftedMobiusMap twoN m₁ m₂ (shiftedMobiusInv twoN m₁ m₂ u) = u) := by
  have hd1 : ∀ r : ZMod p, r ≠ twoN * m₁⁻¹ → twoN - m₁ * r ≠ 0 := by
    intro r hr hzero
    apply hr
    have hmr : m₁ * r = twoN := (sub_eq_zero.mp hzero).symm
    calc
      r = m₁⁻¹ * (m₁ * r) := by rw [← mul_assoc, inv_mul_cancel₀ hm₁, one_mul]
      _ = twoN * m₁⁻¹ := by rw [hmr, mul_comm]
  have hd2 : ∀ r : ZMod p, r ≠ twoN * m₂⁻¹ → twoN - m₂ * r ≠ 0 := by
    intro r hr hzero
    apply hr
    have hmr : m₂ * r = twoN := (sub_eq_zero.mp hzero).symm
    calc
      r = m₂⁻¹ * (m₂ * r) := by rw [← mul_assoc, inv_mul_cancel₀ hm₂, one_mul]
      _ = twoN * m₂⁻¹ := by rw [hmr, mul_comm]
  have hdu : ∀ u : ZMod p, u ≠ m₁ * m₂⁻¹ → m₁ - u * m₂ ≠ 0 := by
    intro u hu hzero
    apply hu
    have hum : u * m₂ = m₁ := (sub_eq_zero.mp hzero).symm
    calc
      u = (u * m₂) * m₂⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hm₂, mul_one]
      _ = m₁ * m₂⁻¹ := by rw [hum]
  constructor
  · intro r hr₁ hr₂
    have h_num := hd1 r hr₁
    have h_den := hd2 r hr₂
    refine ⟨?_, ?_, ?_⟩
    · unfold shiftedMobiusMap
      exact mul_ne_zero h_num (inv_ne_zero h_den)
    · unfold shiftedMobiusMap
      intro heq
      have hmul : (twoN - m₁ * r) * m₂ = m₁ * (twoN - m₂ * r) := by
        have h1 : twoN - m₁ * r = m₁ * m₂⁻¹ * (twoN - m₂ * r) := by
          calc
            twoN - m₁ * r = (twoN - m₁ * r) * (twoN - m₂ * r)⁻¹ * (twoN - m₂ * r) := by
              rw [mul_assoc, inv_mul_cancel₀ h_den, mul_one]
            _ = m₁ * m₂⁻¹ * (twoN - m₂ * r) := by rw [heq]
        calc
          (twoN - m₁ * r) * m₂ = m₁ * m₂⁻¹ * (twoN - m₂ * r) * m₂ := by rw [h1]
          _ = m₁ * (m₂⁻¹ * m₂) * (twoN - m₂ * r) := by ring
          _ = m₁ * (twoN - m₂ * r) := by rw [inv_mul_cancel₀ hm₂, mul_one]
      have hsub : twoN * (m₂ - m₁) = 0 := by
        linear_combination hmul
      rcases mul_eq_zero.mp hsub with hN0 | hm0
      · exact hN hN0
      · exact h12 (sub_eq_zero.mp hm0).symm
    · unfold shiftedMobiusInv shiftedMobiusMap
      have hdiff1 : 1 - (twoN - m₁ * r) * (twoN - m₂ * r)⁻¹ =
          (m₁ - m₂) * r * (twoN - m₂ * r)⁻¹ := by
        calc
          1 - (twoN - m₁ * r) * (twoN - m₂ * r)⁻¹
            = (twoN - m₂ * r) * (twoN - m₂ * r)⁻¹ - (twoN - m₁ * r) * (twoN - m₂ * r)⁻¹ := by
                rw [mul_inv_cancel₀ h_den]
          _ = (m₁ - m₂) * r * (twoN - m₂ * r)⁻¹ := by ring
      have hdiff2 : m₁ - (twoN - m₁ * r) * (twoN - m₂ * r)⁻¹ * m₂ =
          twoN * (m₁ - m₂) * (twoN - m₂ * r)⁻¹ := by
        calc
          m₁ - (twoN - m₁ * r) * (twoN - m₂ * r)⁻¹ * m₂
            = m₁ * ((twoN - m₂ * r) * (twoN - m₂ * r)⁻¹) -
                (twoN - m₁ * r) * m₂ * (twoN - m₂ * r)⁻¹ := by
                rw [mul_inv_cancel₀ h_den]; ring
          _ = twoN * (m₁ - m₂) * (twoN - m₂ * r)⁻¹ := by ring
      have hm12 : m₁ - m₂ ≠ 0 := sub_ne_zero.mpr h12
      rw [hdiff1, hdiff2]
      field_simp [hN, hm12, h_den]
      ring
  · intro u hu0 hu12
    have h_den := hdu u hu12
    have hm12 : m₁ - m₂ ≠ 0 := sub_ne_zero.mpr h12
    refine ⟨?_, ?_, ?_⟩
    · unfold shiftedMobiusInv
      intro heq
      have hmul : (1 - u) * m₁ = m₁ - u * m₂ := by
        have h1 : (1 - u) * (m₁ - u * m₂)⁻¹ = m₁⁻¹ :=
          mul_left_cancel₀ hN (by simpa only [mul_assoc] using heq)
        calc
          (1 - u) * m₁ = (1 - u) * (m₁ - u * m₂)⁻¹ * (m₁ - u * m₂) * m₁ := by
            rw [mul_assoc (1 - u), inv_mul_cancel₀ h_den, mul_one]
          _ = m₁⁻¹ * (m₁ - u * m₂) * m₁ := by rw [h1]
          _ = (m₁⁻¹ * m₁) * (m₁ - u * m₂) := by ring
          _ = m₁ - u * m₂ := by rw [inv_mul_cancel₀ hm₁, one_mul]
      have hsub : u * (m₁ - m₂) = 0 := by linear_combination -hmul
      rcases mul_eq_zero.mp hsub with hu' | hm'
      · exact hu0 hu'
      · exact hm12 hm'
    · unfold shiftedMobiusInv
      intro heq
      have hmul : (1 - u) * m₂ = m₁ - u * m₂ := by
        have h1 : (1 - u) * (m₁ - u * m₂)⁻¹ = m₂⁻¹ :=
          mul_left_cancel₀ hN (by simpa only [mul_assoc] using heq)
        calc
          (1 - u) * m₂ = (1 - u) * (m₁ - u * m₂)⁻¹ * (m₁ - u * m₂) * m₂ := by
            rw [mul_assoc (1 - u), inv_mul_cancel₀ h_den, mul_one]
          _ = m₂⁻¹ * (m₁ - u * m₂) * m₂ := by rw [h1]
          _ = (m₂⁻¹ * m₂) * (m₁ - u * m₂) := by ring
          _ = m₁ - u * m₂ := by rw [inv_mul_cancel₀ hm₂, one_mul]
      have hsub : m₁ - m₂ = 0 := by linear_combination -hmul
      exact hm12 hsub
    · unfold shiftedMobiusMap shiftedMobiusInv
      have hnum : twoN - m₁ * (twoN * (1 - u) * (m₁ - u * m₂)⁻¹) =
          twoN * u * (m₁ - m₂) * (m₁ - u * m₂)⁻¹ := by
        calc
          twoN - m₁ * (twoN * (1 - u) * (m₁ - u * m₂)⁻¹)
            = twoN * ((m₁ - u * m₂) * (m₁ - u * m₂)⁻¹) -
                m₁ * twoN * (1 - u) * (m₁ - u * m₂)⁻¹ := by
                rw [mul_inv_cancel₀ h_den]; ring
          _ = twoN * u * (m₁ - m₂) * (m₁ - u * m₂)⁻¹ := by ring
      have hden : twoN - m₂ * (twoN * (1 - u) * (m₁ - u * m₂)⁻¹) =
          twoN * (m₁ - m₂) * (m₁ - u * m₂)⁻¹ := by
        calc
          twoN - m₂ * (twoN * (1 - u) * (m₁ - u * m₂)⁻¹)
            = twoN * ((m₁ - u * m₂) * (m₁ - u * m₂)⁻¹) -
                m₂ * twoN * (1 - u) * (m₁ - u * m₂)⁻¹ := by
                rw [mul_inv_cancel₀ h_den]; ring
          _ = twoN * (m₁ - m₂) * (m₁ - u * m₂)⁻¹ := by ring
      rw [hnum, hden]
      field_simp [hN, hm12, h_den]
      ring

/-- Theorem 1.1(1b), equation `(1.4)`: Exact finite-field shifted Mobius character correlation
`∑_{r ∈ 𝔽_p} χ(2N - m₁ r) conj(χ(2N - m₂ r)) = - χ(m₁ m₂⁻¹)` for every non-principal
multiplicative character `χ ≠ 1` on `ZMod p`. -/
theorem paper6_thm1_1_shifted_mobius_char_sum {p : ℕ} [Fact p.Prime]
    {twoN m₁ m₂ : ZMod p} (hN : twoN ≠ 0) (hm₁ : m₁ ≠ 0) (hm₂ : m₂ ≠ 0) (h12 : m₁ ≠ m₂)
    (χ : MulChar (ZMod p) ℂ) (hχ : χ ≠ 1) :
    ∑ r : ZMod p, χ (twoN - m₁ * r) * star (χ (twoN - m₂ * r)) = - χ (m₁ * m₂⁻¹) := by
  classical
  let r₁ : ZMod p := twoN * m₁⁻¹
  let r₂ : ZMod p := twoN * m₂⁻¹
  let u₀ : ZMod p := m₁ * m₂⁻¹
  have hu0 : u₀ ≠ 0 := mul_ne_zero hm₁ (inv_ne_zero hm₂)
  have hbij := paper6_thm1_1_shifted_mobius_bijection hN hm₁ hm₂ h12
  have hterm : ∀ r : ZMod p,
      χ (twoN - m₁ * r) * star (χ (twoN - m₂ * r)) =
        if r ≠ r₁ ∧ r ≠ r₂ then χ (shiftedMobiusMap twoN m₁ m₂ r) else 0 := by
    intro r
    by_cases hr : r ≠ r₁ ∧ r ≠ r₂
    · rw [if_pos hr]
      rw [MulChar.star_apply', MulChar.inv_apply', ← map_mul]
      rfl
    · rw [if_neg hr]
      have h_or : r = r₁ ∨ r = r₂ := by tauto
      rcases h_or with rfl | rfl
      · have hz : twoN - m₁ * r₁ = 0 := by
          dsimp only [r₁]
          rw [← mul_assoc, mul_comm m₁ twoN, mul_assoc, mul_inv_cancel₀ hm₁, mul_one, sub_self]
        rw [hz, MulChar.map_zero, zero_mul]
      · have hz : twoN - m₂ * r₂ = 0 := by
          dsimp only [r₂]
          rw [← mul_assoc, mul_comm m₂ twoN, mul_assoc, mul_inv_cancel₀ hm₂, mul_one, sub_self]
        rw [hz, MulChar.map_zero, star_zero, mul_zero]
  let S : Finset (ZMod p) := ((Finset.univ : Finset (ZMod p)).erase r₁).erase r₂
  let T : Finset (ZMod p) := ((Finset.univ : Finset (ZMod p)).erase 0).erase u₀
  have hsum_S :
      ∑ r : ZMod p, χ (twoN - m₁ * r) * star (χ (twoN - m₂ * r)) =
        ∑ r ∈ S, χ (shiftedMobiusMap twoN m₁ m₂ r) := by
    simp_rw [hterm]
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext r
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq]
    tauto
  rw [hsum_S]
  have hbij_ST :
      ∑ r ∈ S, χ (shiftedMobiusMap twoN m₁ m₂ r) = ∑ u ∈ T, χ u := by
    refine Finset.sum_bij (fun r _ => shiftedMobiusMap twoN m₁ m₂ r) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro r hr
      simp only [S, Finset.mem_erase, Finset.mem_univ, and_true] at hr
      have hf := hbij.1 r hr.2 hr.1
      simp only [T, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨hf.2.1, hf.1⟩
    · intro a₁ ha₁ a₂ ha₂ heq
      dsimp only at heq
      simp only [S, Finset.mem_erase, Finset.mem_univ, and_true] at ha₁ ha₂
      have h₁ := (hbij.1 a₁ ha₁.2 ha₁.1).2.2
      have h₂ := (hbij.1 a₂ ha₂.2 ha₂.1).2.2
      rw [← h₁, ← h₂, heq]
    · intro u hu
      simp only [T, Finset.mem_erase, Finset.mem_univ, and_true] at hu
      have hg := hbij.2 u hu.2 hu.1
      refine ⟨shiftedMobiusInv twoN m₁ m₂ u, ?_, hg.2.2⟩
      simp only [S, Finset.mem_erase, Finset.mem_univ, and_true]
      exact ⟨hg.2.1, hg.1⟩
  rw [hbij_ST]
  have hfull : ∑ u : ZMod p, χ u = 0 := MulChar.sum_eq_zero_of_ne_one hχ
  have h0_mem : (0 : ZMod p) ∈ (Finset.univ : Finset (ZMod p)) := Finset.mem_univ 0
  have hu0_mem : u₀ ∈ (Finset.univ : Finset (ZMod p)).erase 0 :=
    Finset.mem_erase.mpr ⟨hu0, Finset.mem_univ u₀⟩
  have hsplit1 :
      ∑ u ∈ (Finset.univ : Finset (ZMod p)).erase 0, χ u = ∑ u : ZMod p, χ u - χ 0 := by
    rw [← Finset.sum_erase_add (Finset.univ : Finset (ZMod p)) χ h0_mem]
    ring
  have hsplit2 :
      ∑ u ∈ T, χ u = ∑ u ∈ (Finset.univ : Finset (ZMod p)).erase 0, χ u - χ u₀ := by
    dsimp only [T]
    rw [← Finset.sum_erase_add ((Finset.univ : Finset (ZMod p)).erase 0) χ hu0_mem]
    ring
  rw [hsplit2, hsplit1, hfull, MulChar.map_zero]
  ring

/-- Theorem 1.1(1c): Non-negative Rademacher comb envelope `g_comb⁺ = f_semi + g_osc ≥ 0`
preserving square-root character bounds whenever `|g_osc(n)| ≤ f_semi(n)` pointwise. -/
theorem paper6_thm1_1_comb_nonneg_and_char_bound
    (fSemi gOsc : ℕ → ℝ)
    (hOscBound : ∀ n : ℕ, |gOsc n| ≤ fSemi n)
    {S : Finset ℕ} (χ : ℕ → ℂ) {B₁ B₂ : ℝ}
    (hSemiChar : ‖∑ n ∈ S, (fSemi n : ℂ) * χ n‖ ≤ B₁)
    (hOscChar : ‖∑ n ∈ S, (gOsc n : ℂ) * χ n‖ ≤ B₂) :
    (∀ n : ℕ, 0 ≤ fSemi n + gOsc n) ∧
    ‖∑ n ∈ S, ((fSemi n + gOsc n : ℝ) : ℂ) * χ n‖ ≤ B₁ + B₂ := by
  constructor
  · intro n
    have h := neg_le_of_abs_le (hOscBound n)
    linarith
  · have hsplit :
        (∑ n ∈ S, ((fSemi n + gOsc n : ℝ) : ℂ) * χ n) =
          (∑ n ∈ S, (fSemi n : ℂ) * χ n) + (∑ n ∈ S, (gOsc n : ℂ) * χ n) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun n _ => ?_)
      push_cast
      ring
    rw [hsplit]
    exact (norm_add_le _ _).trans (add_le_add hSemiChar hOscChar)

/-
================================================================================
Section 1.2: Theorem 1.1(2) -- Unconditional Zero-Power-Loss Bidirectional
4-Variable Operator Bound and Selberg Rough Square Weight
================================================================================
-/

/-- Helper: the product of pairwise distinct primes dividing `n` divides `n`. -/
private lemma prod_prime_filter_dvd {n : ℕ} (S : Finset ℕ)
    (hprime : ∀ p ∈ S, Nat.Prime p) (hdvd : ∀ p ∈ S, p ∣ n) :
    (∏ p ∈ S, p) ∣ n := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p T hpT ih =>
    rw [Finset.prod_insert hpT]
    have hp : Nat.Prime p := hprime p (Finset.mem_insert_self p T)
    have hp_dvd : p ∣ n := hdvd p (Finset.mem_insert_self p T)
    have hT_dvd : (∏ q ∈ T, q) ∣ n :=
      ih (fun q hq => hprime q (Finset.mem_insert_of_mem hq))
         (fun q hq => hdvd q (Finset.mem_insert_of_mem hq))
    have hcop : Nat.Coprime p (∏ q ∈ T, q) := by
      refine Nat.Coprime.prod_right (fun q hq => ?_)
      have hq_prime : Nat.Prime q := hprime q (Finset.mem_insert_of_mem hq)
      refine (hp.coprime_iff_not_dvd).mpr ?_
      intro hpq
      rcases (hq_prime.dvd_iff_eq hp.ne_one).mp hpq with rfl
      exact hpT hq
    exact hcop.mul_dvd_of_dvd_of_dvd hp_dvd hT_dvd

/-- Helper: strict power-product inequality `B^|S| < (∏_{m ∈ S} m)^r` when `m^r > B ≥ 0` on `S ≠ ∅`. -/
private lemma pow_card_lt_prod_pow {r : ℕ} {B : ℝ} (hB0 : 0 ≤ B) :
    ∀ (S : Finset ℕ), S.Nonempty → (∀ m ∈ S, B < (m : ℝ) ^ r) →
      B ^ S.card < (∏ m ∈ S, (m : ℝ)) ^ r := by
  classical
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro hne _
    exact absurd hne Finset.not_nonempty_empty
  | @insert a T haT ih =>
    intro _ hgt
    rw [Finset.card_insert_of_not_mem haT, Finset.prod_insert haT, mul_pow, pow_succ']
    have ha : B < (a : ℝ) ^ r := hgt a (Finset.mem_insert_self a T)
    by_cases hT : T.Nonempty
    · have ihT := ih hT (fun m hm => hgt m (Finset.mem_insert_of_mem hm))
      exact mul_lt_mul'' ha ihT hB0 (pow_nonneg hB0 _)
    · rw [Finset.not_nonempty_iff_eq_empty.mp hT]
      simpa using ha

/-- Theorem 1.1(2a): If every `m ∈ P` is prime and satisfies `m^r > 2N` (i.e. `m > (2N)^{1/r}`)
with `r ≥ 2`, then at most `r - 1` primes `m ∈ P` divide any integer `1 ≤ n ≤ 2N`. -/
theorem paper6_thm1_1_rough_prime_divisor_card_le
    {twoN n r : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ twoN) (hr : 2 ≤ r)
    (P : Finset ℕ) (hPprime : ∀ m ∈ P, Nat.Prime m)
    (hPscale : ∀ m ∈ P, (twoN : ℝ) < (m : ℝ) ^ r) :
    (P.filter (fun m => m ∣ n)).card ≤ r - 1 := by
  classical
  set S := P.filter (fun m => m ∣ n)
  by_contra hlt
  push_neg at hlt
  have hScard : r ≤ S.card := by omega
  have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hprod_dvd : (∏ m ∈ S, m) ∣ n :=
    prod_prime_filter_dvd S
      (fun m hm => hPprime m (Finset.mem_filter.mp hm).1)
      (fun m hm => (Finset.mem_filter.mp hm).2)
  have hprod_le : (∏ m ∈ S, m) ≤ twoN := (Nat.le_of_dvd (by omega) hprod_dvd).trans hn2
  have htwoN_ge1 : (1 : ℝ) ≤ (twoN : ℝ) := by exact_mod_cast (hn1.trans hn2)
  have hprod_pow_gt : (twoN : ℝ) ^ S.card < (∏ m ∈ S, (m : ℝ)) ^ r :=
    pow_card_lt_prod_pow (by linarith) S hSne
      (fun m hm => hPscale m (Finset.mem_filter.mp hm).1)
  have hpow_mono : (twoN : ℝ) ^ r ≤ (twoN : ℝ) ^ S.card :=
    pow_le_pow_right₀ htwoN_ge1 hScard
  have hprod_cast_le : (∏ m ∈ S, (m : ℝ)) ^ r ≤ (twoN : ℝ) ^ r := by
    have hle : (∏ m ∈ S, (m : ℝ)) ≤ (twoN : ℝ) := by
      rw [← Nat.cast_prod]
      exact_mod_cast hprod_le
    have hnonneg : 0 ≤ ∏ m ∈ S, (m : ℝ) := Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _)
    exact pow_le_pow_left₀ hnonneg hle r
  linarith

/-- Finite Cauchy-Schwarz inequality `‖∑_{m ∈ S} z_m‖² ≤ |S| * ∑_{m ∈ S} ‖z_m‖²` over `ℂ`. -/
theorem finite_norm_sum_sq_le_card_mul_sum_norm_sq {α : Type*} (S : Finset α) (z : α → ℂ) :
    ‖∑ m ∈ S, z m‖ ^ 2 ≤ (S.card : ℝ) * ∑ m ∈ S, ‖z m‖ ^ 2 := by
  have h1 : ‖∑ m ∈ S, z m‖ ≤ ∑ m ∈ S, ‖z m‖ := norm_sum_le S z
  have hnonneg : 0 ≤ ‖∑ m ∈ S, z m‖ := norm_nonneg _
  have hsq : ‖∑ m ∈ S, z m‖ ^ 2 ≤ (∑ m ∈ S, (1 : ℝ) * ‖z m‖) ^ 2 := by
    have hsum_eq : ∑ m ∈ S, ‖z m‖ = ∑ m ∈ S, (1 : ℝ) * ‖z m‖ := by simp
    rw [← hsum_eq]
    exact pow_le_pow_left₀ hnonneg h1 2
  refine hsq.trans ?_
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) (fun m => ‖z m‖)
  simpa using hcs

/-- Theorem 1.1(2b): Discrete `ℓ²` divisor-fiber energy bound
`∑_{n=1}^{2N} ‖c(n)‖² ≤ (r - 1)(∑_{m ∈ P} (log m)²)(∑_{k ∈ K} ‖β_k‖²)`. -/
theorem paper6_thm1_1_divisor_fiber_l2_bound
    {twoN r : ℕ} (hr : 2 ≤ r)
    (P K : Finset ℕ) (hPprime : ∀ m ∈ P, Nat.Prime m)
    (hPscale : ∀ m ∈ P, (twoN : ℝ) < (m : ℝ) ^ r)
    (w : ℕ → ℝ) (hw0 : ∀ k ∈ K, 0 ≤ w k) (hw1 : ∀ k ∈ K, w k ≤ 1)
    (β : ℕ → ℂ) :
    ∑ n ∈ Finset.Icc 1 twoN,
      ‖∑ m ∈ P.filter (fun m => m ∣ n ∧ n / m ∈ K),
        (Real.log (m : ℝ) : ℂ) * (Real.sqrt (w (n / m)) : ℂ) * star (β (n / m))‖ ^ 2 ≤
      ((r - 1 : ℕ) : ℝ) * (∑ m ∈ P, Real.log (m : ℝ) ^ 2) * (∑ k ∈ K, ‖β k‖ ^ 2) := by
  classical
  have hstep1 :
      ∀ n ∈ Finset.Icc 1 twoN,
        ‖∑ m ∈ P.filter (fun m => m ∣ n ∧ n / m ∈ K),
          (Real.log (m : ℝ) : ℂ) * (Real.sqrt (w (n / m)) : ℂ) * star (β (n / m))‖ ^ 2 ≤
        ((r - 1 : ℕ) : ℝ) *
          ∑ m ∈ P.filter (fun m => m ∣ n ∧ n / m ∈ K),
            Real.log (m : ℝ) ^ 2 * ‖β (n / m)‖ ^ 2 := by
    intro n hn
    simp only [Finset.mem_Icc] at hn
    let Sm := P.filter (fun m => m ∣ n ∧ n / m ∈ K)
    have hcard_le : Sm.card ≤ r - 1 := by
      have hsub : Sm ⊆ P.filter (fun m => m ∣ n) := by
        intro m hm
        simp only [Sm, Finset.mem_filter] at hm ⊢
        exact ⟨hm.1, hm.2.1⟩
      exact (Finset.card_le_card hsub).trans
        (paper6_thm1_1_rough_prime_divisor_card_le hn.1 hn.2 hr P hPprime hPscale)
    have hcs := finite_norm_sum_sq_le_card_mul_sum_norm_sq Sm
      (fun m => (Real.log (m : ℝ) : ℂ) * (Real.sqrt (w (n / m)) : ℂ) * star (β (n / m)))
    refine hcs.trans ?_
    have hcard_real : (Sm.card : ℝ) ≤ ((r - 1 : ℕ) : ℝ) := by exact_mod_cast hcard_le
    refine (mul_le_mul_of_nonneg_right hcard_real
      (Finset.sum_nonneg (fun _ _ => sq_nonneg _))).trans ?_
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun m hm => ?_)) (Nat.cast_nonneg _)
    have hkK : n / m ∈ K := (Finset.mem_filter.mp hm).2.2
    rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs,
      Real.sq_sqrt (hw0 _ hkK)]
    have hw_le := hw1 _ hkK
    have hnonneg : 0 ≤ Real.log (m : ℝ) ^ 2 * ‖β (n / m)‖ ^ 2 :=
      mul_nonneg (sq_nonneg _) (sq_nonneg _)
    nlinarith
  refine (Finset.sum_le_sum hstep1).trans ?_
  rw [← Finset.mul_sum, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have hswap :
      (∑ n ∈ Finset.Icc 1 twoN,
        ∑ m ∈ P.filter (fun m => m ∣ n ∧ n / m ∈ K),
          Real.log (m : ℝ) ^ 2 * ‖β (n / m)‖ ^ 2) =
      ∑ m ∈ P, Real.log (m : ℝ) ^ 2 *
        ∑ n ∈ (Finset.Icc 1 twoN).filter (fun n => m ∣ n ∧ n / m ∈ K), ‖β (n / m)‖ ^ 2 := by
    calc
      (∑ n ∈ Finset.Icc 1 twoN,
          ∑ m ∈ P.filter (fun m => m ∣ n ∧ n / m ∈ K),
            Real.log (m : ℝ) ^ 2 * ‖β (n / m)‖ ^ 2)
        = ∑ n ∈ Finset.Icc 1 twoN, ∑ m ∈ P,
            if m ∣ n ∧ n / m ∈ K then Real.log (m : ℝ) ^ 2 * ‖β (n / m)‖ ^ 2 else 0 := by
            refine Finset.sum_congr rfl (fun n _ => ?_)
            rw [Finset.sum_filter]
      _ = ∑ m ∈ P, ∑ n ∈ Finset.Icc 1 twoN,
            if m ∣ n ∧ n / m ∈ K then Real.log (m : ℝ) ^ 2 * ‖β (n / m)‖ ^ 2 else 0 :=
            Finset.sum_comm
      _ = ∑ m ∈ P, Real.log (m : ℝ) ^ 2 *
            ∑ n ∈ (Finset.Icc 1 twoN).filter (fun n => m ∣ n ∧ n / m ∈ K), ‖β (n / m)‖ ^ 2 := by
            refine Finset.sum_congr rfl (fun m _ => ?_)
            rw [Finset.sum_filter, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun n _ => ?_)
            split_ifs <;> ring
  rw [hswap, Finset.sum_mul]
  refine Finset.sum_le_sum (fun m _ => ?_)
  refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
  let Sn := (Finset.Icc 1 twoN).filter (fun n => m ∣ n ∧ n / m ∈ K)
  have hinj_sum :
      ∑ n ∈ Sn, ‖β (n / m)‖ ^ 2 = ∑ k ∈ Sn.image (fun n => n / m), ‖β k‖ ^ 2 := by
    symm
    refine Finset.sum_image ?_
    intro n₁ hn₁ n₂ hn₂ hdiv
    have hd₁ : m ∣ n₁ := (Finset.mem_filter.mp hn₁).2.1
    have hd₂ : m ∣ n₂ := (Finset.mem_filter.mp hn₂).2.1
    calc
      n₁ = m * (n₁ / m) := (Nat.mul_div_cancel' hd₁).symm
      _ = m * (n₂ / m) := by rw [hdiv]
      _ = n₂ := Nat.mul_div_cancel' hd₂
  rw [hinj_sum]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
  intro k hk
  rcases Finset.mem_image.mp hk with ⟨n, hn, rfl⟩
  exact (Finset.mem_filter.mp hn).2.2

/-- Theorem 1.1(2c), equation `(1.5)`: Unconditional zero-power-loss bidirectional 4-variable
collar bilinear operator bound. -/
theorem paper6_thm1_1_bidirectional_collar_operator_bound
    {twoN r₁ r₂ : ℕ} (hr₁ : 2 ≤ r₁) (hr₂ : 2 ≤ r₂)
    (P₁ P₂ K₁ K₂ : Finset ℕ)
    (hP₁prime : ∀ m ∈ P₁, Nat.Prime m) (hP₂prime : ∀ m ∈ P₂, Nat.Prime m)
    (hP₁scale : ∀ m ∈ P₁, (twoN : ℝ) < (m : ℝ) ^ r₁)
    (hP₂scale : ∀ m ∈ P₂, (twoN : ℝ) < (m : ℝ) ^ r₂)
    (w₁ w₂ : ℕ → ℝ)
    (hw₁0 : ∀ k ∈ K₁, 0 ≤ w₁ k) (hw₁1 : ∀ k ∈ K₁, w₁ k ≤ 1)
    (hw₂0 : ∀ k ∈ K₂, 0 ≤ w₂ k) (hw₂1 : ∀ k ∈ K₂, w₂ k ≤ 1)
    (β δ : ℕ → ℂ)
    (Wcollar : ℝ → ℝ) (ePhase S₁ S₂ : ℝ → ℂ)
    (hW0 : ∀ α ∈ Set.Icc (0 : ℝ) 1, 0 ≤ Wcollar α)
    (hW1 : ∀ α ∈ Set.Icc (0 : ℝ) 1, Wcollar α ≤ 1)
    (hPhase : ∀ α ∈ Set.Icc (0 : ℝ) 1, ‖ePhase α‖ = 1)
    (hIntProd : IntervalIntegrable (fun α => ‖S₁ α‖ * ‖S₂ α‖) volume 0 1)
    (hIntS₁ : IntervalIntegrable (fun α => ‖S₁ α‖ ^ 2) volume 0 1)
    (hIntS₂ : IntervalIntegrable (fun α => ‖S₂ α‖ ^ 2) volume 0 1)
    (hParseval₁ : ∫ α in (0 : ℝ)..1, ‖S₁ α‖ ^ 2 =
      ∑ n ∈ Finset.Icc 1 twoN,
        ‖∑ m ∈ P₁.filter (fun m => m ∣ n ∧ n / m ∈ K₁),
          (Real.log (m : ℝ) : ℂ) * (Real.sqrt (w₁ (n / m)) : ℂ) * star (β (n / m))‖ ^ 2)
    (hParseval₂ : ∫ α in (0 : ℝ)..1, ‖S₂ α‖ ^ 2 =
      ∑ n ∈ Finset.Icc 1 twoN,
        ‖∑ m ∈ P₂.filter (fun m => m ∣ n ∧ n / m ∈ K₂),
          (Real.log (m : ℝ) : ℂ) * (Real.sqrt (w₂ (n / m)) : ℂ) * star (δ (n / m))‖ ^ 2) :
    ‖∫ α in (0 : ℝ)..1, (Wcollar α : ℂ) * ePhase α * S₁ α * S₂ α‖ ^ 2 ≤
      ((r₁ - 1 : ℕ) : ℝ) * ((r₂ - 1 : ℕ) : ℝ) *
        (∑ m₁ ∈ P₁, Real.log (m₁ : ℝ) ^ 2) * (∑ m₂ ∈ P₂, Real.log (m₂ : ℝ) ^ 2) *
        (∑ k₁ ∈ K₁, ‖β k₁‖ ^ 2) * (∑ k₂ ∈ K₂, ‖δ k₂‖ ^ 2) := by
  have hIntNormW :
      ‖∫ α in (0 : ℝ)..1, (Wcollar α : ℂ) * ePhase α * S₁ α * S₂ α‖ ≤
        ∫ α in (0 : ℝ)..1, ‖S₁ α‖ * ‖S₂ α‖ := by
    by_cases hIntF : IntervalIntegrable
        (fun α => (Wcollar α : ℂ) * ePhase α * S₁ α * S₂ α) volume 0 1
    · refine (intervalIntegral.norm_integral_le_integral_norm (by norm_num : (0 : ℝ) ≤ 1)).trans ?_
      refine intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
        hIntF.norm hIntProd (fun α hα => ?_)
      rw [norm_mul, norm_mul, norm_mul, hPhase α hα, mul_one, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg (hW0 α hα)]
      have h1 := hW1 α hα
      have hnn : 0 ≤ ‖S₁ α‖ * ‖S₂ α‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
      nlinarith
    · rw [intervalIntegral.integral_undef hIntF, norm_zero]
      exact intervalIntegral.integral_nonneg (by norm_num : (0 : ℝ) ≤ 1)
        (fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
  set A : ℝ := ∫ α in (0 : ℝ)..1, ‖S₁ α‖ ^ 2
  set C : ℝ := ∫ α in (0 : ℝ)..1, ‖S₂ α‖ ^ 2
  set B : ℝ := ∫ α in (0 : ℝ)..1, ‖S₁ α‖ * ‖S₂ α‖
  have hA_nonneg : 0 ≤ A :=
    intervalIntegral.integral_nonneg (by norm_num : (0 : ℝ) ≤ 1) (fun _ _ => sq_nonneg _)
  have hC_nonneg : 0 ≤ C :=
    intervalIntegral.integral_nonneg (by norm_num : (0 : ℝ) ≤ 1) (fun _ _ => sq_nonneg _)
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * B + C := by
    intro t
    have hint1 : IntervalIntegrable (fun α => t ^ 2 * ‖S₁ α‖ ^ 2) volume 0 1 :=
      hIntS₁.const_mul (t ^ 2)
    have hint2 : IntervalIntegrable (fun α => (2 * t) * (‖S₁ α‖ * ‖S₂ α‖)) volume 0 1 :=
      hIntProd.const_mul (2 * t)
    have hrew :
        t ^ 2 * A - 2 * t * B + C =
          ∫ α in (0 : ℝ)..1, (t * ‖S₁ α‖ - ‖S₂ α‖) ^ 2 := by
      have hfun : (fun α => (t * ‖S₁ α‖ - ‖S₂ α‖) ^ 2) =
          (fun α => (t ^ 2 * ‖S₁ α‖ ^ 2 - (2 * t) * (‖S₁ α‖ * ‖S₂ α‖)) + ‖S₂ α‖ ^ 2) := by
        ext α; ring
      rw [hfun, intervalIntegral.integral_add (hint1.sub hint2) hIntS₂,
        intervalIntegral.integral_sub hint1 hint2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [hrew]
    exact intervalIntegral.integral_nonneg (by norm_num : (0 : ℝ) ≤ 1) (fun _ _ => sq_nonneg _)
  have hCS : B ^ 2 ≤ A * C := by
    by_cases hA0 : A = 0
    · by_contra hgt
      push_neg at hgt
      rw [hA0, zero_mul] at hgt
      have hB_nonneg : 0 ≤ B :=
        intervalIntegral.integral_nonneg (by norm_num : (0 : ℝ) ≤ 1)
          (fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
      have hBpos : 0 < B := by nlinarith
      have hq := hquad ((C + 1) / (2 * B))
      rw [hA0, mul_zero, zero_sub] at hq
      have hsimp : 2 * ((C + 1) / (2 * B)) * B = C + 1 := by
        field_simp [hBpos.ne']
        ring
      linarith
    · have hApos : 0 < A := lt_of_le_of_ne hA_nonneg (Ne.symm hA0)
      have hq := hquad (B / A)
      have hmulA : 0 ≤ A * ((B / A) ^ 2 * A - 2 * (B / A) * B + C) :=
        mul_nonneg hA_nonneg hq
      have hident : A * ((B / A) ^ 2 * A - 2 * (B / A) * B + C) = A * C - B ^ 2 := by
        field_simp [hApos.ne']
        ring
      linarith
  have hNormSq :
      ‖∫ α in (0 : ℝ)..1, (Wcollar α : ℂ) * ePhase α * S₁ α * S₂ α‖ ^ 2 ≤ A * C :=
    (pow_le_pow_left₀ (norm_nonneg _) hIntNormW 2).trans hCS
  have hA_le := paper6_thm1_1_divisor_fiber_l2_bound hr₁ P₁ K₁ hP₁prime hP₁scale w₁ hw₁0 hw₁1 β
  have hC_le := paper6_thm1_1_divisor_fiber_l2_bound hr₂ P₂ K₂ hP₂prime hP₂scale w₂ hw₂0 hw₂1 δ
  rw [← hParseval₁] at hA_le
  rw [← hParseval₂] at hC_le
  have hAC_le : A * C ≤
      (((r₁ - 1 : ℕ) : ℝ) * (∑ m₁ ∈ P₁, Real.log (m₁ : ℝ) ^ 2) * (∑ k₁ ∈ K₁, ‖β k₁‖ ^ 2)) *
      (((r₂ - 1 : ℕ) : ℝ) * (∑ m₂ ∈ P₂, Real.log (m₂ : ℝ) ^ 2) * (∑ k₂ ∈ K₂, ‖δ k₂‖ ^ 2)) :=
    mul_le_mul hA_le hC_le hC_nonneg
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
        (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
  refine hNormSq.trans (hAC_le.trans (le_of_eq ?_))
  ring

/-- The 1D Selberg minimizing square envelope `w_R(k) = (∑_{d ∣ k, d ≤ R} λ_d)²`. -/
def selbergSquareWeight (R : ℕ) (lam : ℕ → ℝ) (k : ℕ) : ℝ :=
  (∑ d ∈ (Nat.divisors k).filter (fun d => d ≤ R), lam d) ^ 2

/-- Theorem 1.1(2d): `w_R(k) ≥ 0` everywhere, `w_R(k) = 1` whenever `R ≥ 1`, `λ₁ = 1`, and `k ≥ 1`
has no divisor `1 < d ≤ R`; in particular `w_R(p) = 1` on all primes `p > R` and `w_R(q₁ q₂) = 1`
on all `R`-rough semiprimes `q₁, q₂ > R`. -/
theorem paper6_thm1_1_selberg_square_weight_rough_eq_one
    {R : ℕ} (hR : 1 ≤ R) (lam : ℕ → ℝ) (hlam1 : lam 1 = 1) :
    (∀ k : ℕ, 0 ≤ selbergSquareWeight R lam k) ∧
    (∀ k : ℕ, 1 ≤ k → (∀ d : ℕ, d ∣ k → 1 < d → R < d) → selbergSquareWeight R lam k = 1) ∧
    (∀ p : ℕ, Nat.Prime p → R < p → selbergSquareWeight R lam p = 1) ∧
    (∀ q₁ q₂ : ℕ, Nat.Prime q₁ → Nat.Prime q₂ → R < q₁ → R < q₂ →
      selbergSquareWeight R lam (q₁ * q₂) = 1) := by
  have hrough : ∀ k : ℕ, 1 ≤ k → (∀ d : ℕ, d ∣ k → 1 < d → R < d) →
      selbergSquareWeight R lam k = 1 := by
    intro k hk hnd
    unfold selbergSquareWeight
    have hset : (Nat.divisors k).filter (fun d => d ≤ R) = {1} := by
      ext d
      simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨hdk, _⟩, hdR⟩
        have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdk (by omega)
        by_contra hd1
        have hgt := hnd d hdk (by omega)
        omega
      · rintro rfl
        exact ⟨⟨one_dvd k, by omega⟩, hR⟩
    rw [hset, Finset.sum_singleton, hlam1, one_pow]
  refine ⟨fun _ => sq_nonneg _, hrough, ?_, ?_⟩
  · intro p hp hpR
    refine hrough p (by have := hp.two_le; omega) (fun d hdp hd1 => ?_)
    rcases (hp.dvd_iff_eq (by omega)).mp hdp with rfl
    exact hpR
  · intro q₁ q₂ hq₁ hq₂ hR₁ hR₂
    have hq1_pos := hq₁.two_le
    have hq2_pos := hq₂.two_le
    refine hrough (q₁ * q₂) (by nlinarith) (fun d hdq hd1 => ?_)
    have hmf_prime : Nat.Prime d.minFac := Nat.minFac_prime (by omega)
    have hmf_dvd_d : d.minFac ∣ d := Nat.minFac_dvd d
    have hmf_le_d : d.minFac ≤ d := Nat.le_of_dvd (by omega) hmf_dvd_d
    have hmf_dvd_prod : d.minFac ∣ q₁ * q₂ := dvd_trans hmf_dvd_d hdq
    rcases hmf_prime.dvd_mul.mp hmf_dvd_prod with h1 | h2
    · have heq := (hq₁.dvd_iff_eq hmf_prime.ne_one).mp h1
      omega
    · have heq := (hq₂.dvd_iff_eq hmf_prime.ne_one).mp h2
      omega

/-
================================================================================
Section 1.3: Theorem 1.1(3) -- (Z/qZ)^x Haar Annihilation and Rough Vertex Space
================================================================================
-/

/-- The `(ℤ/qℤ)ˣ` Haar-averaged incidence operator
`(T_q)_{a,b} = (q - 1)⁻² ∑_{m₁, m₂ ∈ (ℤ/qℤ)ˣ} 1_{m₁ a + m₂ b ≡ 2N (mod q)}`. -/
noncomputable def haarMatrixMod (q : ℕ) [NeZero q] (twoN : ZMod q) (a b : ZMod q) : ℂ :=
  (((q - 1 : ℕ) : ℂ)⁻¹) ^ 2 *
    ∑ m₁ : (ZMod q)ˣ, ∑ m₂ : (ZMod q)ˣ,
      if (m₁ : ZMod q) * a + (m₂ : ZMod q) * b = twoN then (1 : ℂ) else 0

/-- Action of `T_q` on `v : ZMod q → ℂ`. -/
noncomputable def haarApplyMod (q : ℕ) [NeZero q] (twoN : ZMod q) (v : ZMod q → ℂ) (a : ZMod q) : ℂ :=
  ∑ b : ZMod q, haarMatrixMod q twoN a b * v b

/-- The `(q - 2)`-dimensional coprime zero-mean subspace
`W_q^{(0)} = {v : ZMod q → ℂ | v(0) = 0 ∧ ∑_{b ≠ 0} v(b) = 0}`. -/
def coprimeZeroMeanSubspace (q : ℕ) [NeZero q] (v : ZMod q → ℂ) : Prop :=
  v 0 = 0 ∧ ∑ b ∈ (Finset.univ : Finset (ZMod q)).erase 0, v b = 0

/-- The unique divisibility eigenmode `u_q = (1 - q) e₀ + ∑_{b ≠ 0} e_b` in `1_q^⊥`. -/
def divEigenmode (q : ℕ) (b : ZMod q) : ℂ :=
  if b = 0 then 1 - (q : ℂ) else 1

/-- Theorem 1.1(3a): Exact matrix entries of the `(ℤ/qℤ)ˣ` Haar operator `T_q` for any odd prime
`q ∤ 2N`. -/
theorem paper6_thm1_1_haar_matrix_entries {q : ℕ} [Fact q.Prime]
    (hq2 : 2 < q) {twoN : ZMod q} (hN : twoN ≠ 0) (a b : ZMod q) :
    haarMatrixMod q twoN a b =
      if a = 0 then
        (if b = 0 then 0 else ((q - 1 : ℕ) : ℂ)⁻¹)
      else
        (if b = 0 then ((q - 1 : ℕ) : ℂ)⁻¹
         else ((q - 2 : ℕ) : ℂ) / (((q - 1 : ℕ) : ℂ) ^ 2)) := by
  classical
  have hqm1_pos : 0 < q - 1 := by omega
  have hqm1_ne : ((q - 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hqm1_pos.ne'
  have hcard_units : Fintype.card (ZMod q)ˣ = q - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime (Fact.out : q.Prime)]
  unfold haarMatrixMod
  by_cases ha : a = 0
  · subst ha
    rw [if_pos rfl]
    by_cases hb : b = 0
    · subst hb
      rw [if_pos rfl]
      have hfalse : ∀ m₁ m₂ : (ZMod q)ˣ, ¬ ((m₁ : ZMod q) * 0 + (m₂ : ZMod q) * 0 = twoN) := by
        intro m₁ m₂ h
        rw [mul_zero, mul_zero, add_zero] at h
        exact hN h.symm
      have hzero_sum :
          (∑ m₁ : (ZMod q)ˣ, ∑ m₂ : (ZMod q)ˣ,
            if (m₁ : ZMod q) * 0 + (m₂ : ZMod q) * 0 = twoN then (1 : ℂ) else 0) = 0 :=
        Finset.sum_eq_zero (fun m₁ _ => Finset.sum_eq_zero (fun m₂ _ => if_neg (hfalse m₁ m₂)))
      rw [hzero_sum, mul_zero]
    · rw [if_neg hb]
      let u₂ : (ZMod q)ˣ := Units.mk0 (twoN * b⁻¹) (mul_ne_zero hN (inv_ne_zero hb))
      have hinner : ∀ m₁ : (ZMod q)ˣ,
          (∑ m₂ : (ZMod q)ˣ, if (m₁ : ZMod q) * 0 + (m₂ : ZMod q) * b = twoN then (1 : ℂ) else 0) = 1 := by
        intro m₁
        have heq_iff : ∀ m₂ : (ZMod q)ˣ,
            ((m₁ : ZMod q) * 0 + (m₂ : ZMod q) * b = twoN) ↔ m₂ = u₂ := by
          intro m₂
          rw [mul_zero, zero_add]
          constructor
          · intro h
            ext
            dsimp only [u₂]
            rw [Units.val_mk0, ← h, mul_assoc, mul_inv_cancel₀ hb, mul_one]
          · rintro rfl
            dsimp only [u₂]
            rw [Units.val_mk0, mul_assoc, inv_mul_cancel₀ hb, mul_one]
        simp_rw [heq_iff]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      simp_rw [hinner]
      rw [Finset.sum_const, Finset.card_univ, hcard_units, nsmul_eq_mul, mul_one,
        sq, mul_assoc, inv_mul_cancel₀ hqm1_ne, mul_one]
  · rw [if_neg ha]
    by_cases hb : b = 0
    · subst hb
      rw [if_pos rfl]
      let u₁ : (ZMod q)ˣ := Units.mk0 (twoN * a⁻¹) (mul_ne_zero hN (inv_ne_zero ha))
      have heq_iff : ∀ m₁ m₂ : (ZMod q)ˣ,
          ((m₁ : ZMod q) * a + (m₂ : ZMod q) * 0 = twoN) ↔ m₁ = u₁ := by
        intro m₁ m₂
        rw [mul_zero, add_zero]
        constructor
        · intro h
          ext
          dsimp only [u₁]
          rw [Units.val_mk0, ← h, mul_assoc, mul_inv_cancel₀ ha, mul_one]
        · rintro rfl
          dsimp only [u₁]
          rw [Units.val_mk0, mul_assoc, inv_mul_cancel₀ ha, mul_one]
      simp_rw [heq_iff]
      have hinner : ∀ m₁ : (ZMod q)ˣ,
          (∑ _m₂ : (ZMod q)ˣ, if m₁ = u₁ then (1 : ℂ) else 0) =
            if m₁ = u₁ then ((q - 1 : ℕ) : ℂ) else 0 := by
        intro m₁
        by_cases hm : m₁ = u₁
        · rw [if_pos hm, if_pos hm]
          rw [Finset.sum_const, Finset.card_univ, hcard_units, nsmul_eq_mul, mul_one]
        · simp only [hm, ↓reduceIte, Finset.sum_const_zero]
      simp_rw [hinner]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [sq, mul_assoc, inv_mul_cancel₀ hqm1_ne, mul_one]
    · rw [if_neg hb]
      let u₁ : (ZMod q)ˣ := Units.mk0 (twoN * a⁻¹) (mul_ne_zero hN (inv_ne_zero ha))
      have hinner : ∀ m₁ : (ZMod q)ˣ,
          (∑ m₂ : (ZMod q)ˣ, if (m₁ : ZMod q) * a + (m₂ : ZMod q) * b = twoN then (1 : ℂ) else 0) =
            if m₁ = u₁ then 0 else 1 := by
        intro m₁
        by_cases hm₁ : m₁ = u₁
        · subst hm₁
          rw [if_pos rfl]
          have hma : (u₁ : ZMod q) * a = twoN := by
            dsimp only [u₁]
            rw [Units.val_mk0, mul_assoc, inv_mul_cancel₀ ha, mul_one]
          have hfalse : ∀ m₂ : (ZMod q)ˣ, ¬ ((u₁ : ZMod q) * a + (m₂ : ZMod q) * b = twoN) := by
            intro m₂ h
            rw [hma] at h
            have hmb : (m₂ : ZMod q) * b = 0 := add_right_eq_self.mp h
            exact mul_ne_zero m₂.ne_zero hb hmb
          exact Finset.sum_eq_zero (fun m₂ _ => if_neg (hfalse m₂))
        · rw [if_neg hm₁]
          have hdiff_ne : twoN - (m₁ : ZMod q) * a ≠ 0 := by
            intro hz
            apply hm₁
            have hma : (m₁ : ZMod q) * a = twoN := (sub_eq_zero.mp hz).symm
            ext
            dsimp only [u₁]
            rw [Units.val_mk0, ← hma, mul_assoc, mul_inv_cancel₀ ha, mul_one]
          let u₂ : (ZMod q)ˣ := Units.mk0 ((twoN - (m₁ : ZMod q) * a) * b⁻¹)
            (mul_ne_zero hdiff_ne (inv_ne_zero hb))
          have heq_iff : ∀ m₂ : (ZMod q)ˣ,
              ((m₁ : ZMod q) * a + (m₂ : ZMod q) * b = twoN) ↔ m₂ = u₂ := by
            intro m₂
            constructor
            · intro h
              have hmb : (m₂ : ZMod q) * b = twoN - (m₁ : ZMod q) * a := eq_sub_of_add_eq' h
              ext
              dsimp only [u₂]
              rw [Units.val_mk0, ← hmb, mul_assoc, mul_inv_cancel₀ hb, mul_one]
            · rintro rfl
              dsimp only [u₂]
              rw [Units.val_mk0, mul_assoc, inv_mul_cancel₀ hb, mul_one, add_sub_cancel]
          simp_rw [heq_iff]
          simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      simp_rw [hinner]
      have hsum_u :
          (∑ m₁ : (ZMod q)ˣ, if m₁ = u₁ then (0 : ℂ) else 1) = ((q - 2 : ℕ) : ℂ) := by
        have hsplit := Finset.sum_erase_add (Finset.univ : Finset (ZMod q)ˣ)
          (fun m₁ => if m₁ = u₁ then (0 : ℂ) else 1) (Finset.mem_univ u₁)
        have herase :
            (∑ m₁ ∈ (Finset.univ : Finset (ZMod q)ˣ).erase u₁,
              if m₁ = u₁ then (0 : ℂ) else 1) = ((q - 2 : ℕ) : ℂ) := by
          have hcongr :
              (∑ m₁ ∈ (Finset.univ : Finset (ZMod q)ˣ).erase u₁,
                if m₁ = u₁ then (0 : ℂ) else 1) =
              ∑ _m₁ ∈ (Finset.univ : Finset (ZMod q)ˣ).erase u₁, (1 : ℂ) := by
            refine Finset.sum_congr rfl (fun m₁ hm₁ => ?_)
            rw [if_neg (Finset.mem_erase.mp hm₁).1]
          rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ u₁),
            Finset.card_univ, hcard_units, nsmul_eq_mul, mul_one]
          have hsub : q - 1 - 1 = q - 2 := by omega
          rw [hsub]
        rw [← hsplit, herase]
        dsimp only
        rw [if_pos rfl, add_zero]
      rw [hsum_u, inv_pow, div_eq_mul_inv, mul_comm]

/-- Theorem 1.1(3b): Exact `(ℤ/qℤ)ˣ` Haar annihilation `(T_q v)(a) = 0` for all `v ∈ W_q^{(0)}`. -/
theorem paper6_thm1_1_haar_annihilates_zero_mean {q : ℕ} [Fact q.Prime]
    (hq2 : 2 < q) {twoN : ZMod q} (hN : twoN ≠ 0)
    {v : ZMod q → ℂ} (hv : coprimeZeroMeanSubspace q v) (a : ZMod q) :
    haarApplyMod q twoN v a = 0 := by
  classical
  rcases hv with ⟨hv0, hvsum⟩
  unfold haarApplyMod
  rw [← Finset.sum_erase_add (Finset.univ : Finset (ZMod q))
    (fun b => haarMatrixMod q twoN a b * v b) (Finset.mem_univ 0)]
  rw [hv0, mul_zero, add_zero]
  by_cases ha : a = 0
  · subst ha
    have hcongr :
        (∑ b ∈ (Finset.univ : Finset (ZMod q)).erase 0, haarMatrixMod q twoN 0 b * v b) =
        ((q - 1 : ℕ) : ℂ)⁻¹ * ∑ b ∈ (Finset.univ : Finset (ZMod q)).erase 0, v b := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun b hb => ?_)
      rw [paper6_thm1_1_haar_matrix_entries hq2 hN 0 b, if_pos rfl,
        if_neg (Finset.mem_erase.mp hb).1]
    rw [hcongr, hvsum, mul_zero]
  · have hcongr :
        (∑ b ∈ (Finset.univ : Finset (ZMod q)).erase 0, haarMatrixMod q twoN a b * v b) =
        (((q - 2 : ℕ) : ℂ) / (((q - 1 : ℕ) : ℂ) ^ 2)) *
          ∑ b ∈ (Finset.univ : Finset (ZMod q)).erase 0, v b := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun b hb => ?_)
      rw [paper6_thm1_1_haar_matrix_entries hq2 hN a b, if_neg ha,
        if_neg (Finset.mem_erase.mp hb).1]
    rw [hcongr, hvsum, mul_zero]

/-- Theorem 1.1(3c): The divisibility mode `u_q = (1 - q) e₀ + ∑_{b ≠ 0} e_b` lies in `1_q^⊥`
and satisfies `T_q u_q = -(q - 1)⁻¹ u_q`. -/
theorem paper6_thm1_1_haar_divisibility_eigenmode {q : ℕ} [Fact q.Prime]
    (hq2 : 2 < q) {twoN : ZMod q} (hN : twoN ≠ 0) :
    (∑ b : ZMod q, divEigenmode q b = 0) ∧
    (∀ a : ZMod q, haarApplyMod q twoN (divEigenmode q) a =
      - (((q - 1 : ℕ) : ℂ)⁻¹) * divEigenmode q a) := by
  classical
  have hqm1_pos : 0 < q - 1 := by omega
  have hqm1_ne : ((q - 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hqm1_pos.ne'
  have hq_cast1 : ((q - 1 : ℕ) : ℂ) = (q : ℂ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one]
  have hq_cast2 : ((q - 2 : ℕ) : ℂ) = (q : ℂ) - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ q), Nat.cast_ofNat]
  have herase_card : ((Finset.univ : Finset (ZMod q)).erase 0).card = q - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card]
  have herase_sum :
      ∑ b ∈ (Finset.univ : Finset (ZMod q)).erase 0, divEigenmode q b = ((q - 1 : ℕ) : ℂ) := by
    have hc :
        ∑ b ∈ (Finset.univ : Finset (ZMod q)).erase 0, divEigenmode q b =
        ∑ _b ∈ (Finset.univ : Finset (ZMod q)).erase 0, (1 : ℂ) := by
      refine Finset.sum_congr rfl (fun b hb => ?_)
      unfold divEigenmode
      rw [if_neg (Finset.mem_erase.mp hb).1]
    rw [hc, Finset.sum_const, herase_card, nsmul_eq_mul, mul_one]
  constructor
  · rw [← Finset.sum_erase_add (Finset.univ : Finset (ZMod q)) (divEigenmode q) (Finset.mem_univ 0)]
    rw [herase_sum, hq_cast1]
    unfold divEigenmode
    rw [if_pos rfl]
    ring
  · intro a
    unfold haarApplyMod
    rw [← Finset.sum_erase_add (Finset.univ : Finset (ZMod q))
      (fun b => haarMatrixMod q twoN a b * divEigenmode q b) (Finset.mem_univ 0)]
    by_cases ha : a = 0
    · subst ha
      have h00 : haarMatrixMod q twoN 0 0 * divEigenmode q 0 = 0 := by
        rw [paper6_thm1_1_haar_matrix_entries hq2 hN 0 0, if_pos rfl, if_pos rfl, zero_mul]
      have hsum :
          (∑ b ∈ (Finset.univ : Finset (ZMod q)).erase 0,
            haarMatrixMod q twoN 0 b * divEigenmode q b) =
          ((q - 1 : ℕ) : ℂ)⁻¹ * ((q - 1 : ℕ) : ℂ) := by
        conv_rhs => rhs; rw [← herase_sum]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun b hb => ?_)
        rw [paper6_thm1_1_haar_matrix_entries hq2 hN 0 b, if_pos rfl,
          if_neg (Finset.mem_erase.mp hb).1]
      rw [h00, add_zero, hsum, inv_mul_cancel₀ hqm1_ne]
      unfold divEigenmode
      rw [if_pos rfl]
      have h1q : 1 - (q : ℂ) = - ((q - 1 : ℕ) : ℂ) := by rw [hq_cast1]; ring
      rw [h1q, neg_mul_neg, inv_mul_cancel₀ hqm1_ne]
    · have ha0 : haarMatrixMod q twoN a 0 * divEigenmode q 0 =
          ((q - 1 : ℕ) : ℂ)⁻¹ * (1 - (q : ℂ)) := by
        rw [paper6_thm1_1_haar_matrix_entries hq2 hN a 0, if_neg ha, if_pos rfl]
        unfold divEigenmode
        rw [if_pos rfl]
      have hsum :
          (∑ b ∈ (Finset.univ : Finset (ZMod q)).erase 0,
            haarMatrixMod q twoN a b * divEigenmode q b) =
          (((q - 2 : ℕ) : ℂ) / (((q - 1 : ℕ) : ℂ) ^ 2)) * ((q - 1 : ℕ) : ℂ) := by
        conv_rhs => rhs; rw [← herase_sum]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun b hb => ?_)
        rw [paper6_thm1_1_haar_matrix_entries hq2 hN a b, if_neg ha,
          if_neg (Finset.mem_erase.mp hb).1]
      rw [ha0, hsum]
      unfold divEigenmode
      rw [if_neg ha, mul_one]
      have h1q : 1 - (q : ℂ) = - ((q - 1 : ℕ) : ℂ) := by rw [hq_cast1]; ring
      have hterm1 : ((q - 1 : ℕ) : ℂ)⁻¹ * (1 - (q : ℂ)) = - 1 := by
        rw [h1q, mul_neg, inv_mul_cancel₀ hqm1_ne]
      have hterm2 : (((q - 2 : ℕ) : ℂ) / (((q - 1 : ℕ) : ℂ) ^ 2)) * ((q - 1 : ℕ) : ℂ) =
          ((q - 2 : ℕ) : ℂ) * ((q - 1 : ℕ) : ℂ)⁻¹ := by
        rw [div_eq_mul_inv, ← inv_pow, sq (((q - 1 : ℕ) : ℂ)⁻¹), mul_assoc, mul_assoc,
          inv_mul_cancel₀ hqm1_ne, mul_one]
      rw [hterm1, hterm2]
      have hdiff : ((q - 2 : ℕ) : ℂ) * ((q - 1 : ℕ) : ℂ)⁻¹ + (- (1 : ℂ)) =
          (((q - 2 : ℕ) : ℂ) - ((q - 1 : ℕ) : ℂ)) * ((q - 1 : ℕ) : ℂ)⁻¹ := by
        rw [sub_mul, mul_inv_cancel₀ hqm1_ne]
        ring
      rw [hdiff, hq_cast1, hq_cast2]
      have hnum : ((q : ℂ) - 2) - ((q : ℂ) - 1) = - 1 := by ring
      rw [hnum, ← hq_cast1]
      ring

/-- The rough coprime vertex space `V_{z₀}(K) = {k ∈ K : gcd(k, 2N) = 1 ∧ ∀ p ≤ z₀, p prime → p ∤ k}`. -/
def roughCoprimeVertices (twoN z₀ : ℕ) (K : Finset ℕ) : Finset ℕ :=
  K.filter (fun k => Nat.Coprime k twoN ∧ ∀ p : ℕ, p ≤ z₀ → Nat.Prime p → ¬ (p ∣ k))

/-- Theorem 1.1(3d): Restricting to `V_{z₀}(K)` eliminates all homothety divisors `d > 1` dividing
`2N` and forces `(k : ZMod q) ≠ 0` for all primes `q ≤ z₀` and all primes `q ∣ 2N`. -/
theorem paper6_thm1_1_rough_coprime_vertex_elimination
    {twoN z₀ : ℕ} {K : Finset ℕ} {k : ℕ} (hk : k ∈ roughCoprimeVertices twoN z₀ K) :
    (∀ d : ℕ, 1 < d → d ∣ twoN → ¬ (d ∣ k)) ∧
    (∀ q : ℕ, Nat.Prime q → q ≤ z₀ → (k : ZMod q) ≠ 0) ∧
    (∀ q : ℕ, Nat.Prime q → q ∣ twoN → (k : ZMod q) ≠ 0) := by
  simp only [roughCoprimeVertices, Finset.mem_filter] at hk
  rcases hk with ⟨_, hcop, hrough⟩
  refine ⟨?_, ?_, ?_⟩
  · intro d hd1 hdN hdk
    have hdgcd : d ∣ Nat.gcd k twoN := Nat.dvd_gcd hdk hdN
    rw [hcop.gcd_eq_one] at hdgcd
    have hdle : d ≤ 1 := Nat.le_of_dvd (by omega) hdgcd
    omega
  · intro q hq hqz hzero
    have hqk : q ∣ k := (ZMod.natCast_zmod_eq_zero_iff_dvd k q).mp hzero
    exact hrough q hqz hq hqk
  · intro q hq hqN hzero
    have hqk : q ∣ k := (ZMod.natCast_zmod_eq_zero_iff_dvd k q).mp hzero
    have hqgcd : q ∣ Nat.gcd k twoN := Nat.dvd_gcd hqk hqN
    rw [hcop.gcd_eq_one] at hqgcd
    exact hq.not_dvd_one hqgcd

/-
================================================================================
Section 1.4: Theorem 1.2(1) -- Exact Block Fourth-Trace Decomposition,
Weighted Subblock Non-Dilution, Schatten 2r Fixed Point, and Δ₄ = 0 Collapse
================================================================================
-/

/-- Block matrix `[[s, x^*], [y, A_⊥]]` on `(Option I₁) × (Option I₂)` in adapted orthonormal
bases `(u₀, u₀^⊥)` and `(v₀, v₀^⊥)`. -/
def blockIncidenceMatrix {I₁ I₂ : Type*}
    (s : ℂ) (x : I₂ → ℂ) (y : I₁ → ℂ) (Aperp : Matrix I₁ I₂ ℂ) :
    Matrix (Option I₁) (Option I₂) ℂ
  | none, none => s
  | none, some j => star (x j)
  | some i, none => y i
  | some i, some j => Aperp i j

/-- Helper: for any matrix `M : Matrix m n ℂ`, the real part of `Tr((Mᴴ M)²)` equals the sum of
squared entry norms of the Gram matrix `G = Mᴴ M`. -/
private lemma trace_gram_sq_re_eq_sum_norm_sq {m n : Type*} [Fintype m] [Fintype n]
    (M : Matrix m n ℂ) :
    (Matrix.trace ((Mᴴ * M) * (Mᴴ * M))).re =
      ∑ u : n, ∑ v : n, ‖(Mᴴ * M) u v‖ ^ 2 := by
  let G : Matrix n n ℂ := Mᴴ * M
  have hGH : Gᴴ = G := by
    dsimp only [G]
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
  have htr : Matrix.trace (G * G) = ∑ u : n, ∑ v : n, G u v * star (G u v) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    refine Finset.sum_congr rfl (fun v _ => ?_)
    have hv : G v u = star (G u v) := by
      have h1 : Gᴴ v u = G v u := congrFun (congrFun hGH v) u
      simpa only [Matrix.conjTranspose_apply] using h1.symm
    rw [hv]
  change (Matrix.trace (G * G)).re = ∑ u : n, ∑ v : n, ‖G u v‖ ^ 2
  rw [htr, Complex.re_sum]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  rw [RCLike.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- Helper: complex polarization identity `‖a + b‖² = ‖a‖² + ‖b‖² + 2 Re(star a * b)`. -/
private lemma complex_norm_add_sq (a b : ℂ) :
    ‖a + b‖ ^ 2 = ‖a‖ ^ 2 + ‖b‖ ^ 2 + 2 * (star a * b).re := by
  simp only [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    RCLike.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- Theorem 1.2(1a): Exact general-dimension block fourth-trace decomposition
`Tr((A^* A)²) - Tr((Å^* Å)²) = (‖σ‖⁴ - ‖δ₀₀‖⁴) + 2(‖σ‖² - ‖δ₀₀‖²)(‖x‖₂² + ‖y‖₂²) + 4 Re((σ - δ₀₀) y^* A_⊥ x)`
where `A = [[σ, x^*], [y, A_⊥]]`, `Å = [[δ₀₀, x^*], [y, A_⊥]]`, and `σ = σ₀ + δ₀₀`. -/
theorem paper6_thm1_2_block_fourth_trace_identity
    {I₁ I₂ : Type*} [Fintype I₁] [Fintype I₂]
    (σ₀ δ₀₀ : ℂ) (x : I₂ → ℂ) (y : I₁ → ℂ) (Aperp : Matrix I₁ I₂ ℂ) :
    let σ := σ₀ + δ₀₀
    let A := blockIncidenceMatrix σ x y Aperp
    let Aring := blockIncidenceMatrix δ₀₀ x y Aperp
    (Matrix.trace ((Aᴴ * A) * (Aᴴ * A))).re -
      (Matrix.trace ((Aringᴴ * Aring) * (Aringᴴ * Aring))).re =
    (‖σ‖ ^ 4 - ‖δ₀₀‖ ^ 4) +
      2 * (‖σ‖ ^ 2 - ‖δ₀₀‖ ^ 2) * ((∑ j : I₂, ‖x j‖ ^ 2) + (∑ i : I₁, ‖y i‖ ^ 2)) +
      4 * ((σ - δ₀₀) * (∑ i : I₁, ∑ j : I₂, star (y i) * Aperp i j * x j)).re := by
  intro σ A Aring
  rw [trace_gram_sq_re_eq_sum_norm_sq A, trace_gram_sq_re_eq_sum_norm_sq Aring]
  let Ysq : ℝ := ∑ i : I₁, ‖y i‖ ^ 2
  let v : I₂ → ℂ := fun j => ∑ i : I₁, star (y i) * Aperp i j
  have hexpand : ∀ s : ℂ,
      let M := blockIncidenceMatrix s x y Aperp
      (∑ u : Option I₂, ∑ w : Option I₂, ‖(Mᴴ * M) u w‖ ^ 2) =
        (‖s‖ ^ 2 + Ysq) ^ 2 +
        2 * (∑ j : I₂, (‖s‖ ^ 2 * ‖x j‖ ^ 2 + ‖v j‖ ^ 2 + 2 * (s * (x j * v j)).re)) +
        ∑ j₁ : I₂, ∑ j₂ : I₂,
          ‖x j₁ * star (x j₂) + ∑ i : I₁, star (Aperp i j₁) * Aperp i j₂‖ ^ 2 := by
    intro s M
    have h00 : (Mᴴ * M) none none = ((‖s‖ ^ 2 + Ysq : ℝ) : ℂ) := by
      dsimp only [M]
      simp only [Matrix.mul_apply, Fintype.sum_option, Matrix.conjTranspose_apply,
        blockIncidenceMatrix, RCLike.star_def, Complex.conj_mul', Complex.ofReal_pow]
      have hY : (∑ i : I₁, ((‖y i‖ : ℂ) ^ 2)) = ((Ysq : ℝ) : ℂ) := by
        dsimp only [Ysq]
        push_cast
        rfl
      rw [hY]
      push_cast
      ring
    have h00_norm : ‖(Mᴴ * M) none none‖ ^ 2 = (‖s‖ ^ 2 + Ysq) ^ 2 := by
      rw [h00, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have h0j : ∀ j : I₂, (Mᴴ * M) none (some j) = star s * star (x j) + v j := by
      intro j
      dsimp only [M, v]
      simp only [Matrix.mul_apply, Fintype.sum_option, Matrix.conjTranspose_apply,
        blockIncidenceMatrix]
    have hj0 : ∀ j : I₂, ‖(Mᴴ * M) (some j) none‖ ^ 2 = ‖(Mᴴ * M) none (some j)‖ ^ 2 := by
      intro j
      have hsymm : (Mᴴ * M) (some j) none = star ((Mᴴ * M) none (some j)) := by
        have hH : (Mᴴ * M)ᴴ = Mᴴ * M := by
          rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
        have h1 := congrFun (congrFun hH (some j)) none
        simpa only [Matrix.conjTranspose_apply] using h1.symm
      rw [hsymm, norm_star]
    have h0j_norm : ∀ j : I₂,
        ‖(Mᴴ * M) none (some j)‖ ^ 2 =
          ‖s‖ ^ 2 * ‖x j‖ ^ 2 + ‖v j‖ ^ 2 + 2 * (s * (x j * v j)).re := by
      intro j
      rw [h0j j, complex_norm_add_sq]
      have ha : ‖star s * star (x j)‖ ^ 2 = ‖s‖ ^ 2 * ‖x j‖ ^ 2 := by
        rw [norm_mul, norm_star, norm_star, mul_pow]
      have hb : star (star s * star (x j)) * v j = s * (x j * v j) := by
        rw [star_mul', star_star, star_star]
        ring
      rw [ha, hb]
    have hjj : ∀ j₁ j₂ : I₂,
        (Mᴴ * M) (some j₁) (some j₂) =
          x j₁ * star (x j₂) + ∑ i : I₁, star (Aperp i j₁) * Aperp i j₂ := by
      intro j₁ j₂
      dsimp only [M]
      simp only [Matrix.mul_apply, Fintype.sum_option, Matrix.conjTranspose_apply,
        blockIncidenceMatrix, star_star]
    simp only [Fintype.sum_option]
    rw [h00_norm]
    simp_rw [hj0, h0j_norm, hjj]
    simp only [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, mul_assoc]
    ring
  rw [hexpand σ, hexpand δ₀₀]
  have hsum_x :
      (∑ j : I₂, (‖σ‖ ^ 2 * ‖x j‖ ^ 2 + ‖v j‖ ^ 2 + 2 * (σ * (x j * v j)).re)) -
      (∑ j : I₂, (‖δ₀₀‖ ^ 2 * ‖x j‖ ^ 2 + ‖v j‖ ^ 2 + 2 * (δ₀₀ * (x j * v j)).re)) =
      (‖σ‖ ^ 2 - ‖δ₀₀‖ ^ 2) * (∑ j : I₂, ‖x j‖ ^ 2) +
        2 * ((σ - δ₀₀) * (∑ i : I₁, ∑ j : I₂, star (y i) * Aperp i j * x j)).re := by
    rw [← Finset.sum_sub_distrib]
    have hterm :
        (∑ j : I₂, ((‖σ‖ ^ 2 * ‖x j‖ ^ 2 + ‖v j‖ ^ 2 + 2 * (σ * (x j * v j)).re) -
          (‖δ₀₀‖ ^ 2 * ‖x j‖ ^ 2 + ‖v j‖ ^ 2 + 2 * (δ₀₀ * (x j * v j)).re))) =
        (∑ j : I₂, (‖σ‖ ^ 2 - ‖δ₀₀‖ ^ 2) * ‖x j‖ ^ 2) +
          2 * (∑ j : I₂, ((σ - δ₀₀) * (x j * v j)).re) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have hre : (σ * (x j * v j)).re - (δ₀₀ * (x j * v j)).re = ((σ - δ₀₀) * (x j * v j)).re := by
        rw [← Complex.sub_re, sub_mul]
      linarith
    rw [hterm, ← Finset.mul_sum, ← Complex.re_sum, ← Finset.mul_sum]
    have hxv :
        (∑ j : I₂, x j * v j) = ∑ i : I₁, ∑ j : I₂, star (y i) * Aperp i j * x j := by
      dsimp only [v]
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      refine Finset.sum_congr rfl (fun j _ => ?_)
      ring
    rw [hxv]
  linarith

/-- Theorem 1.2(1b): Weighted prime-subblock non-dilution positivity:
whenever the prime expectation `Exp_PP = (d₁ d₂)^{1/2} σ₀,W \|1_{P,1}\|₂ \|1_{P,2}\|₂ > 0`
and the orthogonal-block fourth trace satisfies `Tr((A_{W,⊥}^* A_{W,⊥})²) ≤ (θ (d₁ d₂)^{1/2} σ₀,W)⁴`
with `θ ∈ (0, 1)` (together with `‖A_{W,⊥}‖_op⁴ ≤ Tr((A_{W,⊥}^* A_{W,⊥})²)`), any bilinear
prime count `count_PP ≥ Exp_PP - ‖A_{W,⊥}‖_op \|1_{P,1}\|₂ \|1_{P,2}\|₂` satisfies
`count_PP ≥ (1 - θ) Exp_PP > 0`. -/
theorem paper6_thm1_2_weighted_subblock_positivity
    {θ dProdSqrt σ₀W normP1 normP2 trPerp4 opPerp countPP : ℝ}
    (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    (hd : 0 < dProdSqrt) (hσ : 0 < σ₀W) (hn1 : 0 < normP1) (hn2 : 0 < normP2)
    (hSchatten4 : opPerp ^ 4 ≤ trPerp4)
    (hTrBound : trPerp4 ≤ (θ * dProdSqrt * σ₀W) ^ 4)
    (hSubblock : dProdSqrt * σ₀W * normP1 * normP2 - opPerp * normP1 * normP2 ≤ countPP) :
    (1 - θ) * (dProdSqrt * σ₀W * normP1 * normP2) ≤ countPP ∧ 0 < countPP := by
  have hPow4 : opPerp ^ 4 ≤ (θ * dProdSqrt * σ₀W) ^ 4 := hSchatten4.trans hTrBound
  have hRhs_nonneg : 0 ≤ θ * dProdSqrt * σ₀W :=
    mul_nonneg (mul_nonneg hθ0 hd.le) hσ.le
  have hOp_le : opPerp ≤ θ * dProdSqrt * σ₀W := by
    by_contra hgt
    push_neg at hgt
    have h1 : (θ * dProdSqrt * σ₀W) ^ 4 < opPerp ^ 4 :=
      pow_lt_pow_left₀ hgt hRhs_nonneg (by decide : 4 ≠ 0)
    linarith
  have hLower : (1 - θ) * (dProdSqrt * σ₀W * normP1 * normP2) ≤ countPP := by
    have hmul : opPerp * (normP1 * normP2) ≤ (θ * dProdSqrt * σ₀W) * (normP1 * normP2) :=
      mul_le_mul_of_nonneg_right hOp_le (mul_pos hn1 hn2).le
    nlinarith
  refine ⟨hLower, ?_⟩
  have hExpPos : 0 < dProdSqrt * σ₀W * normP1 * normP2 :=
    mul_pos (mul_pos (mul_pos hd hσ) hn1) hn2
  have hPos : 0 < (1 - θ) * (dProdSqrt * σ₀W * normP1 * normP2) :=
    mul_pos (by linarith) hExpPos
  linarith

/-- Theorem 1.2(1c): Higher-trace Schatten interpolation
`opSq^r ≤ tr2r ≤ opSq^(r - 1) * hsSq` (`r ≥ 2`) forces `opSq ≤ hsSq` whenever `opSq > 0`,
with unique fixed point `opSq = hsSq` when `opSq^r = opSq^(r - 1) * hsSq`. -/
theorem paper6_thm1_2_schatten_2r_fixed_point
    {r : ℕ} (hr : 2 ≤ r) {opSq hsSq tr2r : ℝ}
    (hop : 0 < opSq)
    (hLo : opSq ^ r ≤ tr2r) (hHi : tr2r ≤ opSq ^ (r - 1) * hsSq) :
    opSq ≤ hsSq ∧ (opSq ^ r = opSq ^ (r - 1) * hsSq ↔ opSq = hsSq) := by
  have hpow : opSq ^ r = opSq ^ (r - 1) * opSq := by
    have hr1 : r = (r - 1) + 1 := by omega
    conv_lhs => rw [hr1, pow_succ]
  have hpos_pow : 0 < opSq ^ (r - 1) := pow_pos hop (r - 1)
  have hcomb : opSq ^ (r - 1) * opSq ≤ opSq ^ (r - 1) * hsSq := by
    rw [← hpow]
    exact hLo.trans hHi
  refine ⟨le_of_mul_le_mul_left hcomb hpos_pow, ?_⟩
  rw [hpow]
  exact mul_right_inj' hpos_pow.ne'

/-- Theorem 1.2(1d): Non-backtracking `Δ₄ = 0` parallelogram collapse on disjoint prime boxes
`P₁ ∩ P₂ = ∅`: if `a₁ b₂ a₃ b₄ = b₁ a₂ b₃ a₄` along a non-backtracking 4-cycle (`k₁ ≠ k₁'`,
`k₂ ≠ k₂'`) with edges `(k₁, k₂), (k₁', k₂), (k₁', k₂'), (k₁, k₂')`, then `a₁ = a₄`, `a₂ = a₃`,
`b₁ = b₂`, `b₃ = b₄` with `a₁ ≠ a₂`, `b₁ ≠ b₃`, `a₁ k₁ = a₂ k₁'`, and `b₁ k₂ = b₃ k₂'`. -/
theorem paper6_thm1_2_parallelogram_collapse
    {P₁ P₂ : Finset ℕ} (hDisj : Disjoint P₁ P₂)
    (hP₁prime : ∀ a ∈ P₁, Nat.Prime a) (hP₂prime : ∀ b ∈ P₂, Nat.Prime b)
    {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ k₁ k₁' k₂ k₂' twoN : ℕ}
    (ha₁ : a₁ ∈ P₁) (ha₂ : a₂ ∈ P₁) (ha₃ : a₃ ∈ P₁) (ha₄ : a₄ ∈ P₁)
    (hb₁ : b₁ ∈ P₂) (hb₂ : b₂ ∈ P₂) (hb₃ : b₃ ∈ P₂) (hb₄ : b₄ ∈ P₂)
    (hk₁_ne : k₁ ≠ k₁') (hk₂_ne : k₂ ≠ k₂')
    (he₁ : a₁ * k₁ + b₁ * k₂ = twoN)
    (he₂ : a₂ * k₁' + b₂ * k₂ = twoN)
    (he₃ : a₃ * k₁' + b₃ * k₂' = twoN)
    (he₄ : a₄ * k₁ + b₄ * k₂' = twoN)
    (hDelta0 : a₁ * b₂ * a₃ * b₄ = b₁ * a₂ * b₃ * a₄) :
    a₁ = a₄ ∧ a₂ = a₃ ∧ b₁ = b₂ ∧ b₃ = b₄ ∧ a₁ ≠ a₂ ∧ b₁ ≠ b₃ ∧
      a₁ * k₁ = a₂ * k₁' ∧ b₁ * k₂ = b₃ * k₂' := by
  have hp_a₁ := hP₁prime a₁ ha₁
  have hp_a₂ := hP₁prime a₂ ha₂
  have hp_a₃ := hP₁prime a₃ ha₃
  have hp_a₄ := hP₁prime a₄ ha₄
  have hp_b₁ := hP₂prime b₁ hb₁
  have hp_b₂ := hP₂prime b₂ hb₂
  have hp_b₃ := hP₂prime b₃ hb₃
  have hp_b₄ := hP₂prime b₄ hb₄
  have hne_ab : ∀ a ∈ P₁, ∀ b ∈ P₂, a ≠ b := by
    intro a ha b hb heq
    subst heq
    exact Finset.disjoint_left.mp hDisj ha hb
  have ha₁_prod : a₁ * a₃ = a₂ * a₄ := by
    have hcop_b₁ : Nat.Coprime a₁ b₁ :=
      (hp_a₁.coprime_iff_not_dvd).mpr (fun h => hne_ab a₁ ha₁ b₁ hb₁ ((hp_b₁.dvd_iff_eq hp_a₁.ne_one).mp h).symm)
    have hcop_b₃ : Nat.Coprime a₁ b₃ :=
      (hp_a₁.coprime_iff_not_dvd).mpr (fun h => hne_ab a₁ ha₁ b₃ hb₃ ((hp_b₃.dvd_iff_eq hp_a₁.ne_one).mp h).symm)
    have hcop_a_b : Nat.Coprime (a₁ * a₃) (b₁ * b₃) := by
      have hc31 : Nat.Coprime a₃ b₁ :=
        (hp_a₃.coprime_iff_not_dvd).mpr (fun h => hne_ab a₃ ha₃ b₁ hb₁ ((hp_b₁.dvd_iff_eq hp_a₃.ne_one).mp h).symm)
      have hc33 : Nat.Coprime a₃ b₃ :=
        (hp_a₃.coprime_iff_not_dvd).mpr (fun h => hne_ab a₃ ha₃ b₃ hb₃ ((hp_b₃.dvd_iff_eq hp_a₃.ne_one).mp h).symm)
      exact (hcop_b₁.mul_right hcop_b₃).mul (hc31.mul_right hc33)
    have hcop_a'_b' : Nat.Coprime (a₂ * a₄) (b₂ * b₄) := by
      have hc22 : Nat.Coprime a₂ b₂ :=
        (hp_a₂.coprime_iff_not_dvd).mpr (fun h => hne_ab a₂ ha₂ b₂ hb₂ ((hp_b₂.dvd_iff_eq hp_a₂.ne_one).mp h).symm)
      have hc24 : Nat.Coprime a₂ b₄ :=
        (hp_a₂.coprime_iff_not_dvd).mpr (fun h => hne_ab a₂ ha₂ b₄ hb₄ ((hp_b₄.dvd_iff_eq hp_a₂.ne_one).mp h).symm)
      have hc42 : Nat.Coprime a₄ b₂ :=
        (hp_a₄.coprime_iff_not_dvd).mpr (fun h => hne_ab a₄ ha₄ b₂ hb₂ ((hp_b₂.dvd_iff_eq hp_a₄.ne_one).mp h).symm)
      have hc44 : Nat.Coprime a₄ b₄ :=
        (hp_a₄.coprime_iff_not_dvd).mpr (fun h => hne_ab a₄ ha₄ b₄ hb₄ ((hp_b₄.dvd_iff_eq hp_a₄.ne_one).mp h).symm)
      exact (hc22.mul_right hc24).mul (hc42.mul_right hc44)
    have hd1 : (a₁ * a₃) ∣ (b₁ * b₃) * (a₂ * a₄) := ⟨b₂ * b₄, by linarith⟩
    have hd2 : (a₂ * a₄) ∣ (b₂ * b₄) * (a₁ * a₃) := ⟨b₁ * b₃, by linarith⟩
    exact Nat.dvd_antisymm (hcop_a_b.dvd_of_dvd_mul_left hd1) (hcop_a'_b'.dvd_of_dvd_mul_left hd2)
  have hb_prod : b₂ * b₄ = b₁ * b₃ := by
    have ha_pos : 0 < a₁ * a₃ := mul_pos hp_a₁.pos hp_a₃.pos
    have hrew : (a₁ * a₃) * (b₂ * b₄) = (a₁ * a₃) * (b₁ * b₃) := by
      calc
        (a₁ * a₃) * (b₂ * b₄) = a₁ * b₂ * a₃ * b₄ := by ring
        _ = b₁ * a₂ * b₃ * a₄ := hDelta0
        _ = (a₂ * a₄) * (b₁ * b₃) := by ring
        _ = (a₁ * a₃) * (b₁ * b₃) := by rw [← ha₁_prod]
    exact Nat.eq_of_mul_eq_mul_left ha_pos hrew
  have ha_cases : (a₁ = a₂ ∧ a₃ = a₄) ∨ (a₁ = a₄ ∧ a₃ = a₂) := by
    have hd : a₁ ∣ a₂ * a₄ := ⟨a₃, ha₁_prod.symm⟩
    rcases hp_a₁.dvd_mul.mp hd with h12 | h14
    · have he12 : a₁ = a₂ := ((hp_a₂.dvd_iff_eq hp_a₁.ne_one).mp h12).symm
      refine Or.inl ⟨he12, ?_⟩
      rw [he12] at ha₁_prod
      exact Nat.eq_of_mul_eq_mul_left hp_a₂.pos ha₁_prod
    · have he14 : a₁ = a₄ := ((hp_a₄.dvd_iff_eq hp_a₁.ne_one).mp h14).symm
      refine Or.inr ⟨he14, ?_⟩
      refine Nat.eq_of_mul_eq_mul_left hp_a₄.pos ?_
      calc
        a₄ * a₃ = a₁ * a₃ := by rw [he14]
        _ = a₂ * a₄ := ha₁_prod
        _ = a₄ * a₂ := mul_comm a₂ a₄
  have hb_cases : (b₂ = b₁ ∧ b₄ = b₃) ∨ (b₂ = b₃ ∧ b₄ = b₁) := by
    have hd : b₂ ∣ b₁ * b₃ := ⟨b₄, hb_prod.symm⟩
    rcases hp_b₂.dvd_mul.mp hd with h21 | h23
    · have he21 : b₂ = b₁ := ((hp_b₁.dvd_iff_eq hp_b₂.ne_one).mp h21).symm
      refine Or.inl ⟨he21, ?_⟩
      rw [he21] at hb_prod
      exact Nat.eq_of_mul_eq_mul_left hp_b₁.pos hb_prod
    · have he23 : b₂ = b₃ := ((hp_b₃.dvd_iff_eq hp_b₂.ne_one).mp h23).symm
      refine Or.inr ⟨he23, ?_⟩
      refine Nat.eq_of_mul_eq_mul_left hp_b₃.pos ?_
      calc
        b₃ * b₄ = b₂ * b₄ := by rw [he23]
        _ = b₁ * b₃ := hb_prod
        _ = b₃ * b₁ := mul_comm b₁ b₃
  have hnot_a12 : ¬ (a₁ = a₂ ∧ a₃ = a₄) := by
    rintro ⟨ha12, ha34⟩
    rcases hb_cases with ⟨hb21, _⟩ | ⟨hb23, hb41⟩
    · have hmul : a₁ * k₁ = a₁ * k₁' := by
        have he2' : a₁ * k₁' + b₁ * k₂ = twoN := by rwa [← ha12, hb21] at he₂
        linarith
      exact hk₁_ne (Nat.eq_of_mul_eq_mul_left hp_a₁.pos hmul)
    · have he1z : (a₁ : ℤ) * (k₁ : ℤ) + (b₁ : ℤ) * (k₂ : ℤ) = (twoN : ℤ) := by exact_mod_cast he₁
      have he2z : (a₁ : ℤ) * (k₁' : ℤ) + (b₂ : ℤ) * (k₂ : ℤ) = (twoN : ℤ) := by
        have h : a₁ * k₁' + b₂ * k₂ = twoN := by rwa [← ha12] at he₂
        exact_mod_cast h
      have he3z : (a₃ : ℤ) * (k₁' : ℤ) + (b₂ : ℤ) * (k₂' : ℤ) = (twoN : ℤ) := by
        have h : a₃ * k₁' + b₂ * k₂' = twoN := by rwa [← hb23] at he₃
        exact_mod_cast h
      have he4z : (a₃ : ℤ) * (k₁ : ℤ) + (b₁ : ℤ) * (k₂' : ℤ) = (twoN : ℤ) := by
        have h : a₃ * k₁ + b₁ * k₂' = twoN := by rwa [← ha34, hb41] at he₄
        exact_mod_cast h
      have hdiff1 : (a₁ : ℤ) * ((k₁ : ℤ) - (k₁' : ℤ)) = ((b₂ : ℤ) - (b₁ : ℤ)) * (k₂ : ℤ) := by
        linarith
      have hdiff2 : (a₃ : ℤ) * ((k₁ : ℤ) - (k₁' : ℤ)) = ((b₂ : ℤ) - (b₁ : ℤ)) * (k₂' : ℤ) := by
        linarith
      have hk1_diff_ne : (k₁ : ℤ) - (k₁' : ℤ) ≠ 0 :=
        sub_ne_zero.mpr (by exact_mod_cast hk₁_ne)
      have ha1_pos_z : (0 : ℤ) < (a₁ : ℤ) := by exact_mod_cast hp_a₁.pos
      have hb_diff_ne : (b₂ : ℤ) - (b₁ : ℤ) ≠ 0 := by
        intro hbz
        rw [hbz, zero_mul] at hdiff1
        exact mul_ne_zero ha1_pos_z.ne' hk1_diff_ne hdiff1
      have hcross : ((b₂ : ℤ) - (b₁ : ℤ)) * ((a₃ : ℤ) * (k₂ : ℤ) - (a₁ : ℤ) * (k₂' : ℤ)) = 0 := by
        linear_combination (a₁ : ℤ) * hdiff2 - (a₃ : ℤ) * hdiff1
      have hak_eq : (a₃ : ℤ) * (k₂ : ℤ) - (a₁ : ℤ) * (k₂' : ℤ) = 0 :=
        (mul_eq_zero.mp hcross).resolve_left hb_diff_ne
      have htwoN_pos : (0 : ℤ) < (twoN : ℤ) := by
        have hk_pos : 0 < k₁ ∨ 0 < k₁' := by omega
        rcases hk_pos with hk1p | hk1'p
        · have hpos : 0 < a₁ * k₁ := mul_pos hp_a₁.pos hk1p
          have : 0 < twoN := by omega
          exact_mod_cast this
        · have he2_orig : a₁ * k₁' + b₂ * k₂ = twoN := by rwa [← ha12] at he₂
          have hpos : 0 < a₁ * k₁' := mul_pos hp_a₁.pos hk1'p
          have : 0 < twoN := by omega
          exact_mod_cast this
      have ha_twoN : ((a₃ : ℤ) - (a₁ : ℤ)) * (twoN : ℤ) = 0 := by
        linear_combination - (a₃ : ℤ) * he1z + (a₁ : ℤ) * he4z + (b₁ : ℤ) * hak_eq
      have ha31 : (a₃ : ℤ) = (a₁ : ℤ) :=
        sub_eq_zero.mp ((mul_eq_zero.mp ha_twoN).resolve_right htwoN_pos.ne')
      rw [ha31] at hak_eq
      have hk2_eq_z : (k₂ : ℤ) = (k₂' : ℤ) :=
        mul_left_cancel₀ ha1_pos_z.ne' (sub_eq_zero.mp hak_eq)
      exact hk₂_ne (by exact_mod_cast hk2_eq_z)
  rcases ha_cases with ha_bad | ⟨ha14, ha32⟩
  · exact absurd ha_bad hnot_a12
  · have ha_ne : a₁ ≠ a₂ := by
      intro h12
      exact hnot_a12 ⟨h12, ha32.trans (h12.symm.trans ha14)⟩
    rcases hb_cases with ⟨hb21, hb43⟩ | ⟨hb23, hb41⟩
    · have hak : a₁ * k₁ = a₂ * k₁' := by
        have he2' : a₂ * k₁' + b₁ * k₂ = twoN := by rwa [hb21] at he₂
        linarith
      have hbk : b₁ * k₂ = b₃ * k₂' := by
        have he4' : a₁ * k₁ + b₃ * k₂' = twoN := by rwa [← ha14, hb43] at he₄
        linarith
      have hb_ne : b₁ ≠ b₃ := by
        intro hb13
        rw [hb13] at hbk
        exact hk₂_ne (Nat.eq_of_mul_eq_mul_left hp_b₃.pos hbk)
      exact ⟨ha14, ha32.symm, hb21.symm, hb43.symm, ha_ne, hb_ne, hak, hbk⟩
    · exfalso
      have he4' : a₁ * k₁ + b₁ * k₂' = twoN := by rwa [← ha14, hb41] at he₄
      have hmul : b₁ * k₂ = b₁ * k₂' := by linarith
      exact hk₂_ne (Nat.eq_of_mul_eq_mul_left hp_b₁.pos hmul)

/-
================================================================================
Section 1.5: Theorem 1.2(2) -- Universal 2r-Cycle Euclidean Divisibility
2N | Δ_{2r}, Cycle Non-Existence Below Scale, 2x2 and 3x3 Cramer Divisibility,
and Mod-p Divisibility Indicator Matrix Rank p - 1
================================================================================
-/

/-- The alternating `2r`-cycle determinant
`Δ_{2r}(m) = ∏_{j=0}^{r-1} a_{2j+1} b_{2j+2} - ∏_{j=0}^{r-1} b_{2j+1} a_{2j+2}`. -/
def cycleDet2r (r : ℕ) (aOdd bOdd aEven bEven : Fin r → ℤ) : ℤ :=
  (∏ j : Fin r, aOdd j * bEven j) - (∏ j : Fin r, bOdd j * aEven j)

/-- Cyclic successor `j ↦ (j + 1) mod r` on `Fin r` (`r ≥ 1`), as a permutation `Equiv.Perm (Fin r)`. -/
def finCyclicShift {r : ℕ} (hr : 0 < r) : Equiv.Perm (Fin r) where
  toFun j := ⟨(j.val + 1) % r, Nat.mod_lt _ hr⟩
  invFun j := ⟨(j.val + (r - 1)) % r, Nat.mod_lt _ hr⟩
  left_inv j := by
    ext
    dsimp only
    have hj : j.val < r := j.isLt
    have h1 : ((j.val + 1) % r + (r - 1)) % r = (j.val + r) % r := by
      rw [Nat.add_mod ((j.val + 1) % r), Nat.mod_mod, ← Nat.add_mod]
      have hadd : j.val + 1 + (r - 1) = j.val + r := by omega
      rw [hadd]
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hj]
  right_inv j := by
    ext
    dsimp only
    have hj : j.val < r := j.isLt
    have h1 : ((j.val + (r - 1)) % r + 1) % r = (j.val + r) % r := by
      rw [Nat.add_mod ((j.val + (r - 1)) % r), Nat.mod_mod, ← Nat.add_mod]
      have hadd : j.val + (r - 1) + 1 = j.val + r := by omega
      rw [hadd]
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hj]

/-- Helper: product of `Int.ModEq` congruences over any `Finset`. -/
private lemma finset_prod_modEq {α : Type*} (S : Finset α) {f g : α → ℤ} {m : ℤ}
    (h : ∀ x ∈ S, f x ≡ g x [ZMOD m]) :
    (∏ x ∈ S, f x) ≡ (∏ x ∈ S, g x) [ZMOD m] := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Int.ModEq.refl]
  | @insert a T haT ih =>
    rw [Finset.prod_insert haT, Finset.prod_insert haT]
    exact (h a (Finset.mem_insert_self a T)).mul
      (ih (fun x hx => h x (Finset.mem_insert_of_mem hx)))

/-- Helper: Bezout Euclid lemma `m ∣ x * K → IsCoprime K m → m ∣ x` over `ℤ`. -/
private lemma dvd_of_dvd_mul_of_isCoprime {m x K : ℤ}
    (hdvd : m ∣ x * K) (hcop : IsCoprime K m) : m ∣ x := by
  rcases hcop with ⟨u, v, huv⟩
  rcases hdvd with ⟨q, hq⟩
  refine ⟨u * q + x * v, ?_⟩
  calc
    x = x * 1 := (mul_one x).symm
    _ = x * (u * K + v * m) := by rw [huv]
    _ = u * (x * K) + m * (x * v) := by ring
    _ = u * (m * q) + m * (x * v) := by rw [hq]
    _ = m * (u * q + x * v) := by ring

/-- Theorem 1.2(2a), equation `(1.6)`: Universal Euclidean divisibility `2N ∣ Δ_{2r}(m)` for
every closed `2r`-cycle (`r ≥ 1`, including all `r ≥ 2`) on coprime vertices
`gcd(k₁^{(j)}, 2N) = gcd(k₂^{(j)}, 2N) = 1`. -/
theorem paper6_thm1_2_universal_2r_cycle_divisibility
    {r : ℕ} (hr : 0 < r) {twoN : ℤ}
    (k₁ k₂ aOdd bOdd aEven bEven : Fin r → ℤ)
    (hOddEdge : ∀ j : Fin r, aOdd j * k₁ j + bOdd j * k₂ j = twoN)
    (hEvenEdge : ∀ j : Fin r, aEven j * k₁ (finCyclicShift hr j) + bEven j * k₂ j = twoN)
    (hCop₁ : ∀ j : Fin r, IsCoprime (k₁ j) twoN)
    (hCop₂ : ∀ j : Fin r, IsCoprime (k₂ j) twoN) :
    twoN ∣ cycleDet2r r aOdd bOdd aEven bEven := by
  have hstep : ∀ j : Fin r,
      ((aOdd j * bEven j) * (k₁ j * k₂ j)) ≡
        ((bOdd j * aEven j) * (k₁ (finCyclicShift hr j) * k₂ j)) [ZMOD twoN] := by
    intro j
    rw [Int.modEq_iff_dvd]
    refine ⟨bOdd j * k₂ j + aEven j * k₁ (finCyclicShift hr j) - twoN, ?_⟩
    have ho := hOddEdge j
    have he := hEvenEdge j
    have h1 : aOdd j * k₁ j = twoN - bOdd j * k₂ j := by linarith
    have h2 : bEven j * k₂ j = twoN - aEven j * k₁ (finCyclicShift hr j) := by linarith
    calc
      (bOdd j * aEven j) * (k₁ (finCyclicShift hr j) * k₂ j) -
          (aOdd j * bEven j) * (k₁ j * k₂ j)
        = (bOdd j * k₂ j) * (aEven j * k₁ (finCyclicShift hr j)) -
            (aOdd j * k₁ j) * (bEven j * k₂ j) := by ring
      _ = (bOdd j * k₂ j) * (aEven j * k₁ (finCyclicShift hr j)) -
            (twoN - bOdd j * k₂ j) * (twoN - aEven j * k₁ (finCyclicShift hr j)) := by
            rw [h1, h2]
      _ = twoN * (bOdd j * k₂ j + aEven j * k₁ (finCyclicShift hr j) - twoN) := by ring
  have hprod := finset_prod_modEq (Finset.univ : Finset (Fin r)) (fun j _ => hstep j)
  have hlhs :
      (∏ j : Fin r, (aOdd j * bEven j) * (k₁ j * k₂ j)) =
        (∏ j : Fin r, aOdd j * bEven j) * ((∏ j : Fin r, k₁ j) * (∏ j : Fin r, k₂ j)) := by
    rw [Finset.prod_mul_distrib (f := fun j : Fin r => aOdd j * bEven j)
          (g := fun j : Fin r => k₁ j * k₂ j),
        Finset.prod_mul_distrib (f := k₁) (g := k₂)]
  have hrhs :
      (∏ j : Fin r, (bOdd j * aEven j) * (k₁ (finCyclicShift hr j) * k₂ j)) =
        (∏ j : Fin r, bOdd j * aEven j) * ((∏ j : Fin r, k₁ j) * (∏ j : Fin r, k₂ j)) := by
    rw [Finset.prod_mul_distrib (f := fun j : Fin r => bOdd j * aEven j)
          (g := fun j : Fin r => k₁ (finCyclicShift hr j) * k₂ j),
        Finset.prod_mul_distrib (f := fun j : Fin r => k₁ (finCyclicShift hr j)) (g := k₂)]
    have hperm : (∏ j : Fin r, k₁ (finCyclicShift hr j)) = ∏ j : Fin r, k₁ j :=
      Equiv.prod_comp (finCyclicShift hr) k₁
    rw [hperm]
  rw [hlhs, hrhs] at hprod
  have hdvd_prod :
      twoN ∣ cycleDet2r r aOdd bOdd aEven bEven *
        ((∏ j : Fin r, k₁ j) * (∏ j : Fin r, k₂ j)) := by
    rcases Int.modEq_iff_dvd.mp hprod.symm with ⟨q, hq⟩
    refine ⟨q, ?_⟩
    unfold cycleDet2r
    linarith
  have hcop_all : IsCoprime ((∏ j : Fin r, k₁ j) * (∏ j : Fin r, k₂ j)) twoN :=
    (IsCoprime.prod_left (fun j _ => hCop₁ j)).mul_left
      (IsCoprime.prod_left (fun j _ => hCop₂ j))
  exact dvd_of_dvd_mul_of_isCoprime hdvd_prod hcop_all

/-- Helper: product of bounded non-negative integers over `Fin r` is bounded by `B^r`. -/
private lemma fin_prod_le_pow {r : ℕ} {f : Fin r → ℤ} {B : ℤ}
    (h0 : ∀ j : Fin r, 0 ≤ f j) (hB : ∀ j : Fin r, f j ≤ B) :
    0 ≤ (∏ j : Fin r, f j) ∧ (∏ j : Fin r, f j) ≤ B ^ r := by
  constructor
  · exact Finset.prod_nonneg (fun j _ => h0 j)
  · calc
      (∏ j : Fin r, f j) ≤ ∏ _j : Fin r, B :=
        Finset.prod_le_prod (fun j _ => h0 j) (fun j _ => hB j)
      _ = B ^ r := by simp

/-- Theorem 1.2(2b): Below the scale threshold `(2M₁)^r (2M₂)^r < 2N`, no non-degenerate
(`Δ_{2r} ≠ 0`) closed `2r`-cycle on coprime vertices exists. -/
theorem paper6_thm1_2_no_nondegenerate_2r_cycle_below_scale
    {r : ℕ} (hr : 0 < r) {twoN M₁ M₂ : ℤ}
    (hN : 0 < twoN) (hM₁ : 0 ≤ M₁) (_hM₂ : 0 ≤ M₂)
    (hScale : (2 * M₁) ^ r * (2 * M₂) ^ r < twoN)
    (k₁ k₂ aOdd bOdd aEven bEven : Fin r → ℤ)
    (haOdd : ∀ j, 0 ≤ aOdd j ∧ aOdd j ≤ 2 * M₁)
    (haEven : ∀ j, 0 ≤ aEven j ∧ aEven j ≤ 2 * M₁)
    (hbOdd : ∀ j, 0 ≤ bOdd j ∧ bOdd j ≤ 2 * M₂)
    (hbEven : ∀ j, 0 ≤ bEven j ∧ bEven j ≤ 2 * M₂)
    (hOddEdge : ∀ j : Fin r, aOdd j * k₁ j + bOdd j * k₂ j = twoN)
    (hEvenEdge : ∀ j : Fin r, aEven j * k₁ (finCyclicShift hr j) + bEven j * k₂ j = twoN)
    (hCop₁ : ∀ j : Fin r, IsCoprime (k₁ j) twoN)
    (hCop₂ : ∀ j : Fin r, IsCoprime (k₂ j) twoN) :
    cycleDet2r r aOdd bOdd aEven bEven = 0 := by
  have hdvd := paper6_thm1_2_universal_2r_cycle_divisibility
    hr k₁ k₂ aOdd bOdd aEven bEven hOddEdge hEvenEdge hCop₁ hCop₂
  have hP1 := fin_prod_le_pow
    (f := fun j => aOdd j * bEven j) (B := (2 * M₁) * (2 * M₂))
    (fun j => mul_nonneg (haOdd j).1 (hbEven j).1)
    (fun j => mul_le_mul (haOdd j).2 (hbEven j).2 (hbEven j).1 (by linarith))
  have hP2 := fin_prod_le_pow
    (f := fun j => bOdd j * aEven j) (B := (2 * M₁) * (2 * M₂))
    (fun j => mul_nonneg (hbOdd j).1 (haEven j).1)
    (fun j => by
      dsimp only
      rw [mul_comm (bOdd j) (aEven j)]
      exact mul_le_mul (haEven j).2 (hbOdd j).2 (hbOdd j).1 (by linarith))
  rw [mul_pow] at hP1 hP2
  have hlt1 : (∏ j : Fin r, aOdd j * bEven j) < twoN := lt_of_le_of_lt hP1.2 hScale
  have hlt2 : (∏ j : Fin r, bOdd j * aEven j) < twoN := lt_of_le_of_lt hP2.2 hScale
  rcases hdvd with ⟨q, hq⟩
  have hLo : -twoN < cycleDet2r r aOdd bOdd aEven bEven := by
    unfold cycleDet2r; linarith
  have hHi : cycleDet2r r aOdd bOdd aEven bEven < twoN := by
    unfold cycleDet2r; linarith
  have hq0 : q = 0 := by
    by_contra hqne
    rcases lt_or_gt_of_ne hqne with hqneg | hqpos
    · have hqle : q ≤ -1 := by omega
      have hmul : twoN * q ≤ twoN * (-1) := mul_le_mul_of_nonneg_left hqle hN.le
      linarith
    · have hqge : 1 ≤ q := by omega
      have hmul : twoN * 1 ≤ twoN * q := mul_le_mul_of_nonneg_left hqge hN.le
      linarith
  rw [hq, hq0, mul_zero]

/-- Anchor-free `2 × 2` Cramer determinant for two 4-cycles sharing `(a₃, a₄)`:
`Δ_{2×2} = Y * X' - X * Y' = (b₁ a₂ b₃)(a₁' b₂' b₄') - (a₁ b₂ b₄)(b₁' a₂' b₃')`. -/
def cramerDet2x2 (X Y X' Y' : ℤ) : ℤ :=
  Y * X' - X * Y'

/-- Theorem 1.2(2c): Anchor-free `2 × 2` Cramer divisibility `2N ∣ Δ_{2×2}(C, C')` and exact
quotient formulas `(Δ_{2×2} / 2N) a₃ = Y ℓ' - Y' ℓ` and `(Δ_{2×2} / 2N) a₄ = X ℓ' - X' ℓ`. -/
theorem paper6_thm1_2_cramer_2x2_divisibility
    {X Y X' Y' a₃ a₄ twoN ℓ ℓ' : ℤ}
    (hC₁ : X * a₃ - Y * a₄ = twoN * ℓ)
    (hC₂ : X' * a₃ - Y' * a₄ = twoN * ℓ')
    (hCop : IsCoprime a₃ a₄) :
    cramerDet2x2 X Y X' Y' * a₃ = twoN * (Y * ℓ' - Y' * ℓ) ∧
    cramerDet2x2 X Y X' Y' * a₄ = twoN * (X * ℓ' - X' * ℓ) ∧
    twoN ∣ cramerDet2x2 X Y X' Y' := by
  have ha₃_eq : cramerDet2x2 X Y X' Y' * a₃ = twoN * (Y * ℓ' - Y' * ℓ) := by
    unfold cramerDet2x2
    linear_combination Y * hC₂ - Y' * hC₁
  have ha₄_eq : cramerDet2x2 X Y X' Y' * a₄ = twoN * (X * ℓ' - X' * ℓ) := by
    unfold cramerDet2x2
    linear_combination X * hC₂ - X' * hC₁
  refine ⟨ha₃_eq, ha₄_eq, ?_⟩
  rcases hCop with ⟨u, v, huv⟩
  refine ⟨u * (Y * ℓ' - Y' * ℓ) + v * (X * ℓ' - X' * ℓ), ?_⟩
  calc
    cramerDet2x2 X Y X' Y'
      = cramerDet2x2 X Y X' Y' * (u * a₃ + v * a₄) := by rw [huv, mul_one]
    _ = u * (cramerDet2x2 X Y X' Y' * a₃) + v * (cramerDet2x2 X Y X' Y' * a₄) := by ring
    _ = u * (twoN * (Y * ℓ' - Y' * ℓ)) + v * (twoN * (X * ℓ' - X' * ℓ)) := by
          rw [ha₃_eq, ha₄_eq]
    _ = twoN * (u * (Y * ℓ' - Y' * ℓ) + v * (X * ℓ' - X' * ℓ)) := by ring

/-- Theorem 1.2(2d): Degenerate `Δ_{2×2} = 0` rigidity on disjoint prime boxes `P₁ ∩ P₂ = ∅`:
when `a₁ ≠ a₂`, `(b₁ a₂ b₃)(a₁' b₂' b₄') = (a₁ b₂ b₄)(b₁' a₂' b₃')` forces `a₁ = a₁'`,
`a₂ = a₂'`, and exact multiset equality `{b₁, b₃, b₂', b₄'} = {b₂, b₄, b₁', b₃'}`. -/
theorem paper6_thm1_2_cramer_2x2_zero_rigidity
    {P₁ P₂ : Finset ℕ} (hDisj : Disjoint P₁ P₂)
    (hP₁prime : ∀ a ∈ P₁, Nat.Prime a) (hP₂prime : ∀ b ∈ P₂, Nat.Prime b)
    {a₁ a₂ a₁' a₂' b₁ b₂ b₃ b₄ b₁' b₂' b₃' b₄' : ℕ}
    (ha₁ : a₁ ∈ P₁) (ha₂ : a₂ ∈ P₁) (ha₁' : a₁' ∈ P₁) (ha₂' : a₂' ∈ P₁)
    (hb₁ : b₁ ∈ P₂) (hb₂ : b₂ ∈ P₂) (hb₃ : b₃ ∈ P₂) (hb₄ : b₄ ∈ P₂)
    (hb₁' : b₁' ∈ P₂) (hb₂' : b₂' ∈ P₂) (hb₃' : b₃' ∈ P₂) (hb₄' : b₄' ∈ P₂)
    (hne : a₁ ≠ a₂)
    (hZero : (b₁ * a₂ * b₃) * (a₁' * b₂' * b₄') = (a₁ * b₂ * b₄) * (b₁' * a₂' * b₃')) :
    a₁ = a₁' ∧ a₂ = a₂' ∧
    b₁ * b₃ * b₂' * b₄' = b₂ * b₄ * b₁' * b₃' ∧
    ({b₁, b₃, b₂', b₄'} : Multiset ℕ) = ({b₂, b₄, b₁', b₃'} : Multiset ℕ) := by
  have hp_a₁ := hP₁prime a₁ ha₁
  have hp_a₂ := hP₁prime a₂ ha₂
  have hp_a₁' := hP₁prime a₁' ha₁'
  have hp_a₂' := hP₁prime a₂' ha₂'
  have hp_b₁ := hP₂prime b₁ hb₁
  have hp_b₂ := hP₂prime b₂ hb₂
  have hp_b₃ := hP₂prime b₃ hb₃
  have hp_b₄ := hP₂prime b₄ hb₄
  have hp_b₁' := hP₂prime b₁' hb₁'
  have hp_b₂' := hP₂prime b₂' hb₂'
  have hp_b₃' := hP₂prime b₃' hb₃'
  have hp_b₄' := hP₂prime b₄' hb₄'
  have hcop_ab : ∀ a ∈ P₁, ∀ b ∈ P₂, Nat.Coprime a b := by
    intro a ha b hb
    refine ((hP₁prime a ha).coprime_iff_not_dvd).mpr (fun hd => ?_)
    have heq : a = b := (((hP₂prime b hb).dvd_iff_eq (hP₁prime a ha).ne_one).mp hd).symm
    subst heq
    exact Finset.disjoint_left.mp hDisj ha hb
  have ha₁_cop_B : Nat.Coprime a₁ (b₁ * b₃ * (b₂' * b₄')) :=
    ((hcop_ab a₁ ha₁ b₁ hb₁).mul_right (hcop_ab a₁ ha₁ b₃ hb₃)).mul_right
      ((hcop_ab a₁ ha₁ b₂' hb₂').mul_right (hcop_ab a₁ ha₁ b₄' hb₄'))
  have ha₁_dvd : a₁ ∣ (b₁ * b₃ * (b₂' * b₄')) * (a₂ * a₁') :=
    ⟨b₂ * b₄ * b₁' * a₂' * b₃', by linarith⟩
  have ha₁_dvd_aa : a₁ ∣ a₂ * a₁' := ha₁_cop_B.dvd_of_dvd_mul_left ha₁_dvd
  have ha₁_eq : a₁ = a₁' := by
    rcases hp_a₁.dvd_mul.mp ha₁_dvd_aa with h12 | h11'
    · exact absurd (((hp_a₂.dvd_iff_eq hp_a₁.ne_one).mp h12).symm) hne
    · exact ((hp_a₁'.dvd_iff_eq hp_a₁.ne_one).mp h11').symm
  subst ha₁_eq
  have hcancel_a₁ : a₂ * (b₁ * b₃ * b₂' * b₄') = a₂' * (b₂ * b₄ * b₁' * b₃') := by
    refine Nat.eq_of_mul_eq_mul_left hp_a₁.pos ?_
    linarith
  have ha₂_cop_R : Nat.Coprime a₂ (b₂ * b₄ * (b₁' * b₃')) :=
    ((hcop_ab a₂ ha₂ b₂ hb₂).mul_right (hcop_ab a₂ ha₂ b₄ hb₄)).mul_right
      ((hcop_ab a₂ ha₂ b₁' hb₁').mul_right (hcop_ab a₂ ha₂ b₃' hb₃'))
  have ha₂_dvd : a₂ ∣ (b₂ * b₄ * (b₁' * b₃')) * a₂' :=
    ⟨b₁ * b₃ * b₂' * b₄', by linarith⟩
  have ha₂_eq : a₂ = a₂' :=
    (((hp_a₂'.dvd_iff_eq hp_a₂.ne_one).mp (ha₂_cop_R.dvd_of_dvd_mul_left ha₂_dvd))).symm
  subst ha₂_eq
  have hb_prod : b₁ * b₃ * b₂' * b₄' = b₂ * b₄ * b₁' * b₃' :=
    Nat.eq_of_mul_eq_mul_left hp_a₂.pos hcancel_a₁
  refine ⟨rfl, rfl, hb_prod, ?_⟩
  have hperm_list : ∀ {p q r s : ℕ}, Nat.Prime p → Nat.Prime q → Nat.Prime r → Nat.Prime s →
      ((p * q * r * s).primeFactorsList : Multiset ℕ) = ({p, q, r, s} : Multiset ℕ) := by
    intro p q r s hp hq hr hs
    have h1 := Nat.perm_primeFactorsList_mul (mul_ne_zero (mul_ne_zero hp.ne_zero hq.ne_zero) hr.ne_zero) hs.ne_zero
    have h2 := Nat.perm_primeFactorsList_mul (mul_ne_zero hp.ne_zero hq.ne_zero) hr.ne_zero
    have h3 := Nat.perm_primeFactorsList_mul hp.ne_zero hq.ne_zero
    have hm1 : ((p * q * r * s).primeFactorsList : Multiset ℕ) =
        ((p * q * r).primeFactorsList : Multiset ℕ) + (s.primeFactorsList : Multiset ℕ) := by
      simpa only [Multiset.coe_add] using Multiset.coe_eq_coe.mpr h1
    have hm2 : ((p * q * r).primeFactorsList : Multiset ℕ) =
        ((p * q).primeFactorsList : Multiset ℕ) + (r.primeFactorsList : Multiset ℕ) := by
      simpa only [Multiset.coe_add] using Multiset.coe_eq_coe.mpr h2
    have hm3 : ((p * q).primeFactorsList : Multiset ℕ) =
        (p.primeFactorsList : Multiset ℕ) + (q.primeFactorsList : Multiset ℕ) := by
      simpa only [Multiset.coe_add] using Multiset.coe_eq_coe.mpr h3
    rw [hm1, hm2, hm3, Nat.primeFactorsList_prime hp, Nat.primeFactorsList_prime hq,
      Nat.primeFactorsList_prime hr, Nat.primeFactorsList_prime hs]
    change ({p} : Multiset ℕ) + {q} + {r} + {s} = {p, q, r, s}
    ext x
    simp [Multiset.count_cons]
  rw [← hperm_list hp_b₁ hp_b₃ hp_b₂' hp_b₄', ← hperm_list hp_b₂ hp_b₄ hp_b₁' hp_b₃', hb_prod]

/-- Cross-triangle `3 × 3` Cramer determinant for three 4-cycles cyclically sharing `(a₁, a₂, a₃)`:
`Δ_{3×3} = X₁₂ X₂₃ X₃₁ - Y₁₂ Y₂₃ Y₃₁`. -/
def cramerDet3x3 (X₁₂ Y₁₂ X₂₃ Y₂₃ X₃₁ Y₃₁ : ℤ) : ℤ :=
  X₁₂ * X₂₃ * X₃₁ - Y₁₂ * Y₂₃ * Y₃₁

/-- Theorem 1.2(2e): Cross-triangle `3 × 3` Cramer divisibility `2N ∣ Δ_{3×3}` and exact cyclic
quotient identity `(Δ_{3×3} / 2N) a₁ = ℓ₁₂ X₂₃ X₃₁ + ℓ₂₃ Y₁₂ X₃₁ + ℓ₃₁ Y₁₂ Y₂₃`. -/
theorem paper6_thm1_2_cramer_3x3_divisibility
    {a₁ a₂ a₃ X₁₂ Y₁₂ X₂₃ Y₂₃ X₃₁ Y₃₁ twoN ℓ₁₂ ℓ₂₃ ℓ₃₁ : ℤ}
    (h12 : a₁ * X₁₂ - a₂ * Y₁₂ = twoN * ℓ₁₂)
    (h23 : a₂ * X₂₃ - a₃ * Y₂₃ = twoN * ℓ₂₃)
    (h31 : a₃ * X₃₁ - a₁ * Y₃₁ = twoN * ℓ₃₁)
    (hCop₁ : IsCoprime a₁ twoN) :
    cramerDet3x3 X₁₂ Y₁₂ X₂₃ Y₂₃ X₃₁ Y₃₁ * a₁ =
      twoN * (ℓ₁₂ * X₂₃ * X₃₁ + ℓ₂₃ * Y₁₂ * X₃₁ + ℓ₃₁ * Y₁₂ * Y₂₃) ∧
    cramerDet3x3 X₁₂ Y₁₂ X₂₃ Y₂₃ X₃₁ Y₃₁ * a₂ =
      twoN * (ℓ₂₃ * X₃₁ * X₁₂ + ℓ₃₁ * Y₂₃ * X₁₂ + ℓ₁₂ * Y₂₃ * Y₃₁) ∧
    cramerDet3x3 X₁₂ Y₁₂ X₂₃ Y₂₃ X₃₁ Y₃₁ * a₃ =
      twoN * (ℓ₃₁ * X₁₂ * X₂₃ + ℓ₁₂ * Y₃₁ * X₂₃ + ℓ₂₃ * Y₃₁ * Y₁₂) ∧
    twoN ∣ cramerDet3x3 X₁₂ Y₁₂ X₂₃ Y₂₃ X₃₁ Y₃₁ := by
  have heq1 : cramerDet3x3 X₁₂ Y₁₂ X₂₃ Y₂₃ X₃₁ Y₃₁ * a₁ =
      twoN * (ℓ₁₂ * X₂₃ * X₃₁ + ℓ₂₃ * Y₁₂ * X₃₁ + ℓ₃₁ * Y₁₂ * Y₂₃) := by
    unfold cramerDet3x3
    linear_combination (X₂₃ * X₃₁) * h12 + (Y₁₂ * X₃₁) * h23 + (Y₁₂ * Y₂₃) * h31
  have heq2 : cramerDet3x3 X₁₂ Y₁₂ X₂₃ Y₂₃ X₃₁ Y₃₁ * a₂ =
      twoN * (ℓ₂₃ * X₃₁ * X₁₂ + ℓ₃₁ * Y₂₃ * X₁₂ + ℓ₁₂ * Y₂₃ * Y₃₁) := by
    unfold cramerDet3x3
    linear_combination (Y₂₃ * Y₃₁) * h12 + (X₃₁ * X₁₂) * h23 + (Y₂₃ * X₁₂) * h31
  have heq3 : cramerDet3x3 X₁₂ Y₁₂ X₂₃ Y₂₃ X₃₁ Y₃₁ * a₃ =
      twoN * (ℓ₃₁ * X₁₂ * X₂₃ + ℓ₁₂ * Y₃₁ * X₂₃ + ℓ₂₃ * Y₃₁ * Y₁₂) := by
    unfold cramerDet3x3
    linear_combination (Y₃₁ * X₂₃) * h12 + (Y₃₁ * Y₁₂) * h23 + (X₁₂ * X₂₃) * h31
  refine ⟨heq1, heq2, heq3, ?_⟩
  exact dvd_of_dvd_mul_of_isCoprime ⟨_, heq1⟩ hCop₁

/-- Mod-`p` divisibility indicator `1_{x₁ x₂ ≡ y₁ y₂ (mod p)}` on `(ZMod p)ˣ × (ZMod p)ˣ`. -/
def modPDivIndicator {p : ℕ} (p₁ p₂ : (ZMod p)ˣ × (ZMod p)ˣ) : ℝ :=
  if p₁.1 * p₂.1 = p₁.2 * p₂.2 then 1 else 0

/-- Row basis vector `r_u(x₁, y₁) = 1_{x₁ = u y₁}` for `u ∈ (ZMod p)ˣ`. -/
def modPRowMode {p : ℕ} (u : (ZMod p)ˣ) (p₁ : (ZMod p)ˣ × (ZMod p)ˣ) : ℝ :=
  if p₁.1 = u * p₁.2 then 1 else 0

/-- Column basis vector `c_u(x₂, y₂) = 1_{y₂ = u x₂}` for `u ∈ (ZMod p)ˣ`. -/
def modPColMode {p : ℕ} (u : (ZMod p)ˣ) (p₂ : (ZMod p)ˣ × (ZMod p)ˣ) : ℝ :=
  if p₂.2 = u * p₂.1 then 1 else 0

/-- Theorem 1.2(2f): Over `𝔽_pˣ`, the `(p-1)² × (p-1)²` divisibility indicator matrix
`1_{x₁ x₂ = y₁ y₂}` factors into `p - 1` pairwise orthogonal rank-1 outer products of norm
squared `p - 1 > 0` (establishing exact matrix rank `p - 1`). -/
theorem paper6_thm1_2_mod_p_divisibility_indicator_rank {p : ℕ} [Fact p.Prime] :
    (∀ p₁ p₂ : (ZMod p)ˣ × (ZMod p)ˣ,
      modPDivIndicator p₁ p₂ = ∑ u : (ZMod p)ˣ, modPRowMode u p₁ * modPColMode u p₂) ∧
    (∀ u v : (ZMod p)ˣ,
      (∑ p₁ : (ZMod p)ˣ × (ZMod p)ˣ, modPRowMode u p₁ * modPRowMode v p₁) =
        if u = v then ((p - 1 : ℕ) : ℝ) else 0) := by
  classical
  have hcard : Fintype.card (ZMod p)ˣ = p - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime (Fact.out : p.Prime)]
  constructor
  · intro p₁ p₂
    unfold modPDivIndicator modPRowMode modPColMode
    let u₀ : (ZMod p)ˣ := p₁.1 * p₁.2⁻¹
    have hrow : ∀ u : (ZMod p)ˣ, (p₁.1 = u * p₁.2) ↔ u = u₀ := by
      intro u
      constructor
      · intro h
        dsimp only [u₀]
        rw [h, mul_assoc, mul_inv_cancel, mul_one]
      · rintro rfl
        dsimp only [u₀]
        rw [mul_assoc, inv_mul_cancel, mul_one]
    simp_rw [hrow]
    have hsum :
        (∑ u : (ZMod p)ˣ, (if u = u₀ then (1 : ℝ) else 0) * (if p₂.2 = u * p₂.1 then 1 else 0)) =
        if p₂.2 = u₀ * p₂.1 then 1 else 0 := by
      have hite : ∀ u : (ZMod p)ˣ,
          (if u = u₀ then (1 : ℝ) else 0) * (if p₂.2 = u * p₂.1 then 1 else 0) =
          if u = u₀ then (if p₂.2 = u₀ * p₂.1 then 1 else 0) else 0 := by
        intro u
        by_cases hu : u = u₀
        · subst hu; simp
        · simp [hu]
      simp_rw [hite]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsum]
    have hequiv : (p₁.1 * p₂.1 = p₁.2 * p₂.2) ↔ (p₂.2 = u₀ * p₂.1) := by
      dsimp only [u₀]
      constructor
      · intro h
        calc
          p₂.2 = p₁.2⁻¹ * (p₁.2 * p₂.2) := by rw [← mul_assoc, inv_mul_cancel, one_mul]
          _ = p₁.2⁻¹ * (p₁.1 * p₂.1) := by rw [← h]
          _ = p₁.1 * p₁.2⁻¹ * p₂.1 := by rw [← mul_assoc, mul_comm p₁.2⁻¹ p₁.1]
      · intro h
        rw [h, ← mul_assoc, ← mul_assoc, mul_comm p₁.2 p₁.1, mul_assoc p₁.1, mul_inv_cancel, mul_one]
    by_cases hc : p₁.1 * p₂.1 = p₁.2 * p₂.2
    · rw [if_pos hc, if_pos (hequiv.mp hc)]
    · rw [if_neg hc, if_neg (fun h => hc (hequiv.mpr h))]
  · intro u v
    unfold modPRowMode
    rw [Fintype.sum_prod_type]
    by_cases huv : u = v
    · subst huv
      rw [if_pos rfl]
      have hinner : ∀ x₁ : (ZMod p)ˣ,
          (∑ y₁ : (ZMod p)ˣ, (if x₁ = u * y₁ then (1 : ℝ) else 0) *
            (if x₁ = u * y₁ then 1 else 0)) = 1 := by
        intro x₁
        have hy : ∀ y₁ : (ZMod p)ˣ, (x₁ = u * y₁) ↔ y₁ = u⁻¹ * x₁ := by
          intro y₁
          constructor
          · intro h; rw [h, ← mul_assoc, inv_mul_cancel, one_mul]
          · intro h; rw [h, ← mul_assoc, mul_inv_cancel, one_mul]
        simp_rw [hy]
        simp
      simp_rw [hinner]
      rw [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, mul_one]
    · rw [if_neg huv]
      refine Finset.sum_eq_zero (fun x₁ _ => Finset.sum_eq_zero (fun y₁ _ => ?_))
      by_cases h1 : x₁ = u * y₁
      · have h2 : x₁ ≠ v * y₁ := by
          intro hv_eq
          apply huv
          have hmul : u * y₁ = v * y₁ := h1.symm.trans hv_eq
          exact mul_right_cancel hmul
        rw [if_pos h1, if_neg h2, mul_zero]
      · rw [if_neg h1, zero_mul]

/-
================================================================================
Section 1.6: Theorem 1.2(3)-(4) -- Fourier-Free Ψ₁-Divisor Swap Bijection,
Distribution Level Infimum 2/3, and Small-Quotient Elimination Algebra
================================================================================
-/

/-- The 4-cycle determinant `Δ₄ = a₁ b₂ a₃ b₄ - b₁ a₂ b₃ a₄`. -/
def delta4 (a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ℤ) : ℤ :=
  a₁ * b₂ * a₃ * b₄ - b₁ * a₂ * b₃ * a₄

/-- Right-vertex Cramer cofactor `Ψ₁ = a₁ b₄ (a₃ - a₂) + b₃ a₂ (a₁ - a₄)`. -/
def cyclePsi1 (a₁ a₂ a₃ a₄ b₃ b₄ : ℤ) : ℤ :=
  a₁ * b₄ * (a₃ - a₂) + b₃ * a₂ * (a₁ - a₄)

/-- Right-vertex companion cofactor `Ψ₂ = a₃ b₂ (a₁ - a₄) + b₁ a₄ (a₃ - a₂)`. -/
def cyclePsi2 (a₁ a₂ a₃ a₄ b₁ b₂ : ℤ) : ℤ :=
  a₃ * b₂ * (a₁ - a₄) + b₁ * a₄ * (a₃ - a₂)

/-- Left-vertex Cramer cofactor `Φ₁ = b₁ a₂ (b₄ - b₃) + a₃ b₄ (b₂ - b₁)`. -/
def cyclePhi1 (a₂ a₃ b₁ b₂ b₃ b₄ : ℤ) : ℤ :=
  b₁ * a₂ * (b₄ - b₃) + a₃ * b₄ * (b₂ - b₁)

/-- Left-vertex companion cofactor `Φ₂ = a₁ b₂ (b₄ - b₃) + b₃ a₄ (b₂ - b₁)`. -/
def cyclePhi2 (a₁ a₄ b₁ b₂ b₃ b₄ : ℤ) : ℤ :=
  a₁ * b₂ * (b₄ - b₃) + b₃ * a₄ * (b₂ - b₁)

/-- Theorem 1.2(3a): Exact Cramer cofactor identities and 4-cycle vertex elimination formulas
`k₂ Δ₄ = 2N Ψ₁`, `k₂' Δ₄ = 2N Ψ₂`, `k₁ Δ₄ = 2N Φ₁`, `k₁' Δ₄ = 2N Φ₂`. -/
theorem paper6_thm1_2_psi_phi_cramer_identities
    (a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ k₁ k₁' k₂ k₂' twoN : ℤ)
    (he₁ : a₁ * k₁ + b₁ * k₂ = twoN)
    (he₂ : a₂ * k₁' + b₂ * k₂ = twoN)
    (he₃ : a₃ * k₁' + b₃ * k₂' = twoN)
    (he₄ : a₄ * k₁ + b₄ * k₂' = twoN) :
    (a₁ * cyclePhi1 a₂ a₃ b₁ b₂ b₃ b₄ + b₁ * cyclePsi1 a₁ a₂ a₃ a₄ b₃ b₄ =
      delta4 a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄) ∧
    (a₂ * cyclePhi2 a₁ a₄ b₁ b₂ b₃ b₄ + b₂ * cyclePsi1 a₁ a₂ a₃ a₄ b₃ b₄ =
      delta4 a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄) ∧
    (a₃ * cyclePhi2 a₁ a₄ b₁ b₂ b₃ b₄ + b₃ * cyclePsi2 a₁ a₂ a₃ a₄ b₁ b₂ =
      delta4 a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄) ∧
    (a₄ * cyclePhi1 a₂ a₃ b₁ b₂ b₃ b₄ + b₄ * cyclePsi2 a₁ a₂ a₃ a₄ b₁ b₂ =
      delta4 a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄) ∧
    (k₂ * delta4 a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ = twoN * cyclePsi1 a₁ a₂ a₃ a₄ b₃ b₄) ∧
    (k₂' * delta4 a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ = twoN * cyclePsi2 a₁ a₂ a₃ a₄ b₁ b₂) ∧
    (k₁ * delta4 a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ = twoN * cyclePhi1 a₂ a₃ b₁ b₂ b₃ b₄) ∧
    (k₁' * delta4 a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ = twoN * cyclePhi2 a₁ a₄ b₁ b₂ b₃ b₄) := by
  refine ⟨by unfold cyclePhi1 cyclePsi1 delta4; ring,
          by unfold cyclePhi2 cyclePsi1 delta4; ring,
          by unfold cyclePhi2 cyclePsi2 delta4; ring,
          by unfold cyclePhi1 cyclePsi2 delta4; ring,
          ?_, ?_, ?_, ?_⟩
  · unfold delta4 cyclePsi1
    linear_combination (a₁ * a₃ * b₄) * he₂ - (a₂ * b₃ * a₄) * he₁ -
      (a₁ * a₂ * b₄) * he₃ + (a₁ * a₂ * b₃) * he₄
  · unfold delta4 cyclePsi2
    linear_combination (a₁ * b₂ * a₃) * he₄ - (b₁ * a₂ * a₄) * he₃ -
      (b₂ * a₃ * a₄) * he₁ + (b₁ * a₃ * a₄) * he₂
  · unfold delta4 cyclePhi1
    linear_combination (b₂ * a₃ * b₄) * he₁ - (b₁ * a₃ * b₄) * he₂ +
      (b₁ * a₂ * b₄) * he₃ - (b₁ * a₂ * b₃) * he₄
  · unfold delta4 cyclePhi2
    linear_combination (a₁ * b₂ * b₄) * he₃ - (b₁ * b₃ * a₄) * he₂ -
      (a₁ * b₂ * b₃) * he₄ + (a₄ * b₂ * b₃) * he₁

/-- Theorem 1.2(3b), equation `(1.7)`: Fourier-free `Ψ₁`-divisor swap bijection (`CQ-1`):
(i) Every closed 4-cycle with `Δ₄ = 2N ℓ` (`2N ≠ 0`) satisfies `k₂ ℓ = Ψ₁` and
`(a₁ a₃ b₄) b₂ - (a₂ a₄ b₃) b₁ = 2N ℓ` (hence `(a₁ a₃ b₄) b₂ ≡ 2N ℓ (mod a₂ a₄ b₃)`);
(ii) Conversely, on the primitive locus `gcd(ℓ, a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄) = 1` (`ℓ ≠ 0`),
`k₂ ℓ = Ψ₁` and `(a₁ a₃ b₄) b₂ - (a₂ a₄ b₃) b₁ = 2N ℓ` force exact divisibility
`ℓ ∣ Φ₁, ℓ ∣ Φ₂, ℓ ∣ Ψ₂`, and setting `(k₁, k₁', k₂') := (Φ₁/ℓ, Φ₂/ℓ, Ψ₂/ℓ)` reconstructs
all four 4-cycle equations while uniquely determining `b₂ ∈ [M₂, 2M₂]` whenever `M₂ < a₂ a₄ b₃`. -/
theorem paper6_thm1_2_cq1_divisor_swap_bijection
    {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ twoN ℓ : ℤ} :
    (∀ k₁ k₁' k₂ k₂' : ℤ,
      twoN ≠ 0 →
      a₁ * k₁ + b₁ * k₂ = twoN →
      a₂ * k₁' + b₂ * k₂ = twoN →
      a₃ * k₁' + b₃ * k₂' = twoN →
      a₄ * k₁ + b₄ * k₂' = twoN →
      delta4 a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ = twoN * ℓ →
      k₂ * ℓ = cyclePsi1 a₁ a₂ a₃ a₄ b₃ b₄ ∧
      (a₁ * a₃ * b₄) * b₂ - (a₂ * a₄ * b₃) * b₁ = twoN * ℓ ∧
      ((a₁ * a₃ * b₄) * b₂) ≡ (twoN * ℓ) [ZMOD (a₂ * a₄ * b₃)]) ∧
    (∀ k₂ : ℤ,
      ℓ ≠ 0 →
      k₂ * ℓ = cyclePsi1 a₁ a₂ a₃ a₄ b₃ b₄ →
      (a₁ * a₃ * b₄) * b₂ - (a₂ * a₄ * b₃) * b₁ = twoN * ℓ →
      IsCoprime ℓ a₁ → IsCoprime ℓ a₂ → IsCoprime ℓ b₃ →
      ℓ ∣ cyclePhi1 a₂ a₃ b₁ b₂ b₃ b₄ ∧
      ℓ ∣ cyclePhi2 a₁ a₄ b₁ b₂ b₃ b₄ ∧
      ℓ ∣ cyclePsi2 a₁ a₂ a₃ a₄ b₁ b₂ ∧
      a₁ * (cyclePhi1 a₂ a₃ b₁ b₂ b₃ b₄ / ℓ) + b₁ * k₂ = twoN ∧
      a₂ * (cyclePhi2 a₁ a₄ b₁ b₂ b₃ b₄ / ℓ) + b₂ * k₂ = twoN ∧
      a₃ * (cyclePhi2 a₁ a₄ b₁ b₂ b₃ b₄ / ℓ) + b₃ * (cyclePsi2 a₁ a₂ a₃ a₄ b₁ b₂ / ℓ) = twoN ∧
      a₄ * (cyclePhi1 a₂ a₃ b₁ b₂ b₃ b₄ / ℓ) + b₄ * (cyclePsi2 a₁ a₂ a₃ a₄ b₁ b₂ / ℓ) = twoN) := by
  constructor
  · intro k₁ k₁' k₂ k₂' hN he₁ he₂ he₃ he₄ hDel
    have hid := paper6_thm1_2_psi_phi_cramer_identities
      a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ k₁ k₁' k₂ k₂' twoN he₁ he₂ he₃ he₄
    have hk₂ : twoN * (k₂ * ℓ) = twoN * cyclePsi1 a₁ a₂ a₃ a₄ b₃ b₄ := by
      calc
        twoN * (k₂ * ℓ) = k₂ * (twoN * ℓ) := by ring
        _ = k₂ * delta4 a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ := by rw [← hDel]
        _ = twoN * cyclePsi1 a₁ a₂ a₃ a₄ b₃ b₄ := hid.2.2.2.2.1
    have hcongr_eq : (a₁ * a₃ * b₄) * b₂ - (a₂ * a₄ * b₃) * b₁ = twoN * ℓ := by
      rw [← hDel]; unfold delta4; ring
    refine ⟨mul_left_cancel₀ hN hk₂, hcongr_eq, ?_⟩
    rw [Int.modEq_iff_dvd]
    refine ⟨-b₁, ?_⟩
    linarith
  · intro k₂ hℓ hk₂_psi hDel ha₁_cop ha₂_cop hb₃_cop
    have hDel_eq : delta4 a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ = twoN * ℓ := by
      unfold delta4; linarith
    have hc1 : a₁ * cyclePhi1 a₂ a₃ b₁ b₂ b₃ b₄ + b₁ * cyclePsi1 a₁ a₂ a₃ a₄ b₃ b₄ = twoN * ℓ := by
      rw [← hDel_eq]; unfold cyclePhi1 cyclePsi1 delta4; ring
    have hc2 : a₂ * cyclePhi2 a₁ a₄ b₁ b₂ b₃ b₄ + b₂ * cyclePsi1 a₁ a₂ a₃ a₄ b₃ b₄ = twoN * ℓ := by
      rw [← hDel_eq]; unfold cyclePhi2 cyclePsi1 delta4; ring
    have hc3 : a₃ * cyclePhi2 a₁ a₄ b₁ b₂ b₃ b₄ + b₃ * cyclePsi2 a₁ a₂ a₃ a₄ b₁ b₂ = twoN * ℓ := by
      rw [← hDel_eq]; unfold cyclePhi2 cyclePsi2 delta4; ring
    have hc4 : a₄ * cyclePhi1 a₂ a₃ b₁ b₂ b₃ b₄ + b₄ * cyclePsi2 a₁ a₂ a₃ a₄ b₁ b₂ = twoN * ℓ := by
      rw [← hDel_eq]; unfold cyclePhi1 cyclePsi2 delta4; ring
    rw [← hk₂_psi] at hc1 hc2
    have hd_a1phi1 : ℓ ∣ cyclePhi1 a₂ a₃ b₁ b₂ b₃ b₄ * a₁ :=
      ⟨twoN - b₁ * k₂, by linarith⟩
    have hd_phi1 : ℓ ∣ cyclePhi1 a₂ a₃ b₁ b₂ b₃ b₄ :=
      dvd_of_dvd_mul_of_isCoprime hd_a1phi1 ha₁_cop.symm
    have hd_a2phi2 : ℓ ∣ cyclePhi2 a₁ a₄ b₁ b₂ b₃ b₄ * a₂ :=
      ⟨twoN - b₂ * k₂, by linarith⟩
    have hd_phi2 : ℓ ∣ cyclePhi2 a₁ a₄ b₁ b₂ b₃ b₄ :=
      dvd_of_dvd_mul_of_isCoprime hd_a2phi2 ha₂_cop.symm
    rcases hd_phi1 with ⟨k₁, hk₁⟩
    rcases hd_phi2 with ⟨k₁', hk₁'⟩
    have hd_b3psi2 : ℓ ∣ cyclePsi2 a₁ a₂ a₃ a₄ b₁ b₂ * b₃ := by
      refine ⟨twoN - a₃ * k₁', ?_⟩
      rw [hk₁'] at hc3
      linarith
    have hd_psi2 : ℓ ∣ cyclePsi2 a₁ a₂ a₃ a₄ b₁ b₂ :=
      dvd_of_dvd_mul_of_isCoprime hd_b3psi2 hb₃_cop.symm
    rcases hd_psi2 with ⟨k₂', hk₂'⟩
    have hdiv1 : (ℓ * k₁) / ℓ = k₁ := Int.mul_ediv_cancel_left k₁ hℓ
    have hdiv2 : (ℓ * k₁') / ℓ = k₁' := Int.mul_ediv_cancel_left k₁' hℓ
    have hdiv3 : (ℓ * k₂') / ℓ = k₂' := Int.mul_ediv_cancel_left k₂' hℓ
    refine ⟨⟨k₁, hk₁⟩, ⟨k₁', hk₁'⟩, ⟨k₂', hk₂'⟩, ?_, ?_, ?_, ?_⟩
    · rw [hk₁, hdiv1]
      have hmul : ℓ * (a₁ * k₁ + b₁ * k₂) = ℓ * twoN := by
        rw [hk₁] at hc1; linarith
      exact mul_left_cancel₀ hℓ hmul
    · rw [hk₁', hdiv2]
      have hmul : ℓ * (a₂ * k₁' + b₂ * k₂) = ℓ * twoN := by
        rw [hk₁'] at hc2; linarith
      exact mul_left_cancel₀ hℓ hmul
    · rw [hk₁', hk₂', hdiv2, hdiv3]
      have hmul : ℓ * (a₃ * k₁' + b₃ * k₂') = ℓ * twoN := by
        rw [hk₁', hk₂'] at hc3; linarith
      exact mul_left_cancel₀ hℓ hmul
    · rw [hk₁, hk₂', hdiv1, hdiv3]
      have hmul : ℓ * (a₄ * k₁ + b₄ * k₂') = ℓ * twoN := by
        rw [hk₁, hk₂'] at hc4; linarith
      exact mul_left_cancel₀ hℓ hmul

/-- Theorem 1.2(3c), equation `(1.8)`: Distribution level infimum inequality
`θ_r(α₁, α₂) = (r α₁ + (r - 1) α₂) / (r (α₁ + α₂)) > r / (r + 1) ≥ 2 / 3`
across the entire contraction domain `r α₁ + α₂ > 1` for `r ≥ 2` and `0 < α₁ ≤ α₂ < 1/2`. -/
theorem paper6_thm1_2_level_infimum_two_thirds
    {r : ℕ} (hr : 2 ≤ r) {α₁ α₂ : ℝ}
    (hα₁ : 0 < α₁) (h12 : α₁ ≤ α₂) (hα₂ : α₂ < 1 / 2)
    (hContr : 1 < (r : ℝ) * α₁ + α₂) :
    (2 : ℝ) / 3 ≤ (r : ℝ) / ((r : ℝ) + 1) ∧
    (r : ℝ) / ((r : ℝ) + 1) <
      ((r : ℝ) * α₁ + ((r : ℝ) - 1) * α₂) / ((r : ℝ) * (α₁ + α₂)) := by
  have hr_real : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr_pos : (0 : ℝ) < (r : ℝ) := by linarith
  have hr1_pos : (0 : ℝ) < (r : ℝ) + 1 := by linarith
  have hden_pos : (0 : ℝ) < (r : ℝ) * (α₁ + α₂) := mul_pos hr_pos (by linarith)
  constructor
  · rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3) hr1_pos]
    linarith
  · rw [div_lt_div_iff₀ hr1_pos hden_pos]
    have hdiff :
        ((r : ℝ) * α₁ + ((r : ℝ) - 1) * α₂) * ((r : ℝ) + 1) -
          (r : ℝ) * ((r : ℝ) * (α₁ + α₂)) =
        (r : ℝ) * α₁ - α₂ := by
      ring
    have hra_gt : α₂ < (r : ℝ) * α₁ := by linarith
    linarith

/-- Theorem 1.2(4): Small-quotient elimination identity and dyadic prime-difference coprimality
`a₁ b₄ Ψ₂ = Ψ₁ a₄ b₁ + Δ₄ (a₁ - a₄)` and `gcd(a₁ b₄, |a₁ - a₄|) = 1` for distinct primes
`a₁ ≠ a₄ ∈ [M₁, 2M₁]` and prime `b₄ ≥ M₂ ≥ M₁`. -/
theorem paper6_thm1_2_small_quotient_elimination
    {a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ : ℤ} :
    a₁ * b₄ * cyclePsi2 a₁ a₂ a₃ a₄ b₁ b₂ =
      cyclePsi1 a₁ a₂ a₃ a₄ b₃ b₄ * a₄ * b₁ +
        delta4 a₁ a₂ a₃ a₄ b₁ b₂ b₃ b₄ * (a₁ - a₄) ∧
    (∀ {p₁ p₄ q₄ M₁ M₂ : ℕ},
      Nat.Prime p₁ → Nat.Prime p₄ → Nat.Prime q₄ →
      p₁ ≠ p₄ → M₁ ≤ p₁ → p₁ ≤ 2 * M₁ → M₁ ≤ p₄ → p₄ ≤ 2 * M₁ →
      M₁ ≤ M₂ → M₂ ≤ q₄ →
      Nat.Coprime (p₁ * q₄) (Int.natAbs ((p₁ : ℤ) - (p₄ : ℤ)))) := by
  constructor
  · unfold cyclePsi1 cyclePsi2 delta4
    ring
  · intro p₁ p₄ q₄ M₁ M₂ hp₁ hp₄ hq₄ hne h1lo h1hi h4lo h4hi hM12 hq4lo
    let d : ℕ := Int.natAbs ((p₁ : ℤ) - (p₄ : ℤ))
    have hd_pos : 0 < d := by
      dsimp only [d]
      exact Int.natAbs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast hne))
    have hd_le : d ≤ M₁ := by
      dsimp only [d]
      omega
    have hd_lt_p₁ : ¬ (p₁ ∣ d) := by
      intro hdiv
      have hle : p₁ ≤ d := Nat.le_of_dvd hd_pos hdiv
      -- If `p₁ ≤ d ≤ M₁` and `M₁ ≤ p₁`, then `p₁ = M₁` and `d = M₁`, forcing `p₄ = 2 * M₁ = 2 * p₁`,
      -- contradicting `Nat.Prime p₄` since `p₁ ≥ 2`
      have hp1M : p₁ = M₁ := by omega
      have hdM : d = M₁ := by omega
      have hp4_2M : p₄ = 2 * p₁ := by
        dsimp only [d] at hdM
        omega
      have hnot : ¬ Nat.Prime (2 * p₁) := Nat.not_prime_mul (by decide : (2 : ℕ) ≠ 1) hp₁.ne_one
      rw [← hp4_2M] at hnot
      exact hnot hp₄
    have hd_lt_q₄ : ¬ (q₄ ∣ d) := by
      intro hdiv
      have hle : q₄ ≤ d := Nat.le_of_dvd hd_pos hdiv
      have hq4M : q₄ = M₁ := by omega
      have hdM : d = M₁ := by omega
      have hp_cases : p₄ = 2 * q₄ ∨ p₁ = 2 * q₄ := by
        dsimp only [d] at hdM
        omega
      rcases hp_cases with hp4_eq | hp1_eq
      · exact Nat.not_prime_mul (by decide : (2 : ℕ) ≠ 1) hq₄.ne_one (hp4_eq ▸ hp₄)
      · exact Nat.not_prime_mul (by decide : (2 : ℕ) ≠ 1) hq₄.ne_one (hp1_eq ▸ hp₁)
    exact ((hp₁.coprime_iff_not_dvd).mpr hd_lt_p₁).mul
      ((hq₄.coprime_iff_not_dvd).mpr hd_lt_q₄)

end GoldbachZfcReduction


