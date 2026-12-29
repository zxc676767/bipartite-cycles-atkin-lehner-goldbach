/-
Paper 6, Module 3: Duality Conservation Laws, SL_3(Z) Factorization, 2D Voronoi
Self-Duality, 2 sigma_0^4 Diagonal Triangle Wall, Borel Matrix Shift, Cubic PSD
Trace, and Micro-Interval Goldbach Theorems (Theorems 1.5 and 1.6).

Formalizes Theorems 1.5 and 1.6 of Paper 6 in Lean 4 v4.15.0 + Mathlib4 v4.15.0
strictly from ZFC (`{propext, Classical.choice, Quot.sound}`).
-/
import GoldbachZfcReduction.Paper6HaarAndCycles
import GoldbachZfcReduction.Paper6NormalCoordAndAtkinLehner
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

open scoped BigOperators Matrix Classical

namespace GoldbachZfcReduction

/-
================================================================================
Section 3.1: Theorem 1.5 -- Conservation Laws, SL_3(Z) Factorization, 2D Voronoi
Self-Duality, 2 sigma_0^4 Sparse Triangle Wall, Five-Rung Hierarchy, Borel
Cross-Width Shift, Pythagorean Slice Identity, PSD Giant-Eigenspace Vice, and
Cubic Symmetric PSD Trace
================================================================================
-/

/-- The 8-variable exponent tuple after two Poisson flips on `{a₁, a₂, a₃, a₄, b₃, k₂, b₄^*, h}`:
indices `0..3` carry `α₁` (`a₁..a₄`), `4` carries `α₂` (`b₃`), `5` carries `1 - α₂` (`k₂`),
`6` carries `1 + α₁ - 2 α₂` (`b₄^*`), and `7` carries `2 α₁` (`h`). -/
def twoFlipVarExp (α₁ α₂ : ℝ) (i : Fin 8) : ℝ :=
  if i.val < 4 then α₁
  else if i.val = 4 then α₂
  else if i.val = 5 then 1 - α₂
  else if i.val = 6 then 1 + α₁ - 2 * α₂
  else 2 * α₁

private lemma nonempty_subsets_fin4_card :
    Fintype.card {S : Finset (Fin 4) // S.Nonempty} = 15 := by
  rw [Fintype.card_subtype]
  have hfeq :
      (Finset.univ : Finset (Finset (Fin 4))).filter (fun S => S.Nonempty) =
        (Finset.univ : Finset (Finset (Fin 4))).erase ∅ := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_true, Finset.mem_erase,
      Finset.nonempty_iff_ne_empty]
  rw [hfeq, Finset.card_erase_of_mem (Finset.mem_univ ∅), Finset.card_univ,
    Fintype.card_finset, Fintype.card_fin]
  norm_num

private def twoFlipSubSum (α₁ α₂ m : ℝ) (b4 b5 b6 b7 : Bool) : ℝ :=
  m * α₁ + (if b4 then α₂ else 0) + (if b5 then 1 - α₂ else 0) +
    (if b6 then 1 + α₁ - 2 * α₂ else 0) + (if b7 then 2 * α₁ else 0)

private lemma twoFlipSubSum_compl (α₁ α₂ m : ℝ) (b4 b5 b6 b7 : Bool) :
    twoFlipSubSum α₁ α₂ m b4 b5 b6 b7 +
      twoFlipSubSum α₁ α₂ (4 - m) (Bool.not b4) (Bool.not b5) (Bool.not b6) (Bool.not b7) =
      2 + 7 * α₁ - 2 * α₂ := by
  unfold twoFlipSubSum
  have hb : ∀ (b : Bool) (x : ℝ),
      (if b then x else 0) + (if Bool.not b then x else 0) = x := by
    intro b x; cases b <;> simp
  linear_combination
    hb b4 α₂ + hb b5 (1 - α₂) + hb b6 (1 + α₁ - 2 * α₂) + hb b7 (2 * α₁)

private lemma twoFlipSubSum_le_one_large
    {α₁ α₂ m : ℝ} (hα₁ : 0 < α₁) (h12 : α₁ ≤ α₂) (hα₂ : α₂ < (1 : ℝ) / 2)
    (hcontr : 1 < 2 * α₁ + α₂) (hm_split : m ≤ 2 ∨ m = 3 ∨ m = 4)
    (b4 b5 b6 b7 : Bool)
    (h1 : (b4 = false ∧ b5 = false ∧ b7 = false) ∨
          (b4 = true ∧ b5 = false ∧ b7 = false) ∨
          (b4 = false ∧ b5 = true ∧ b7 = false) ∨
          (b4 = false ∧ b5 = false ∧ b7 = true)) :
    twoFlipSubSum α₁ α₂ m b4 b5 b6 b7 < 2 * (1 + ((5 : ℝ) / 2) * α₁ - 2 * α₂) ∨
      (2 + 7 * α₁ - 2 * α₂) - twoFlipSubSum α₁ α₂ m b4 b5 b6 b7 <
        2 * (1 + ((5 : ℝ) / 2) * α₁ - 2 * α₂) := by
  unfold twoFlipSubSum
  have hs6_lo : 0 ≤ (if b6 then 1 + α₁ - 2 * α₂ else 0) := by cases b6 <;> simp <;> linarith
  have hs6_hi : (if b6 then 1 + α₁ - 2 * α₂ else 0) ≤ 1 + α₁ - 2 * α₂ := by
    cases b6 <;> simp <;> linarith
  rcases hm_split with hle2 | rfl | rfl
  · have hma : m * α₁ ≤ 2 * α₁ := mul_le_mul_of_nonneg_right hle2 hα₁.le
    left
    rcases h1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith
  · cases b6
    · left
      rcases h1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
        simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith
    · rcases h1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
      · left; simp only [Bool.false_eq_true, ↓reduceIte]; linarith
      · right; simp only [Bool.false_eq_true, ↓reduceIte]; linarith
      · right; simp only [Bool.false_eq_true, ↓reduceIte]; linarith
      · right; simp only [Bool.false_eq_true, ↓reduceIte]; linarith
  · rcases h1 with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · left; simp only [Bool.false_eq_true, ↓reduceIte]; linarith
    · right; simp only [Bool.false_eq_true, ↓reduceIte]; linarith
    · right; simp only [Bool.false_eq_true, ↓reduceIte]; linarith
    · right; simp only [Bool.false_eq_true, ↓reduceIte]; linarith

private lemma twoFlipSubSum_all
    {α₁ α₂ m : ℝ} (hα₁ : 0 < α₁) (h12 : α₁ ≤ α₂) (hα₂ : α₂ < (1 : ℝ) / 2)
    (hcontr : 1 < 2 * α₁ + α₂) (hm : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4)
    (b4 b5 b6 b7 : Bool) :
    twoFlipSubSum α₁ α₂ m b4 b5 b6 b7 < 2 * (1 + ((5 : ℝ) / 2) * α₁ - 2 * α₂) ∨
      (2 + 7 * α₁ - 2 * α₂) - twoFlipSubSum α₁ α₂ m b4 b5 b6 b7 <
        2 * (1 + ((5 : ℝ) / 2) * α₁ - 2 * α₂) := by
  have hm_split : m ≤ 2 ∨ m = 3 ∨ m = 4 := by
    rcases hm with rfl | rfl | rfl | rfl | rfl
    · left; norm_num
    · left; norm_num
    · left; norm_num
    · right; left; rfl
    · right; right; rfl
  have hcm_split : 4 - m ≤ 2 ∨ 4 - m = 3 ∨ 4 - m = 4 := by
    rcases hm with rfl | rfl | rfl | rfl | rfl
    · right; right; norm_num
    · right; left; norm_num
    · left; norm_num
    · left; norm_num
    · left; norm_num
  cases b4 <;> cases b5 <;> cases b7
  · exact twoFlipSubSum_le_one_large hα₁ h12 hα₂ hcontr hm_split false false b6 false
      (Or.inl ⟨rfl, rfl, rfl⟩)
  · exact twoFlipSubSum_le_one_large hα₁ h12 hα₂ hcontr hm_split false false b6 true
      (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))
  · exact twoFlipSubSum_le_one_large hα₁ h12 hα₂ hcontr hm_split false true b6 false
      (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
  · have hc := twoFlipSubSum_compl α₁ α₂ m false true b6 true
    simp only [Bool.not_true, Bool.not_false] at hc
    have hres := twoFlipSubSum_le_one_large hα₁ h12 hα₂ hcontr hcm_split
      true false (Bool.not b6) false (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
    rcases hres with hl | hr
    · right; linarith
    · left; linarith
  · exact twoFlipSubSum_le_one_large hα₁ h12 hα₂ hcontr hm_split true false b6 false
      (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
  · have hc := twoFlipSubSum_compl α₁ α₂ m true false b6 true
    simp only [Bool.not_true, Bool.not_false] at hc
    have hres := twoFlipSubSum_le_one_large hα₁ h12 hα₂ hcontr hcm_split
      false true (Bool.not b6) false (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)))
    rcases hres with hl | hr
    · right; linarith
    · left; linarith
  · have hc := twoFlipSubSum_compl α₁ α₂ m true true b6 false
    simp only [Bool.not_true, Bool.not_false] at hc
    have hres := twoFlipSubSum_le_one_large hα₁ h12 hα₂ hcontr hcm_split
      false false (Bool.not b6) true (Or.inr (Or.inr (Or.inr ⟨rfl, rfl, rfl⟩)))
    rcases hres with hl | hr
    · right; linarith
    · left; linarith
  · have hc := twoFlipSubSum_compl α₁ α₂ m true true b6 true
    simp only [Bool.not_true, Bool.not_false] at hc
    have hres := twoFlipSubSum_le_one_large hα₁ h12 hα₂ hcontr hcm_split
      false false (Bool.not b6) false (Or.inl ⟨rfl, rfl, rfl⟩)
    rcases hres with hl | hr
    · right; linarith
    · left; linarith

/-- Theorem 1.5(1a-c):
1. Super-scale 1D Poisson flip deficit: when `eQ > 2 * ev`, flipping a variable of exponent `ev`
   to modulus of exponent `eQ` changes `(1/4) E_tot - E_req` by `-(1/4)(eQ - 2 ev) < 0`.
2. Exhaustive 254-bipartition `(2,2)` Cauchy-Schwarz obstruction: across `0 < α₁ ≤ α₂ < 1/2` with
   `2 α₁ + α₂ > 1`, `∑_{i < 8} e_i = 2 + 7 α₁ - 2 α₂`, and every non-empty proper subset
   `U ⊂ Fin 8` satisfies `min(E(U), E(Uᶜ)) < 2 (1 + (5/2) α₁ - 2 α₂) = 2 E_req^{(2)}`.
3. 15-subset level-modulus product conservation: there are `15` non-empty subsets of `Fin 4`
   (`{a₂, a₄, b₃, k₂}`), and for every subset `S`, `(∏_{i ∈ S} w_i) * (∏_{i ∉ S} w_i) = w₀ w₁ w₂ w₃`. -/
theorem paper6_thm1_5_conservation_laws_and_bipartition_deficit :
    (∀ {ev eQ : ℝ}, 2 * ev < eQ →
      ((1 : ℝ) / 4) * (eQ - 2 * ev) - (((1 : ℝ) / 2) * eQ - ev) =
        - (((1 : ℝ) / 4) * (eQ - 2 * ev)) ∧
      - (((1 : ℝ) / 4) * (eQ - 2 * ev)) < 0) ∧
    (∀ {α₁ α₂ : ℝ} (U : Finset (Fin 8)),
      0 < α₁ → α₁ ≤ α₂ → α₂ < (1 : ℝ) / 2 → 1 < 2 * α₁ + α₂ →
      U.Nonempty → U ≠ Finset.univ →
      (∑ i : Fin 8, twoFlipVarExp α₁ α₂ i) = 2 + 7 * α₁ - 2 * α₂ ∧
      min (∑ i ∈ U, twoFlipVarExp α₁ α₂ i)
          (∑ i ∈ Finset.univ \ U, twoFlipVarExp α₁ α₂ i) <
        2 * (1 + ((5 : ℝ) / 2) * α₁ - 2 * α₂)) ∧
    (Fintype.card {S : Finset (Fin 4) // S.Nonempty} = 15 ∧
      ∀ {R : Type*} [CommMonoid R] (w : Fin 4 → R) (S : Finset (Fin 4)),
        (∏ i ∈ S, w i) * (∏ i ∈ Finset.univ \ S, w i) = w 0 * w 1 * w 2 * w 3) := by
  refine ⟨?_, ?_, ?_⟩
  · intro ev eQ hsuper
    exact ⟨by ring, by linarith⟩
  · intro α₁ α₂ U hα₁ h12 hα₂ hcontr _hne _hproper
    have hv0 : (0 : Fin 8).val = 0 := rfl
    have hv1 : (1 : Fin 8).val = 1 := rfl
    have hv2 : (2 : Fin 8).val = 2 := rfl
    have hv3 : (3 : Fin 8).val = 3 := rfl
    have hv4 : (4 : Fin 8).val = 4 := rfl
    have hv5 : (5 : Fin 8).val = 5 := rfl
    have hv6 : (6 : Fin 8).val = 6 := rfl
    have hv7 : (7 : Fin 8).val = 7 := rfl
    have htot : (∑ i : Fin 8, twoFlipVarExp α₁ α₂ i) = 2 + 7 * α₁ - 2 * α₂ := by
      rw [Fin.sum_univ_eight]
      simp only [twoFlipVarExp, hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7]
      norm_num
      ring
    refine ⟨htot, ?_⟩
    have hcomp :
        (∑ i ∈ U, twoFlipVarExp α₁ α₂ i) +
          (∑ i ∈ Finset.univ \ U, twoFlipVarExp α₁ α₂ i) = 2 + 7 * α₁ - 2 * α₂ := by
      rw [add_comm, Finset.sum_sdiff (Finset.subset_univ U), htot]
    let m : ℝ :=
      (if (0 : Fin 8) ∈ U then (1 : ℝ) else 0) +
      (if (1 : Fin 8) ∈ U then 1 else 0) +
      (if (2 : Fin 8) ∈ U then 1 else 0) +
      (if (3 : Fin 8) ∈ U then 1 else 0)
    have hsmall_factor :
        (((if (0 : Fin 8) ∈ U then α₁ else 0) +
          (if (1 : Fin 8) ∈ U then α₁ else 0)) +
          (if (2 : Fin 8) ∈ U then α₁ else 0)) +
          (if (3 : Fin 8) ∈ U then α₁ else 0) = m * α₁ := by
      dsimp only [m]
      by_cases b0 : (0 : Fin 8) ∈ U <;> by_cases b1 : (1 : Fin 8) ∈ U <;>
        by_cases b2 : (2 : Fin 8) ∈ U <;> by_cases b3 : (3 : Fin 8) ∈ U <;>
        simp only [b0, b1, b2, b3, ↓reduceIte] <;> ring
    have hU_expand :
        (∑ i ∈ U, twoFlipVarExp α₁ α₂ i) =
          m * α₁ +
          (if (decide ((4 : Fin 8) ∈ U)) = true then α₂ else 0) +
          (if (decide ((5 : Fin 8) ∈ U)) = true then 1 - α₂ else 0) +
          (if (decide ((6 : Fin 8) ∈ U)) = true then 1 + α₁ - 2 * α₂ else 0) +
          (if (decide ((7 : Fin 8) ∈ U)) = true then 2 * α₁ else 0) := by
      have hfilter :
          (∑ i ∈ U, twoFlipVarExp α₁ α₂ i) =
            ∑ i : Fin 8, if i ∈ U then twoFlipVarExp α₁ α₂ i else 0 := by
        rw [← Finset.sum_filter, Finset.filter_univ_mem]
      rw [hfilter, Fin.sum_univ_eight]
      simp only [twoFlipVarExp, hv0, hv1, hv2, hv3, hv4, hv5, hv6, hv7, decide_eq_true_eq]
      norm_num
      rw [hsmall_factor]
    have hm_cases : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 := by
      dsimp only [m]
      by_cases b0 : (0 : Fin 8) ∈ U <;> by_cases b1 : (1 : Fin 8) ∈ U <;>
        by_cases b2 : (2 : Fin 8) ∈ U <;> by_cases b3 : (3 : Fin 8) ∈ U <;>
        simp only [b0, b1, b2, b3, ↓reduceIte] <;>
        norm_num
    rw [min_lt_iff]
    have hEV : (∑ i ∈ Finset.univ \ U, twoFlipVarExp α₁ α₂ i) =
        (2 + 7 * α₁ - 2 * α₂) - (∑ i ∈ U, twoFlipVarExp α₁ α₂ i) := by linarith
    rw [hEV, hU_expand]
    exact twoFlipSubSum_all hα₁ h12 hα₂ hcontr hm_cases
      (decide ((4 : Fin 8) ∈ U)) (decide ((5 : Fin 8) ∈ U))
      (decide ((6 : Fin 8) ∈ U)) (decide ((7 : Fin 8) ∈ U))
  · refine ⟨nonempty_subsets_fin4_card, ?_⟩
    intro R _ w S
    rw [mul_comm, Finset.prod_sdiff (Finset.subset_univ S), Fin.prod_univ_four]

/-- Factored long-element Bruhat-cell `SL₃(ℤ)` Plucker Kloosterman product across coprime moduli
`(D₁, D₂)` (paired with the congruence decoupling proof in
`paper6_thm1_5_sl3_plucker_kloosterman_factorization`). -/
noncomputable def sl3PluckerKloostermanSum
    (D₁ D₂ : ℕ) [NeZero D₁] [NeZero D₂]
    (m₁ n₁ : ZMod D₁) (m₂ n₂ : ZMod D₂) : ℂ :=
  ∑ x : (ZMod D₁)ˣ × (ZMod D₂)ˣ,
    eZMod D₁ (m₁ * (x.1 : ZMod D₁) +
      (- n₁ * (D₂ : ZMod D₁)) * ((x.1⁻¹ : (ZMod D₁)ˣ) : ZMod D₁)) *
    eZMod D₂ (m₂ * (x.2 : ZMod D₂) +
      (- n₂ * (D₁ : ZMod D₂)) * ((x.2⁻¹ : (ZMod D₂)ˣ) : ZMod D₂))

/-- Theorem 1.5(1d): `SL₃(ℤ)` Plucker congruence decoupling and positive-linear-twist
Kloosterman factorization `S_{w₀}(m₁, m₂, n₁, n₂; D₁, D₂) = S(m₁, -n₁ D₂; D₁) S(m₂, -n₂ D₁; D₂)`
for coprime `(D₁, D₂)`. -/
theorem paper6_thm1_5_sl3_plucker_kloosterman_factorization
    {D₁ D₂ : ℕ} [NeZero D₁] [NeZero D₂] (_hcop : Nat.Coprime D₁ D₂)
    (m₁ n₁ : ZMod D₁) (m₂ n₂ : ZMod D₂) :
    (∀ B₁ B₂ C₁ C₂ : ℤ,
      ((D₁ : ℤ) * C₂ + B₁ * B₂ + (D₂ : ℤ) * C₁) ≡ 0 [ZMOD ((D₁ : ℤ) * (D₂ : ℤ))] →
      (B₁ * B₂ ≡ (- (D₂ : ℤ) * C₁) [ZMOD (D₁ : ℤ)] ∧
       B₁ * B₂ ≡ (- (D₁ : ℤ) * C₂) [ZMOD (D₂ : ℤ)])) ∧
    sl3PluckerKloostermanSum D₁ D₂ m₁ n₁ m₂ n₂ =
      kloostermanSum D₁ m₁ (- n₁ * (D₂ : ZMod D₁)) *
        kloostermanSum D₂ m₂ (- n₂ * (D₁ : ZMod D₂)) := by
  constructor
  · intro B₁ B₂ C₁ C₂ hplucker
    rcases Int.modEq_iff_dvd.mp hplucker.symm with ⟨q, hq⟩
    constructor
    · rw [Int.modEq_iff_dvd]
      refine ⟨C₂ - (D₂ : ℤ) * q, ?_⟩
      linarith
    · rw [Int.modEq_iff_dvd]
      refine ⟨C₁ - (D₁ : ℤ) * q, ?_⟩
      linarith
  · unfold sl3PluckerKloostermanSum kloostermanSum
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum]

/-- Theorem 1.5(2): `2D` `GL₂` Voronoi-Poisson zero-mode decay exponent `2 α₂ - 1 ≤ -98 / 1000 < 0`
on `α₂ ≤ 0.451` and exact non-zero self-duality conservation identity
`(B^*² / M₁⁴) * √((M₁³ / B^*) * (M₁⁵ / B^*)) = B^*` for all `B^*, M₁ > 0`. -/
theorem paper6_thm1_5_voronoi_2d_self_duality
    {Bs M₁ α₂ : ℝ} (hBs : 0 < Bs) (hM₁ : 0 < M₁) (hα₂ : α₂ ≤ (451 : ℝ) / 1000) :
    2 * α₂ - 1 ≤ - ((98 : ℝ) / 1000) ∧
    (Bs ^ 2 / M₁ ^ 4) * Real.sqrt ((M₁ ^ 3 / Bs) * (M₁ ^ 5 / Bs)) = Bs := by
  refine ⟨by linarith, ?_⟩
  have hBs_ne : Bs ≠ 0 := hBs.ne'
  have hM₁4_ne : M₁ ^ 4 ≠ 0 := pow_ne_zero 4 hM₁.ne'
  have hpos : 0 < M₁ ^ 4 / Bs := div_pos (pow_pos hM₁ 4) hBs
  have hsq : (M₁ ^ 3 / Bs) * (M₁ ^ 5 / Bs) = (M₁ ^ 4 / Bs) * (M₁ ^ 4 / Bs) := by
    field_simp [hBs_ne]
    ring
  rw [hsq, Real.sqrt_mul_self hpos.le]
  field_simp [hBs_ne, hM₁4_ne]
  ring

/-- Theorem 1.5(3), equation `(1.16)`: Symmetric-diagonal ZFC `2 σ₀⁴` sparse occupancy `L¹`
triangle wall: for any finite domain `Ω`, active subset `S_pos ⊆ Ω`, and non-negative functions
`W, M : ι → ℝ` with `W = 0` outside `S_pos`,
`∑_{x ∈ Ω} |W(x) - M(x)| = ∑_{x ∈ Ω} W(x) + ∑_{x ∈ Ω} M(x) - 2 ∑_{x ∈ S_pos} min(W(x), M(x))`,
and when `∑_{x ∈ Ω} W(x) = ∑_{x ∈ Ω} M(x)`,
`∑_{x ∈ Ω} |W(x) - M(x)| = 2 ∑_{x ∈ Ω} M(x) - 2 ∑_{x ∈ S_pos} min(W(x), M(x)) ≥ 2 ∑_{x ∈ Ω} M(x) - 2 ∑_{x ∈ S_pos} M(x)`. -/
theorem paper6_thm1_5_sparse_occupancy_triangle_wall
    {ι : Type*} (Ω S_pos : Finset ι) (hsub : S_pos ⊆ Ω)
    (W M : ι → ℝ)
    (_hW_nonneg : ∀ x ∈ Ω, 0 ≤ W x)
    (hM_nonneg : ∀ x ∈ Ω, 0 ≤ M x)
    (hW_supp : ∀ x ∈ Ω, x ∉ S_pos → W x = 0) :
    (∑ x ∈ Ω, |W x - M x|) =
      (∑ x ∈ Ω, W x) + (∑ x ∈ Ω, M x) - 2 * (∑ x ∈ S_pos, min (W x) (M x)) ∧
    ((∑ x ∈ Ω, W x) = (∑ x ∈ Ω, M x) →
      (∑ x ∈ Ω, |W x - M x|) =
        2 * (∑ x ∈ Ω, M x) - 2 * (∑ x ∈ S_pos, min (W x) (M x)) ∧
      2 * (∑ x ∈ Ω, M x) - 2 * (∑ x ∈ S_pos, M x) ≤ (∑ x ∈ Ω, |W x - M x|)) := by
  have hpoint : ∀ x ∈ Ω, |W x - M x| = W x + M x - 2 * min (W x) (M x) := by
    intro x _
    by_cases hle : W x ≤ M x
    · rw [min_eq_left hle, abs_of_nonpos (sub_nonpos.mpr hle)]
      ring
    · push_neg at hle
      rw [min_eq_right hle.le, abs_of_pos (sub_pos.mpr hle)]
      ring
  have hmin_sub : (∑ x ∈ S_pos, min (W x) (M x)) = ∑ x ∈ Ω, min (W x) (M x) := by
    refine Finset.sum_subset hsub (fun x hxΩ hxS => ?_)
    rw [hW_supp x hxΩ hxS, min_eq_left (hM_nonneg x hxΩ)]
  have hmain :
      (∑ x ∈ Ω, |W x - M x|) =
        (∑ x ∈ Ω, W x) + (∑ x ∈ Ω, M x) - 2 * (∑ x ∈ S_pos, min (W x) (M x)) := by
    calc
      (∑ x ∈ Ω, |W x - M x|)
        = ∑ x ∈ Ω, (W x + M x - 2 * min (W x) (M x)) := Finset.sum_congr rfl hpoint
      _ = (∑ x ∈ Ω, W x) + (∑ x ∈ Ω, M x) - 2 * (∑ x ∈ Ω, min (W x) (M x)) := by
            rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = (∑ x ∈ Ω, W x) + (∑ x ∈ Ω, M x) - 2 * (∑ x ∈ S_pos, min (W x) (M x)) := by
            rw [hmin_sub]
  refine ⟨hmain, ?_⟩
  intro hmean
  have heq :
      (∑ x ∈ Ω, |W x - M x|) =
        2 * (∑ x ∈ Ω, M x) - 2 * (∑ x ∈ S_pos, min (W x) (M x)) := by
    rw [hmain, hmean]; ring
  refine ⟨heq, ?_⟩
  have hmin_le : (∑ x ∈ S_pos, min (W x) (M x)) ≤ ∑ x ∈ S_pos, M x :=
    Finset.sum_le_sum (fun x _ => min_le_right (W x) (M x))
  linarith

/-- Theorem 1.5(4a-b), equation `(1.17)`:
1. Unconditional cross-modulus exponent `1 - (3/2) α₂` strictly beats `1 + α₁ - 2 α₂`, ZFC
   Deshouillers-Iwaniec `1/2 + 3 α₁ - 2 α₂`, and conditional single-form `GL₄ + Auto-GRH`
   `3 α₁ - α₂` across `1/3 < α₁ ≤ α₂ ≤ 0.451`, while physical non-negative 4-cycles sharpen
   `1 - (3/2) α₂` to `1 - α₁ - α₂`, and all four centered limits converge to `1 - 2 α` at
   `α₁ = α₂ = α`.
2. Prime Ramanujan zero-mode identity: for prime `p` and `m : ZMod p`,
   `kloostermanSum p 0 m = p - 1` if `m = 0` and `-1` if `m ≠ 0`. -/
theorem paper6_thm1_5_five_rung_hierarchy_and_ramanujan_zero_mode
    {p : ℕ} [Fact p.Prime] (m : ZMod p) :
    (∀ {α₁ α₂ : ℝ}, (1 : ℝ) / 3 < α₁ → α₁ ≤ α₂ → α₂ ≤ (451 : ℝ) / 1000 →
      1 - ((3 : ℝ) / 2) * α₂ < 1 + α₁ - 2 * α₂ ∧
      1 - ((3 : ℝ) / 2) * α₂ < (1 : ℝ) / 2 + 3 * α₁ - 2 * α₂ ∧
      1 - ((3 : ℝ) / 2) * α₂ < 3 * α₁ - α₂ ∧
      1 - α₁ - α₂ < 1 - ((3 : ℝ) / 2) * α₂) ∧
    (∀ α : ℝ,
      1 - α - α = 1 - 2 * α ∧
      1 - ((1 : ℝ) / 2) * α - ((3 : ℝ) / 2) * α = 1 - 2 * α) ∧
    kloostermanSum p 0 m = if m = 0 then ((p : ℂ) - 1) else - 1 := by
  refine ⟨?_, ?_, ?_⟩
  · intro α₁ α₂ h1 h12 h2
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · intro α
    exact ⟨by ring, by ring⟩
  · have hp : p.Prime := Fact.out
    letI : Fact (1 < p) := ⟨hp.one_lt⟩
    -- Reindex `(ZMod p)ˣ` by `x ↦ x⁻¹`
    have hreidx :
        kloostermanSum p 0 m = ∑ x : (ZMod p)ˣ, eZMod p (m * (x : ZMod p)) := by
      unfold kloostermanSum
      refine (Equiv.sum_comp (Equiv.inv (ZMod p)ˣ)
        (fun x => eZMod p (0 * (x : ZMod p) + m * ((x⁻¹ : (ZMod p)ˣ) : ZMod p)))).symm.trans ?_
      refine Finset.sum_congr rfl (fun x _ => ?_)
      dsimp only [Equiv.inv_apply]
      rw [zero_mul, zero_add, inv_inv]
    rw [hreidx]
    by_cases hm : m = 0
    · subst hm
      rw [if_pos rfl]
      have he0 : ∀ x : (ZMod p)ˣ, eZMod p ((0 : ZMod p) * (x : ZMod p)) = 1 := by
        intro x
        rw [zero_mul, ← Int.cast_zero, eZMod_intCast, Int.cast_zero, zero_div,
          ← Int.cast_zero, eRat_int]
      simp_rw [he0]
      rw [Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient p,
        Nat.totient_prime hp, nsmul_eq_mul, mul_one, Nat.cast_sub hp.one_lt.le, Nat.cast_one]
    · rw [if_neg hm]
      let um : (ZMod p)ˣ := Units.mk0 m hm
      have hmul_reidx :
          (∑ x : (ZMod p)ˣ, eZMod p (m * (x : ZMod p))) =
            ∑ u : (ZMod p)ˣ, eZMod p (u : ZMod p) := by
        refine Finset.sum_bij (fun (x : (ZMod p)ˣ) _ => um * x)
          (fun _ _ => Finset.mem_univ _)
          (fun _ _ _ _ h => mul_left_cancel h)
          (fun u _ => ⟨um⁻¹ * u, Finset.mem_univ _, mul_inv_cancel_left um u⟩)
          (fun x _ => ?_)
        dsimp only [um]
        rw [Units.val_mul]
        rfl
      rw [hmul_reidx]
      -- Complete the unit sum to all of `ZMod p` by adding `0`
      have hfull_zero : (∑ z : ZMod p, eZMod p z) = 0 := by
        let S : ℂ := ∑ z : ZMod p, eZMod p z
        have hshift : eZMod p 1 * S = S := by
          dsimp only [S]
          rw [Finset.mul_sum]
          have h1 : ∀ z : ZMod p, eZMod p 1 * eZMod p z = eZMod p (1 + z) :=
            fun z => (eZMod_add 1 z).symm
          simp_rw [h1]
          exact Equiv.sum_comp (Equiv.addLeft (1 : ZMod p)) (fun z => eZMod p z)
        have he1_ne : eZMod p 1 ≠ 1 := by
          unfold eZMod eRat
          rw [ZMod.val_one p]
          convert (Complex.isPrimitiveRoot_exp p hp.ne_zero).ne_one hp.one_lt using 2
          push_cast
          ring
        have hsub0 : (eZMod p 1 - 1) * S = 0 := by
          calc
            (eZMod p 1 - 1) * S = eZMod p 1 * S - S := by ring
            _ = 0 := by rw [hshift, sub_self]
        exact (mul_eq_zero.mp hsub0).resolve_left (sub_ne_zero.mpr he1_ne)
      have hsplit :
          (∑ z : ZMod p, eZMod p z) =
            eZMod p 0 + ∑ z ∈ (Finset.univ : Finset (ZMod p)).erase 0, eZMod p z := by
        rw [Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
      have hunits_eq :
          (∑ u : (ZMod p)ˣ, eZMod p (u : ZMod p)) =
            ∑ z ∈ (Finset.univ : Finset (ZMod p)).erase 0, eZMod p z := by
        refine Finset.sum_bij (fun (u : (ZMod p)ˣ) _ => (u : ZMod p)) ?_ ?_ ?_ ?_
        · intro u _
          exact Finset.mem_erase.mpr ⟨Units.ne_zero u, Finset.mem_univ _⟩
        · intro u₁ _ u₂ _ h
          exact Units.ext h
        · intro z hz
          exact ⟨Units.mk0 z (Finset.mem_erase.mp hz).1, Finset.mem_univ _, rfl⟩
        · intros; rfl
      have he0 : eZMod p 0 = 1 := by
        rw [← Int.cast_zero, eZMod_intCast, Int.cast_zero, zero_div, ← Int.cast_zero, eRat_int]
      rw [hunits_eq]
      have hlin : (1 : ℂ) + (∑ z ∈ (Finset.univ : Finset (ZMod p)).erase 0, eZMod p z) = 0 := by
        rw [← he0, ← hsplit, hfull_zero]
      exact eq_neg_of_add_eq_zero_right hlin

/-- Base lower-triangular element `γ₀ = [[1, 0], [s, 1]] ∈ Γ₀(s)`. -/
def borelGamma0 (s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  mat2x2 1 0 s 1

/-- Upper-triangular Borel scaling element `B_r = [[√r, y / √r], [0, 1 / √r]] ∈ B(ℝ)`. -/
noncomputable def borelUpper (r y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  mat2x2 (Real.sqrt r) (y / Real.sqrt r) 0 (1 / Real.sqrt r)

/-- Inverse upper-triangular Borel element `B_r⁻¹ = [[1 / √r, -y / √r], [0, √r]]`. -/
noncomputable def borelUpperInv (r y : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  mat2x2 (1 / Real.sqrt r) (- y / Real.sqrt r) 0 (Real.sqrt r)

/-- Theorem 1.5(4c): Fixed-base Borel factorization `W_r^{(r s)} = γ₀ B_r`, cross-width shift
`(W_{r'}^{(r' s)})⁻¹ W_r^{(r s)} = B_{r'}⁻¹ B_r = [[√(r/r'), (y_r - y_{r'})/√(r' r)], [0, √(r'/r)]]`,
rational shift reciprocity `s (y_r / r - y_{r'} / r') = (r - r') / (r r') + (w₀ - w₀')`,
right-translate subgroup condition `D ≡ C (mod r)`, and Frobenius pushforward divisibility
`a₁ a₂ ∣ N_{Kuz} ↔ (a₁ ∣ b₄^* ∧ a₂ ∣ b₃^*)`. -/
theorem paper6_thm1_5_borel_factorization_and_ind_divisibility
    {r r' s y y' w₀ w₀' : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (hbez : r * w₀ - s * y = 1) (hbez' : r' * w₀' - s * y' = 1) :
    borelGamma0 s * borelUpper r y = atkinLehnerMatrix r s y w₀ ∧
    (let WrInv' := borelUpperInv r' y' * borelGamma0 (- s)
     WrInv' * atkinLehnerMatrix r' s y' w₀' = 1 ∧
     WrInv' * atkinLehnerMatrix r s y w₀ =
       mat2x2 (Real.sqrt (r / r')) ((y - y') / Real.sqrt (r' * r))
         0 (Real.sqrt (r' / r))) ∧
    s * (y / r - y' / r') = (r - r') / (r * r') + (w₀ - w₀') ∧
    (∀ (A B C D rZ sZ : ℤ),
      mat2x2 A B (sZ * C) D * mat2x2 1 0 (- sZ) 1 =
        mat2x2 (A - B * sZ) B (sZ * (C - D)) D ∧
      (sZ ≠ 0 → ((rZ * sZ) ∣ (sZ * (C - D)) ↔ D ≡ C [ZMOD rZ]))) ∧
    (∀ {a₁ a₂ a₃ a₄ b₃s b₄s : ℤ},
      IsCoprime a₁ a₂ → IsCoprime (a₂ * a₃ * a₄) a₁ → IsCoprime (a₁ * a₃ * a₄) a₂ →
      ((a₁ * a₂) ∣ kuznetsovDualPoly b₃s b₄s a₁ a₂ a₃ a₄ ↔ (a₁ ∣ b₄s ∧ a₂ ∣ b₃s))) := by
  have hsr : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
  have hsr' : Real.sqrt r' ≠ 0 := (Real.sqrt_pos.mpr hr').ne'
  have hsq : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hr.le
  have hsq' : Real.sqrt r' * Real.sqrt r' = r' := Real.mul_self_sqrt hr'.le
  have hfac : ∀ {r₀ y₀ w₀₀ : ℝ}, 0 < r₀ → r₀ * w₀₀ - s * y₀ = 1 →
      borelGamma0 s * borelUpper r₀ y₀ = atkinLehnerMatrix r₀ s y₀ w₀₀ := by
    intro r₀ y₀ w₀₀ hr₀ hb₀
    have hsr₀ : Real.sqrt r₀ ≠ 0 := (Real.sqrt_pos.mpr hr₀).ne'
    have hsq₀ : Real.sqrt r₀ * Real.sqrt r₀ = r₀ := Real.mul_self_sqrt hr₀.le
    dsimp only [borelGamma0, borelUpper, atkinLehnerMatrix]
    rw [mat2x2_mul]
    have h00 : 1 * Real.sqrt r₀ + 0 * 0 = Real.sqrt r₀ := by ring
    have h01 : 1 * (y₀ / Real.sqrt r₀) + 0 * (1 / Real.sqrt r₀) = y₀ / Real.sqrt r₀ := by ring
    have h10 : s * Real.sqrt r₀ + 1 * 0 = s * Real.sqrt r₀ := by ring
    have h11 : s * (y₀ / Real.sqrt r₀) + 1 * (1 / Real.sqrt r₀) = w₀₀ * Real.sqrt r₀ := by
      field_simp [hsr₀]
      linear_combination w₀₀ * hsq₀.symm - hb₀
    rw [h00, h01, h10, h11]
  have hgam_inv : borelGamma0 (- s) * borelGamma0 s = 1 := by
    dsimp only [borelGamma0]
    rw [mat2x2_mul, ← mat2x2_one]
    have h1 : -s * 1 + 1 * s = 0 := by ring
    rw [h1]
    simp only [mul_one, mul_zero, zero_mul, add_zero, zero_add]
  have hB_inv : borelUpperInv r' y' * borelUpper r' y' = 1 := by
    dsimp only [borelUpperInv, borelUpper]
    rw [mat2x2_mul, ← mat2x2_one]
    have h00 : (1 / Real.sqrt r') * Real.sqrt r' + (-y' / Real.sqrt r') * 0 = 1 := by
      field_simp [hsr']
    have h01 : (1 / Real.sqrt r') * (y' / Real.sqrt r') +
        (-y' / Real.sqrt r') * (1 / Real.sqrt r') = 0 := by ring
    have h10 : (0 : ℝ) * Real.sqrt r' + Real.sqrt r' * 0 = 0 := by ring
    have h11 : (0 : ℝ) * (y' / Real.sqrt r') + Real.sqrt r' * (1 / Real.sqrt r') = 1 := by
      field_simp [hsr']
    rw [h00, h01, h10, h11]
  refine ⟨hfac hr hbez, ?_, ?_, ?_, ?_⟩
  · intro WrInv'
    have hleft_cancel : ∀ M : Matrix (Fin 2) (Fin 2) ℝ,
        WrInv' * (borelGamma0 s * M) = borelUpperInv r' y' * M := by
      intro M
      dsimp only [WrInv']
      calc
        (borelUpperInv r' y' * borelGamma0 (-s)) * (borelGamma0 s * M)
          = borelUpperInv r' y' * ((borelGamma0 (-s) * borelGamma0 s) * M) := by
              simp only [Matrix.mul_assoc]
        _ = borelUpperInv r' y' * M := by rw [hgam_inv, Matrix.one_mul]
    refine ⟨?_, ?_⟩
    · rw [← hfac hr' hbez', hleft_cancel, hB_inv]
    · rw [← hfac hr hbez, hleft_cancel]
      dsimp only [borelUpperInv, borelUpper]
      rw [mat2x2_mul]
      have h00 : (1 / Real.sqrt r') * Real.sqrt r + (-y' / Real.sqrt r') * 0 =
          Real.sqrt (r / r') := by
        rw [Real.sqrt_div hr.le]
        ring
      have h01 : (1 / Real.sqrt r') * (y / Real.sqrt r) +
          (-y' / Real.sqrt r') * (1 / Real.sqrt r) =
          (y - y') / Real.sqrt (r' * r) := by
        rw [Real.sqrt_mul hr'.le r]
        field_simp [hsr, hsr']
        ring
      have h10 : (0 : ℝ) * Real.sqrt r + Real.sqrt r' * 0 = 0 := by ring
      have h11 : (0 : ℝ) * (y / Real.sqrt r) + Real.sqrt r' * (1 / Real.sqrt r) =
          Real.sqrt (r' / r) := by
        rw [Real.sqrt_div hr'.le]
        ring
      rw [h00, h01, h10, h11]
  · field_simp [hr.ne', hr'.ne']
    linear_combination r * hbez' - r' * hbez
  · intro A B C D rZ sZ
    refine ⟨?_, ?_⟩
    · rw [mat2x2_mul]
      have h00 : A * 1 + B * (-sZ) = A - B * sZ := by ring
      have h01 : A * 0 + B * 1 = B := by ring
      have h10 : sZ * C * 1 + D * (-sZ) = sZ * (C - D) := by ring
      have h11 : sZ * C * 0 + D * 1 = D := by ring
      rw [h00, h01, h10, h11]
    · intro hsZ
      rw [mul_comm rZ sZ, mul_dvd_mul_iff_left hsZ, Int.modEq_iff_dvd]
  · intro a₁ a₂ a₃ a₄ b₃s b₄s hcop12 hcop_234_1 hcop_134_2
    have heucl : ∀ {m x K : ℤ}, m ∣ x * K → IsCoprime K m → m ∣ x := by
      intro m x K ⟨q, hq⟩ ⟨u, v, huv⟩
      refine ⟨u * q + x * v, ?_⟩
      calc
        x = x * (u * K + v * m) := by rw [huv, mul_one]
        _ = u * (x * K) + m * (x * v) := by ring
        _ = u * (m * q) + m * (x * v) := by rw [hq]
        _ = m * (u * q + x * v) := by ring
    constructor
    · intro hdvd
      rcases hdvd with ⟨q, hq⟩
      have hd1 : a₁ ∣ b₄s * (a₂ * a₃ * a₄) := by
        refine ⟨a₂ * a₃ * b₄s + a₄ * (a₃ - a₂) * b₃s - a₂ * q, ?_⟩
        unfold kuznetsovDualPoly at hq
        linear_combination - hq
      have hd2 : a₂ ∣ b₃s * (a₁ * a₃ * a₄) := by
        refine ⟨a₁ * q - a₃ * (a₁ - a₄) * b₄s + a₁ * a₄ * b₃s, ?_⟩
        unfold kuznetsovDualPoly at hq
        linear_combination hq
      exact ⟨heucl hd1 hcop_234_1, heucl hd2 hcop_134_2⟩
    · rintro ⟨⟨q₄, hq₄⟩, ⟨q₃, hq₃⟩⟩
      refine ⟨a₃ * (a₁ - a₄) * q₄ + a₄ * (a₃ - a₂) * q₃, ?_⟩
      unfold kuznetsovDualPoly
      rw [hq₄, hq₃]
      ring

/-- Theorem 1.5(4d):
1. Simple-graph edge uniqueness: on coprime vertices `gcd(k₁, k₂) = 1` with `|a - a'| < k₂`,
   `a k₁ + b k₂ = 2N = a' k₁ + b' k₂` forces `a = a'` and `b = b'`.
2. Exact Pythagorean Frobenius / Hilbert-Schmidt slice identity: for pairwise disjoint-support
   complex matrices `{A^{(a)}}_{a ∈ P₁}`, `‖∑_{a ∈ P₁} u_a A^{(a)}‖_HS² = ∑_{a ∈ P₁} ‖u_a‖² ‖A^{(a)}‖_HS²`. -/
theorem paper6_thm1_5_disjoint_slice_pythagorean_hs
    {α β γ : Type*} [DecidableEq α]
    (P₁ : Finset α) (I₁ : Finset β) (I₂ : Finset γ)
    (A : α → β → γ → ℂ)
    (hdisj : ∀ a ∈ P₁, ∀ a' ∈ P₁, a ≠ a' → ∀ i ∈ I₁, ∀ j ∈ I₂, A a i j * star (A a' i j) = 0)
    (u : α → ℂ) :
    (∀ {a a' b b' k₁ k₂ twoN : ℤ},
      0 < k₂ → IsCoprime k₁ k₂ → |a - a'| < k₂ →
      a * k₁ + b * k₂ = twoN → a' * k₁ + b' * k₂ = twoN →
      a = a' ∧ b = b') ∧
    (∑ i ∈ I₁, ∑ j ∈ I₂, ‖∑ a ∈ P₁, u a * A a i j‖ ^ 2) =
      ∑ a ∈ P₁, ‖u a‖ ^ 2 * (∑ i ∈ I₁, ∑ j ∈ I₂, ‖A a i j‖ ^ 2) := by
  constructor
  · intro a a' b b' k₁ k₂ twoN hk₂ hcop hlt he1 he2
    have hdiff : (a - a') * k₁ = k₂ * (b' - b) := by linarith
    rcases hcop with ⟨x, y, hxy⟩
    have hdvd : k₂ ∣ (a - a') := by
      refine ⟨x * (b' - b) + (a - a') * y, ?_⟩
      calc
        a - a' = (a - a') * (x * k₁ + y * k₂) := by rw [hxy, mul_one]
        _ = x * ((a - a') * k₁) + k₂ * ((a - a') * y) := by ring
        _ = x * (k₂ * (b' - b)) + k₂ * ((a - a') * y) := by rw [hdiff]
        _ = k₂ * (x * (b' - b) + (a - a') * y) := by ring
    have ha_eq : a = a' := by
      by_contra hne
      have hpos : 0 < |a - a'| := abs_pos.mpr (sub_ne_zero.mpr hne)
      have hge : k₂ ≤ |a - a'| := Int.le_of_dvd hpos ((dvd_abs k₂ (a - a')).mpr hdvd)
      linarith
    have hb_eq : b = b' := by
      rw [ha_eq, sub_self, zero_mul] at hdiff
      have h0 : b' - b = 0 := (mul_eq_zero.mp hdiff.symm).resolve_left hk₂.ne'
      linarith
    exact ⟨ha_eq, hb_eq⟩
  · have hnorm_re : ∀ z : ℂ, ‖z‖ ^ 2 = (z * star z).re := by
      intro z
      rw [RCLike.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    have hpoint : ∀ i ∈ I₁, ∀ j ∈ I₂,
        ‖∑ a ∈ P₁, u a * A a i j‖ ^ 2 = ∑ a ∈ P₁, ‖u a‖ ^ 2 * ‖A a i j‖ ^ 2 := by
      intro i hi j hj
      rw [hnorm_re]
      have hexp :
          (∑ a ∈ P₁, u a * A a i j) * star (∑ a' ∈ P₁, u a' * A a' i j) =
            ∑ a ∈ P₁, (u a * star (u a)) * (A a i j * star (A a i j)) := by
        rw [star_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun a ha => ?_)
        rw [Finset.mul_sum]
        have hcollapse :
            (∑ a' ∈ P₁, (u a * A a i j) * star (u a' * A a' i j)) =
              ∑ a' ∈ P₁, if a' = a then (u a * star (u a)) * (A a i j * star (A a i j)) else 0 := by
          refine Finset.sum_congr rfl (fun a' ha' => ?_)
          by_cases haa' : a' = a
          · subst haa'
            rw [if_pos rfl, star_mul']
            ring
          · rw [if_neg haa', star_mul']
            calc
              (u a * A a i j) * (star (u a') * star (A a' i j))
                = (u a * star (u a')) * (A a i j * star (A a' i j)) := by ring
              _ = 0 := by rw [hdisj a ha a' ha' (Ne.symm haa') i hi j hj, mul_zero]
        rw [hcollapse, Finset.sum_ite_eq' P₁ a, if_pos ha]
      rw [hexp, Complex.re_sum]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      have hm_norm : ‖u a‖ ^ 2 * ‖A a i j‖ ^ 2 = ‖u a * A a i j‖ ^ 2 := by
        rw [norm_mul, mul_pow]
      rw [hm_norm, hnorm_re (u a * A a i j), star_mul']
      congr 1
      ring
    calc
      (∑ i ∈ I₁, ∑ j ∈ I₂, ‖∑ a ∈ P₁, u a * A a i j‖ ^ 2)
        = ∑ i ∈ I₁, ∑ j ∈ I₂, ∑ a ∈ P₁, ‖u a‖ ^ 2 * ‖A a i j‖ ^ 2 :=
            Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun j hj => hpoint i hi j hj))
      _ = ∑ a ∈ P₁, ∑ i ∈ I₁, ∑ j ∈ I₂, ‖u a‖ ^ 2 * ‖A a i j‖ ^ 2 := by
            refine (Finset.sum_congr rfl (fun i _ => Finset.sum_comm)).trans ?_
            exact Finset.sum_comm
      _ = ∑ a ∈ P₁, ‖u a‖ ^ 2 * (∑ i ∈ I₁, ∑ j ∈ I₂, ‖A a i j‖ ^ 2) := by
            refine Finset.sum_congr rfl (fun a _ => ?_)
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun i _ => (Finset.mul_sum _ _ _).symm)

/-- Theorem 1.5(4e): PSD giant-eigenspace rank collapse and wide vertex-pair support vice:
1. If `λ_j ≥ 0`, `c_j ≥ 0`, `∑_{j < m} c_j = m`, and `∑_{j < m} λ_j c_j ≥ E₀ > 0` (`m > 0`),
   then for `Λ_cut = E₀ / (2 m)`, the giant-eigenvalue set `E_giant = {j : λ_j ≥ Λ_cut}` satisfies
   `∑_{j ∈ E_giant} λ_j c_j ≥ E₀ / 2` and `|E_giant| ≤ (∑_j λ_j) / Λ_cut = (2 m / E₀) ∑_j λ_j`.
2. For any `w : ι → ℝ` on `Ω` with `∑_{ω ∈ Ω} w(ω)² ≥ E₀` and `|w(ω)| ≤ M_inf` (`M_inf > 0`),
   `E₀ / M_inf² ≤ |{ω ∈ Ω : w(ω) ≠ 0}|`. -/
theorem paper6_thm1_5_psd_giant_eigenspace_and_support_vice
    {m : ℕ} (hm : 0 < m)
    (lam c : Fin m → ℝ)
    (hlam_nonneg : ∀ j : Fin m, 0 ≤ lam j)
    (hc_nonneg : ∀ j : Fin m, 0 ≤ c j)
    (hc_sum : (∑ j : Fin m, c j) = (m : ℝ))
    {E₀ : ℝ} (hE₀ : 0 < E₀)
    (hviol : E₀ ≤ ∑ j : Fin m, lam j * c j) :
    let Λcut : ℝ := E₀ / (2 * (m : ℝ))
    let Egiant : Finset (Fin m) := Finset.univ.filter (fun j : Fin m => Λcut ≤ lam j)
    (E₀ / 2 ≤ ∑ j ∈ Egiant, lam j * c j) ∧
    ((Egiant.card : ℝ) ≤ (∑ j : Fin m, lam j) / Λcut) ∧
    (∀ {ι : Type*} (Ω : Finset ι) (w : ι → ℝ) {Minf : ℝ},
      0 < Minf → E₀ ≤ (∑ ω ∈ Ω, (w ω) ^ 2) → (∀ ω ∈ Ω, |w ω| ≤ Minf) →
      E₀ / (Minf ^ 2) ≤ ((Ω.filter (fun ω => w ω ≠ 0)).card : ℝ)) := by
  intro Λcut Egiant
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hΛ_pos : 0 < Λcut := div_pos hE₀ (mul_pos two_pos hm_pos)
  let Esmall : Finset (Fin m) := Finset.univ.filter (fun j : Fin m => ¬ (Λcut ≤ lam j))
  have hpart :
      (∑ j : Fin m, lam j * c j) =
        (∑ j ∈ Egiant, lam j * c j) + (∑ j ∈ Esmall, lam j * c j) := by
    dsimp only [Egiant, Esmall]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ (fun j => Λcut ≤ lam j)
      (fun j => lam j * c j)).symm
  have hsmall_bound : (∑ j ∈ Esmall, lam j * c j) ≤ E₀ / 2 := by
    calc
      (∑ j ∈ Esmall, lam j * c j)
        ≤ ∑ j ∈ Esmall, Λcut * c j := by
            refine Finset.sum_le_sum (fun j hj => ?_)
            have hlt : lam j < Λcut := lt_of_not_ge (Finset.mem_filter.mp hj).2
            exact mul_le_mul_of_nonneg_right hlt.le (hc_nonneg j)
      _ ≤ ∑ j : Fin m, Λcut * c j :=
            Finset.sum_le_univ_sum_of_nonneg (fun j => mul_nonneg hΛ_pos.le (hc_nonneg j))
      _ = Λcut * (∑ j : Fin m, c j) := (Finset.mul_sum _ _ _).symm
      _ = E₀ / 2 := by
            rw [hc_sum]
            dsimp only [Λcut]
            field_simp [hm_pos.ne']
            ring
  have hgiant_mass : E₀ / 2 ≤ ∑ j ∈ Egiant, lam j * c j := by
    linarith [hviol, hpart, hsmall_bound]
  have hgiant_card : (Egiant.card : ℝ) ≤ (∑ j : Fin m, lam j) / Λcut := by
    rw [le_div_iff₀ hΛ_pos]
    calc
      (Egiant.card : ℝ) * Λcut
        = ∑ _j ∈ Egiant, Λcut := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ j ∈ Egiant, lam j :=
            Finset.sum_le_sum (fun j hj => (Finset.mem_filter.mp hj).2)
      _ ≤ ∑ j : Fin m, lam j :=
            Finset.sum_le_univ_sum_of_nonneg hlam_nonneg
  refine ⟨hgiant_mass, hgiant_card, ?_⟩
  intro ι Ω w Minf hMinf hw_l2 hw_inf
  have hMinf2 : 0 < Minf ^ 2 := sq_pos_of_pos hMinf
  rw [div_le_iff₀ hMinf2]
  let suppW := Ω.filter (fun ω => w ω ≠ 0)
  have hsupp_eq : (∑ ω ∈ Ω, (w ω) ^ 2) = ∑ ω ∈ suppW, (w ω) ^ 2 := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ Ω) (fun ω hωΩ hωs => ?_)
    have hw0 : w ω = 0 := by
      by_contra hne
      exact hωs (Finset.mem_filter.mpr ⟨hωΩ, hne⟩)
    rw [hw0, sq, zero_mul]
  calc
    E₀ ≤ ∑ ω ∈ Ω, (w ω) ^ 2 := hw_l2
    _ = ∑ ω ∈ suppW, (w ω) ^ 2 := hsupp_eq
    _ ≤ ∑ _ω ∈ suppW, Minf ^ 2 := by
          refine Finset.sum_le_sum (fun ω hω => ?_)
          have h1 : |w ω| ≤ Minf := hw_inf ω (Finset.mem_filter.mp hω).1
          have h2 : |w ω| ^ 2 ≤ Minf ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
          rwa [sq_abs] at h2
    _ = (suppW.card : ℝ) * Minf ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]

/-- Zero-diagonal off-diagonal part `G^{\mathrm{off}}` of a square matrix `G`. -/
def offDiagMatrix {ι R : Type*} [DecidableEq ι] [Zero R] (G : Matrix ι ι R) : Matrix ι ι R :=
  fun i j => if i = j then 0 else G i j

/-- Theorem 1.5(4f): Exact cubic symmetric matrix trace identity
`Tr(G³) = ∑_a G_{a,a}³ + 3 ∑_{a ≠ b} G_{a,a} G_{a,b}² + Tr((G^{off})³)`,
PSD top-eigenvalue domination `λ_{i₀}³ ≤ ∑_i λ_i³`, and cubic overlap clearance exponent
implication `(4 α₁ + 3 α₂ > 3 ∧ α₁ ≤ α₂ ≤ 0.451) → 3 α₁ + 2 α₂ > 2098 / 1000 > 2`. -/
theorem paper6_thm1_5_cubic_psd_trace_and_overlap_clearance
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G : Matrix ι ι ℝ) (hsymm : ∀ i j : ι, G i j = G j i) :
    Matrix.trace (G * G * G) =
      (∑ a : ι, (G a a) ^ 3) +
      3 * (∑ a : ι, ∑ b ∈ (Finset.univ : Finset ι).erase a, G a a * (G a b) ^ 2) +
      Matrix.trace (offDiagMatrix G * offDiagMatrix G * offDiagMatrix G) ∧
    (∀ {m : ℕ} (lam : Fin m → ℝ) (i₀ : Fin m),
      (∀ i : Fin m, 0 ≤ lam i) → (lam i₀) ^ 3 ≤ ∑ i : Fin m, (lam i) ^ 3) ∧
    (∀ {α₁ α₂ : ℝ}, 3 < 4 * α₁ + 3 * α₂ → α₁ ≤ α₂ → α₂ ≤ (451 : ℝ) / 1000 →
      (2098 : ℝ) / 1000 < 3 * α₁ + 2 * α₂ ∧ 2 < 3 * α₁ + 2 * α₂) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Expand `Tr(G * G * G) = ∑ a, ∑ b, ∑ c, G a b * G b c * G c a`
    let O := offDiagMatrix G
    have hsplit_entry : ∀ i j : ι, G i j = (if i = j then G i i else 0) + O i j := by
      intro i j
      dsimp only [O, offDiagMatrix]
      by_cases h : i = j
      · subst h; simp only [↓reduceIte, add_zero]
      · simp only [h, ↓reduceIte, zero_add]
    have htr_expand : ∀ M : Matrix ι ι ℝ,
        Matrix.trace (M * M * M) = ∑ a : ι, ∑ b : ι, ∑ c : ι, M a b * M b c * M c a := by
      intro M
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [Finset.sum_mul]
    rw [htr_expand G, htr_expand O]
    -- Partition triples `(a, b, c)` into:
    -- (1) `a = b ∧ b = c` (`G a a ^ 3`)
    -- (2) exactly two equal (`a = b ≠ c`, `b = c ≠ a`, `c = a ≠ b`, each summing to `∑_{a} ∑_{b ≠ a} G a a * G a b ^ 2`)
    -- (3) pairwise distinct (`O a b * O b c * O c a`)
    have htriple : ∀ a b c : ι,
        G a b * G b c * G c a =
          (if b = a ∧ c = a then (G a a) ^ 3 else 0) +
          (if b = a ∧ c ≠ a then G a a * (G a c) ^ 2 else 0) +
          (if b ≠ a ∧ c = a then G a a * (G a b) ^ 2 else 0) +
          (if b ≠ a ∧ c = b then G b b * (G b a) ^ 2 else 0) +
          O a b * O b c * O c a := by
      intro a b c
      dsimp only [O, offDiagMatrix]
      by_cases hba : b = a
      · rw [hba]
        by_cases hca : c = a
        · rw [hca]
          simp only [and_self, ↓reduceIte, ne_eq, not_true_eq_false, and_false, false_and,
            zero_mul, add_zero]
          ring
        · have hac : a ≠ c := Ne.symm hca
          simp only [hca, and_false, ↓reduceIte, ne_eq, not_false_eq_true, and_self,
            not_true_eq_false, false_and, hac, zero_mul, mul_zero, zero_add, add_zero]
          rw [hsymm c a]
          ring
      · have hab : a ≠ b := Ne.symm hba
        by_cases hca : c = a
        · rw [hca]
          simp only [hba, false_and, ↓reduceIte, ne_eq, not_false_eq_true, and_true,
            and_false, not_true_eq_false, hab, zero_mul, mul_zero, zero_add, add_zero]
          rw [hsymm b a]
          ring
        · by_cases hcb : c = b
          · rw [hcb]
            simp only [hba, false_and, ↓reduceIte, ne_eq, not_false_eq_true, and_false,
              and_true, not_true_eq_false, hab, zero_mul, mul_zero, zero_add, add_zero]
            rw [hsymm a b]
            ring
          · have hac : a ≠ c := Ne.symm hca
            have hbc : b ≠ c := Ne.symm hcb
            simp only [hba, false_and, ↓reduceIte, ne_eq, hca, and_false, hcb, hab, hbc, hac,
              zero_add]
    simp_rw [htriple]
    simp only [Finset.sum_add_distrib]
    have h1 : (∑ a : ι, ∑ b : ι, ∑ c : ι, if b = a ∧ c = a then (G a a) ^ 3 else 0) =
        ∑ a : ι, (G a a) ^ 3 := by
      refine Finset.sum_congr rfl (fun a _ => ?_)
      have hb : ∀ b : ι,
          (∑ c : ι, if b = a ∧ c = a then (G a a) ^ 3 else 0) =
            if b = a then (G a a) ^ 3 else 0 := by
        intro b
        by_cases hba : b = a
        · subst hba; simp only [true_and, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        · simp only [hba, false_and, ↓reduceIte, Finset.sum_const_zero]
      simp_rw [hb]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have h2 : (∑ a : ι, ∑ b : ι, ∑ c : ι, if b = a ∧ c ≠ a then G a a * (G a c) ^ 2 else 0) =
        ∑ a : ι, ∑ c ∈ (Finset.univ : Finset ι).erase a, G a a * (G a c) ^ 2 := by
      refine Finset.sum_congr rfl (fun a _ => ?_)
      have hb : ∀ b : ι,
          (∑ c : ι, if b = a ∧ c ≠ a then G a a * (G a c) ^ 2 else 0) =
            if b = a then (∑ c ∈ (Finset.univ : Finset ι).erase a, G a a * (G a c) ^ 2) else 0 := by
        intro b
        by_cases hba : b = a
        · subst hba
          simp only [true_and, ↓reduceIte]
          rw [← Finset.sum_filter]
          congr 1
          ext c
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
        · simp only [hba, false_and, ↓reduceIte, Finset.sum_const_zero]
      simp_rw [hb]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have h3 : (∑ a : ι, ∑ b : ι, ∑ c : ι, if b ≠ a ∧ c = a then G a a * (G a b) ^ 2 else 0) =
        ∑ a : ι, ∑ b ∈ (Finset.univ : Finset ι).erase a, G a a * (G a b) ^ 2 := by
      refine Finset.sum_congr rfl (fun a _ => ?_)
      have hb : ∀ b : ι,
          (∑ c : ι, if b ≠ a ∧ c = a then G a a * (G a b) ^ 2 else 0) =
            if b ≠ a then G a a * (G a b) ^ 2 else 0 := by
        intro b
        by_cases hba : b = a
        · subst hba; simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, Finset.sum_const_zero]
        · simp only [ne_eq, hba, not_false_eq_true, true_and, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte]
      simp_rw [hb]
      rw [← Finset.sum_filter]
      congr 1
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    have h4 : (∑ a : ι, ∑ b : ι, ∑ c : ι, if b ≠ a ∧ c = b then G b b * (G b a) ^ 2 else 0) =
        ∑ b : ι, ∑ a ∈ (Finset.univ : Finset ι).erase b, G b b * (G b a) ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      have ha : ∀ a : ι,
          (∑ c : ι, if b ≠ a ∧ c = b then G b b * (G b a) ^ 2 else 0) =
            if a ≠ b then G b b * (G b a) ^ 2 else 0 := by
        intro a
        by_cases hab : a = b
        · subst hab; simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte, Finset.sum_const_zero]
        · have hba : b ≠ a := Ne.symm hab
          simp only [ne_eq, hba, not_false_eq_true, true_and, hab, Finset.sum_ite_eq',
            Finset.mem_univ, ↓reduceIte]
      simp_rw [ha]
      rw [← Finset.sum_filter]
      congr 1
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    rw [h1, h2, h3, h4]
    ring
  · intro m lam i₀ hnonneg
    exact Finset.single_le_sum (fun i _ => pow_nonneg (hnonneg i) 3) (Finset.mem_univ i₀)
  · intro α₁ α₂ h43 h12 h2
    exact ⟨by linarith, by linarith⟩

/-
================================================================================
Section 3.2: Theorem 1.6 -- Singular-Series Second-Moment Euler Factor,
Variational Dual-Threshold Micro-Interval Density, Ingham-Guth-Maynard Two-Stage
Gap, Shift Complementarity RH Gaps, Mod-4q Parity Dichotomy, Peeled-Prime
2D-lcm Selberg L^1 Cancellation, and Bezout Denominator Extraction
================================================================================
-/

/-- Theorem 1.6(1), equation `(1.18)`: Exact singular-series second-moment local Euler factor
identity `(1 - 1 / (p - 1)²)² * (1 + (2 p - 3) / (p * (p - 2)²)) = 1 + 1 / (p - 1)³` for every
`p > 2` (in particular every odd prime `p ≥ 3`). -/
theorem paper6_thm1_6_singular_series_second_moment_euler_factor
    {p : ℝ} (hp : 2 < p) :
    (1 - 1 / (p - 1) ^ 2) ^ 2 * (1 + (2 * p - 3) / (p * (p - 2) ^ 2)) =
      1 + 1 / (p - 1) ^ 3 := by
  have hp0 : p ≠ 0 := by linarith
  have hp1 : p - 1 ≠ 0 := by linarith
  have hp2 : p - 2 ≠ 0 := by linarith
  field_simp [hp0, hp1, hp2]
  ring

/-- Theorem 1.6(2) and (4b):
1. Pointwise ZFC quadratic variational upper-envelope inequalities:
   `max(0, (A_c - τ) + A_c y) ≤ (A_c - τ + λ_c) + (A_c² / (4 λ_c)) y²` for all `λ_c > 0` with
   `τ - A_c ≤ λ_c` and `y ∈ ℝ`, and `max(0, (A_c - τ) + A_c y) ≤ (A_c² / (4 (τ - A_c))) y²`
   whenever `A_c < τ`.
2. General ZFC dual-threshold micro-interval Goldbach density deduction: if `G ⊆ [1, H]` (`H > 0`),
   `(1/H) ∑_{h ∈ G} S(h) ≥ ρ`, and `(1/H) ∑_{h=1}^H max(0, S(h) - τ) ≤ U` (`τ > 0`), then
   `|G| / H ≥ (ρ - U) / τ`.
3. Rational verification of Paper 6's five certified density constants (`> 1/7`, `> 1/6`, `> 1/21`,
   `> 1/20`). -/
theorem paper6_thm1_6_variational_quadratic_envelope_and_densities :
    (∀ {Ac τ lamc : ℝ} (y : ℝ), 0 < lamc → τ - Ac ≤ lamc →
      max 0 ((Ac - τ) + Ac * y) ≤ (Ac - τ + lamc) + (Ac ^ 2 / (4 * lamc)) * y ^ 2) ∧
    (∀ {Ac τ : ℝ} (y : ℝ), Ac < τ →
      max 0 ((Ac - τ) + Ac * y) ≤ (Ac ^ 2 / (4 * (τ - Ac))) * y ^ 2) ∧
    (∀ {H : ℕ}, 0 < H → ∀ (G : Finset ℕ), G ⊆ Finset.Icc 1 H →
      ∀ (S : ℕ → ℝ) {ρ τ U : ℝ}, 0 < τ →
      ρ ≤ (∑ h ∈ G, S h) / (H : ℝ) →
      (∑ h ∈ Finset.Icc 1 H, max 0 (S h - τ)) / (H : ℝ) ≤ U →
      (ρ - U) / τ ≤ (G.card : ℝ) / (H : ℝ)) ∧
    ((1 : ℝ) / 7 < 14500 / 100000 ∧
     (1 : ℝ) / 7 < 14896 / 100000 ∧
     (1 : ℝ) / 6 < 17675 / 100000 ∧
     (1 : ℝ) / 21 < 4807 / 100000 ∧
     (1 : ℝ) / 20 < 5025 / 100000) := by
  have henv1 : ∀ {Ac τ lamc : ℝ} (y : ℝ), 0 < lamc → τ - Ac ≤ lamc →
      max 0 ((Ac - τ) + Ac * y) ≤ (Ac - τ + lamc) + (Ac ^ 2 / (4 * lamc)) * y ^ 2 := by
    intro Ac τ lamc y hlam hlam_ge
    apply max_le
    · have h1 : 0 ≤ Ac - τ + lamc := by linarith
      have h2 : 0 ≤ (Ac ^ 2 / (4 * lamc)) * y ^ 2 :=
        mul_nonneg (div_nonneg (sq_nonneg Ac) (by linarith)) (sq_nonneg y)
      linarith
    · have h4lam : 0 < 4 * lamc := by linarith
      have hsq : 0 ≤ (2 * lamc - Ac * y) ^ 2 := sq_nonneg (2 * lamc - Ac * y)
      have hdiff :
          ((Ac - τ + lamc) + (Ac ^ 2 / (4 * lamc)) * y ^ 2) - ((Ac - τ) + Ac * y) =
            ((2 * lamc - Ac * y) ^ 2) / (4 * lamc) := by
        field_simp [h4lam.ne']
        ring
      have hnonneg : 0 ≤ ((2 * lamc - Ac * y) ^ 2) / (4 * lamc) := div_nonneg hsq h4lam.le
      linarith
  refine ⟨henv1, ?_, ?_, ?_⟩
  · intro Ac τ y hlt
    have hpos : 0 < τ - Ac := sub_pos.mpr hlt
    have h := henv1 y hpos (le_refl (τ - Ac))
    linarith
  · intro H hH G hG S ρ τ U hτ hlow hup
    have hH_pos : (0 : ℝ) < (H : ℝ) := Nat.cast_pos.mpr hH
    have hsum_G :
        (∑ h ∈ G, S h) ≤ (∑ h ∈ Finset.Icc 1 H, max 0 (S h - τ)) + τ * (G.card : ℝ) := by
      have h1 : (∑ h ∈ G, S h) ≤ (∑ h ∈ G, max 0 (S h - τ)) + τ * (G.card : ℝ) := by
        have hpt : ∀ h ∈ G, S h ≤ max 0 (S h - τ) + τ := by
          intro h _
          have hle : S h - τ ≤ max 0 (S h - τ) := le_max_right 0 (S h - τ)
          linarith
        calc
          (∑ h ∈ G, S h) ≤ ∑ h ∈ G, (max 0 (S h - τ) + τ) := Finset.sum_le_sum hpt
          _ = (∑ h ∈ G, max 0 (S h - τ)) + τ * (G.card : ℝ) := by
                rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_comm]
      have h2 : (∑ h ∈ G, max 0 (S h - τ)) ≤ ∑ h ∈ Finset.Icc 1 H, max 0 (S h - τ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hG (fun h _ _ => le_max_left 0 (S h - τ))
      linarith
    rw [div_le_div_iff₀ hτ hH_pos]
    have hlow' : ρ * (H : ℝ) ≤ ∑ h ∈ G, S h := (le_div_iff₀ hH_pos).mp hlow
    have hup' : (∑ h ∈ Finset.Icc 1 H, max 0 (S h - τ)) ≤ U * (H : ℝ) :=
      (div_le_iff₀ hH_pos).mp hup
    nlinarith
  · norm_num

/-- Theorem 1.6(4):
1. Ingham-Guth-Maynard zero-density intersection on `σ ∈ [1/2, 1]`:
   `min(3 / (2 - σ), 15 / (3 + 5 σ)) ≤ 30 / 13` (with equality at `σ = 7/10`) and
   `min(3 / (2 - σ), 15 / (3 + 5 σ)) * (1 - σ) ≤ 1`.
2. Two-stage Baker-Harman-Pintz + short-interval exponent arithmetic:
   `1 - 2 / (30 / 13) = 2 / 15`, `(21 / 40) * (2 / 15) = 7 / 100`, `(21 / 40) * (1 / 20) = 21 / 800`.
3. Combinatorial ZFC two-stage Goldbach gap deduction: if `[2N - 2Y, 2N - Y]` contains strictly
   more primes than the exceptional set `Bad ⊆ [Y, 2Y]` of integers missing a prime in `(y, y + G]`,
   then there exist primes `p₁, p₂` with `2N < p₁ + p₂ ≤ 2N + G`. -/
theorem paper6_thm1_6_ingham_guth_maynard_two_stage_gap :
    (∀ {σ : ℝ}, (1 : ℝ) / 2 ≤ σ → σ ≤ 1 →
      min (3 / (2 - σ)) (15 / (3 + 5 * σ)) ≤ (30 : ℝ) / 13 ∧
      min (3 / (2 - σ)) (15 / (3 + 5 * σ)) * (1 - σ) ≤ 1) ∧
    min (3 / (2 - ((7 : ℝ) / 10))) (15 / (3 + 5 * ((7 : ℝ) / 10))) = (30 : ℝ) / 13 ∧
    (1 - 2 / ((30 : ℝ) / 13) = (2 : ℝ) / 15 ∧
     ((21 : ℝ) / 40) * ((2 : ℝ) / 15) = (7 : ℝ) / 100 ∧
     ((21 : ℝ) / 40) * ((1 : ℝ) / 20) = (21 : ℝ) / 800) ∧
    (∀ {twoN Y G : ℕ}, 2 * Y ≤ twoN →
      ∀ (Pset Bad : Finset ℕ),
      (∀ p ∈ Pset, Nat.Prime p ∧ twoN - 2 * Y ≤ p ∧ p ≤ twoN - Y) →
      (∀ y ∈ Finset.Icc Y (2 * Y), y ∉ Bad →
        ∃ p₂ : ℕ, Nat.Prime p₂ ∧ y < p₂ ∧ p₂ ≤ y + G) →
      Bad.card < Pset.card →
      ∃ p₁ p₂ : ℕ, Nat.Prime p₁ ∧ Nat.Prime p₂ ∧ twoN < p₁ + p₂ ∧ p₁ + p₂ ≤ twoN + G) := by
  refine ⟨?_, by norm_num, ⟨by norm_num, by norm_num, by norm_num⟩, ?_⟩
  · intro σ hlo hhi
    have h2σ : 0 < 2 - σ := by linarith
    have h35σ : 0 < 3 + 5 * σ := by linarith
    constructor
    · by_cases hcut : σ ≤ (7 : ℝ) / 10
      · refine le_trans (min_le_left _ _) ?_
        rw [div_le_iff₀ h2σ]
        linarith
      · refine le_trans (min_le_right _ _) ?_
        rw [div_le_iff₀ h35σ]
        linarith
    · have h1σ : 0 ≤ 1 - σ := by linarith
      calc
        min (3 / (2 - σ)) (15 / (3 + 5 * σ)) * (1 - σ)
          ≤ (3 / (2 - σ)) * (1 - σ) := mul_le_mul_of_nonneg_right (min_le_left _ _) h1σ
        _ ≤ 1 := by
              rw [div_mul_eq_mul_div, div_le_iff₀ h2σ]
              linarith
  · intro twoN Y G h2Y Pset Bad hP hgood hcard
    let Img : Finset ℕ := Pset.image (fun p => twoN - p)
    have hinj : Set.InjOn (fun p => twoN - p) (Pset : Set ℕ) := by
      intro a ha b hb hab
      dsimp only at hab
      have ha_le : a ≤ twoN := le_trans (hP a ha).2.2 (Nat.sub_le twoN Y)
      have hb_le : b ≤ twoN := le_trans (hP b hb).2.2 (Nat.sub_le twoN Y)
      omega
    have hImg_card : Img.card = Pset.card := Finset.card_image_of_injOn hinj
    have hnot_sub : ¬ (Img ⊆ Bad) := by
      intro hsub
      have hle := Finset.card_le_card hsub
      omega
    rcases Finset.not_subset.mp hnot_sub with ⟨y, hyImg, hyNotBad⟩
    rcases Finset.mem_image.mp hyImg with ⟨p₁, hp₁P, rfl⟩
    rcases hP p₁ hp₁P with ⟨hp₁_prime, hp₁_lo, hp₁_hi⟩
    have hy_mem : twoN - p₁ ∈ Finset.Icc Y (2 * Y) := by
      rw [Finset.mem_Icc]
      omega
    rcases hgood (twoN - p₁) hy_mem hyNotBad with ⟨p₂, hp₂_prime, hp₂_gt, hp₂_le⟩
    refine ⟨p₁, p₂, hp₁_prime, hp₂_prime, ?_, ?_⟩ <;> omega

/-- Theorem 1.6(4a, 4c):
1. Symmetric multiplicative-shift complementarity:
   `((1 + η) t - t) + ((1 + η) (2N - t) - (2N - t)) = η * (2N)` (`= H` at `η = H / (2N)`).
2. Pointwise complementarity quadratic floor: if `ψ₁ = 0 ∨ ψ₂ = 0` and `a₁, a₂ ≠ 0`, then
   `1 ≤ ((ψ₁ - a₁)² / a₁²) + ((ψ₂ - a₂)² / a₂²)`.
3. Pure-RH `2.04 (log 2N)²` Double-Weil dome gap constant deduction (`2.0001 / 0.98124 < 2.03834 < 2.04`)
   and conditional RH+PCC `(4 + ε) log(2N)` contradiction ratio `4 / (4 + ε) < 1` for `ε > 0`. -/
theorem paper6_thm1_6_shift_complementarity_and_rh_gaps :
    (∀ (twoN t η : ℝ),
      ((1 + η) * t - t) + ((1 + η) * (twoN - t) - (twoN - t)) = η * twoN) ∧
    (∀ {twoN H : ℝ}, twoN ≠ 0 → ∀ t : ℝ,
      ((1 + H / twoN) * t - t) + ((1 + H / twoN) * (twoN - t) - (twoN - t)) = H) ∧
    (∀ {ψ₁ ψ₂ a₁ a₂ : ℝ}, a₁ ≠ 0 → a₂ ≠ 0 → (ψ₁ = 0 ∨ ψ₂ = 0) →
      (1 : ℝ) ≤ ((ψ₁ - a₁) ^ 2) / (a₁ ^ 2) + ((ψ₂ - a₂) ^ 2) / (a₂ ^ 2)) ∧
    ((20001 : ℝ) / 98124 * 10 < (203834 : ℝ) / 100000 ∧
     (203834 : ℝ) / 100000 < (204 : ℝ) / 100 ∧
     ∀ {twoN L C₂ : ℝ}, 0 < twoN → 0 < L → (203834 : ℝ) / 100000 ≤ C₂ →
      ¬ ((98124 : ℝ) / 100000 * twoN ≤
          ((20001 : ℝ) / 10000 * twoN * L ^ 2) / (C₂ * L ^ 2))) ∧
    (∀ {ε : ℝ}, 0 < ε → (4 : ℝ) / (4 + ε) < 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro twoN t η
    ring
  · intro twoN H hne t
    field_simp [hne]
    ring
  · intro ψ₁ ψ₂ a₁ a₂ ha₁ ha₂ hzero
    rcases hzero with rfl | rfl
    · have h1 : ((0 - a₁) ^ 2) / (a₁ ^ 2) = 1 := by
        rw [zero_sub, neg_sq, div_self (pow_ne_zero 2 ha₁)]
      have h2 : 0 ≤ ((ψ₂ - a₂) ^ 2) / (a₂ ^ 2) :=
        div_nonneg (sq_nonneg _) (sq_nonneg _)
      linarith
    · have h2 : ((0 - a₂) ^ 2) / (a₂ ^ 2) = 1 := by
        rw [zero_sub, neg_sq, div_self (pow_ne_zero 2 ha₂)]
      have h1 : 0 ≤ ((ψ₁ - a₁) ^ 2) / (a₁ ^ 2) :=
        div_nonneg (sq_nonneg _) (sq_nonneg _)
      linarith
  · refine ⟨by norm_num, by norm_num, ?_⟩
    intro twoN L C₂ htwoN hL hC₂ hineq
    have hL2 : 0 < L ^ 2 := sq_pos_of_pos hL
    have hC₂_pos : 0 < C₂ := by linarith
    have hCL2 : 0 < C₂ * L ^ 2 := mul_pos hC₂_pos hL2
    rw [le_div_iff₀ hCL2] at hineq
    have hprod_pos : 0 < twoN * L ^ 2 := mul_pos htwoN hL2
    have h1 : ((98124 : ℝ) / 100000 * C₂) * (twoN * L ^ 2) ≤
        ((20001 : ℝ) / 10000) * (twoN * L ^ 2) := by
      linarith
    have h2 : (98124 : ℝ) / 100000 * C₂ ≤ (20001 : ℝ) / 10000 :=
      le_of_mul_le_mul_right h1 hprod_pos
    linarith
  · intro ε hε
    rw [div_lt_one (by linarith)]
    linarith

/-- Theorem 1.6(5a): Landau-Siegel parity-character dichotomy on `2N = 4 q` for odd `q ≡ 3 (mod 4)`
(in particular every prime `q ≡ 3 (mod 4)`):
1. `jacobiSym (-1) q = -1`.
2. Every binary representation `p₁ + p₂ = 4 q` with `gcd(p₁, q) = 1` satisfies
   `jacobiSym p₁ q * jacobiSym p₂ q = -1` (forcing one summand to have `jacobiSym = +1`).
3. Every Chen semiprime representation `p₁ + q₁ q₂ = 4 q` with `jacobiSym p₁ q = jacobiSym q₁ q = jacobiSym q₂ q = -1`
   satisfies `jacobiSym (q₁ * q₂) q = +1 = - jacobiSym p₁ q`. -/
theorem paper6_thm1_6_mod_4q_legendre_parity_dichotomy
    {q : ℕ} (hq4 : q % 4 = 3) :
    jacobiSym (-1) q = -1 ∧
    (∀ {p₁ p₂ : ℤ}, p₁ + p₂ = 4 * (q : ℤ) → Int.gcd p₁ q = 1 →
      jacobiSym p₁ q * jacobiSym p₂ q = -1) ∧
    (∀ {p₁ q₁ q₂ : ℤ},
      jacobiSym p₁ q = -1 → jacobiSym q₁ q = -1 → jacobiSym q₂ q = -1 →
      jacobiSym (q₁ * q₂) q = 1 ∧ jacobiSym p₁ q * jacobiSym (q₁ * q₂) q = -1) := by
  have hq_odd : Odd q := Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_three hq4)
  have hneg1 : jacobiSym (-1) q = -1 := by
    rw [jacobiSym.at_neg_one hq_odd, ZMod.χ₄_nat_three_mod_four hq4]
  refine ⟨hneg1, ?_, ?_⟩
  · intro p₁ p₂ hsum hgcd
    have hmod : p₂ % (q : ℤ) = (- p₁) % (q : ℤ) := by
      have hp2 : p₂ = - p₁ + (q : ℤ) * 4 := by linarith
      rw [hp2, Int.add_mul_emod_self_left]
    have hj2 : jacobiSym p₂ q = - jacobiSym p₁ q := by
      rw [jacobiSym.mod_left' hmod, show (- p₁ : ℤ) = (-1 : ℤ) * p₁ by ring,
        jacobiSym.mul_left, hneg1, neg_one_mul]
    rw [hj2]
    calc
      jacobiSym p₁ q * (- jacobiSym p₁ q) = - (jacobiSym p₁ q ^ 2) := by ring
      _ = - 1 := by rw [jacobiSym.sq_one hgcd]
  · intro p₁ q₁ q₂ hp₁ hq₁ hq₂
    have hmul : jacobiSym (q₁ * q₂) q = 1 := by
      rw [jacobiSym.mul_left, hq₁, hq₂]
      norm_num
    exact ⟨hmul, by rw [hmul, hp₁, mul_one]⟩

/-- Theorem 1.6(5b): Recursive peeled-prime `2D`-`lcm` Selberg `L¹` cancellation and Euler factor
telescoping:
1. Prime-`p` Selberg `L¹` Euler product telescoping identity for `p > 2`.
2. Pointwise sign-definiteness `|c α₁ + c α₂ - c² α₁ α₂| = c α₁ + c α₂ - c² α₁ α₂` for all
   `c ∈ (1, 2]` (`c_p = (p - 1) / (p - 2)`) and `α₁, α₂ ∈ [0, 1]`.
3. Single-step and `K`-prime recursive peeled-prime cancellation
   `L₀ ≤ S₀² - 2 ∑_{j < K} (S_j - S_{j+1})²`. -/
theorem paper6_thm1_6_selberg_2d_lcm_peeled_prime_l1_bound :
    (∀ {p : ℝ}, 2 < p →
      (((p - 1) * (p ^ 2 - p - 1)) / (p ^ 2 * (p - 2))) *
        ((p * (p - 2)) / ((p - 1) ^ 2)) *
        ((p * (p - 1)) / (p ^ 2 - p - 1)) = 1) ∧
    (∀ {c α₁ α₂ : ℝ}, 1 < c → c ≤ 2 → 0 ≤ α₁ → α₁ ≤ 1 → 0 ≤ α₂ → α₂ ≤ 1 →
      0 ≤ c * α₁ + c * α₂ - c ^ 2 * α₁ * α₂ ∧
      |c * α₁ + c * α₂ - c ^ 2 * α₁ * α₂| = c * α₁ + c * α₂ - c ^ 2 * α₁ * α₂) ∧
    (∀ (S₀ S₁ B₁ : ℝ), S₀ = S₁ + B₁ →
      S₁ ^ 2 + (2 * S₁ * B₁ - B₁ ^ 2) = S₀ ^ 2 - 2 * B₁ ^ 2) ∧
    (∀ (K : ℕ) (L S : ℕ → ℝ),
      L K ≤ (S K) ^ 2 →
      (∀ j < K, L j ≤ L (j + 1) + 2 * S (j + 1) * (S j - S (j + 1)) - (S j - S (j + 1)) ^ 2) →
      L 0 ≤ (S 0) ^ 2 - 2 * ∑ j ∈ Finset.range K, (S j - S (j + 1)) ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp
    have hp0 : p ≠ 0 := by linarith
    have hp1 : p - 1 ≠ 0 := by linarith
    have hp2 : p - 2 ≠ 0 := by linarith
    have hp_quad : p ^ 2 - p - 1 ≠ 0 := by nlinarith
    field_simp [hp0, hp1, hp2, hp_quad]
    ring
  · intro c α₁ α₂ hc1 hc2 hα₁0 hα₁1 hα₂0 hα₂1
    have hdecomp :
        c * α₁ + c * α₂ - c ^ 2 * α₁ * α₂ =
          c * (α₁ * (1 - α₂) + α₂ * (1 - α₁) + (2 - c) * (α₁ * α₂)) := by
      ring
    have hnonneg : 0 ≤ c * α₁ + c * α₂ - c ^ 2 * α₁ * α₂ := by
      rw [hdecomp]
      refine mul_nonneg (by linarith) ?_
      refine add_nonneg (add_nonneg (mul_nonneg hα₁0 (by linarith)) (mul_nonneg hα₂0 (by linarith)))
        (mul_nonneg (by linarith) (mul_nonneg hα₁0 hα₂0))
    exact ⟨hnonneg, abs_of_nonneg hnonneg⟩
  · intro S₀ S₁ B₁ hS
    rw [hS]; ring
  · intro K L S hbase hstep
    -- Prove by backward/range induction: for every `m ≤ K`, `L (K - m) ≤ S (K - m)^2 - 2 * ∑_{j = K - m}^{K - 1} ...`
    -- Even cleaner: induct on `K` directly with shifted functions `L' j = L (j + 1)`, `S' j = S (j + 1)`
    induction K generalizing L S with
    | zero =>
      simpa only [Finset.range_zero, Finset.sum_empty, mul_zero, sub_zero] using hbase
    | succ K ih =>
      have htail :
          L 1 ≤ (S 1) ^ 2 - 2 * ∑ j ∈ Finset.range K, (S (j + 1) - S (j + 2)) ^ 2 :=
        ih (fun j => L (j + 1)) (fun j => S (j + 1)) hbase
          (fun j hj => hstep (j + 1) (Nat.succ_lt_succ hj))
      have h0 : L 0 ≤ L 1 + 2 * S 1 * (S 0 - S 1) - (S 0 - S 1) ^ 2 :=
        hstep 0 (Nat.zero_lt_succ K)
      rw [Finset.sum_range_succ']
      linarith [show (S 1) ^ 2 + 2 * S 1 * (S 0 - S 1) - (S 0 - S 1) ^ 2 =
        (S 0) ^ 2 - 2 * (S 0 - S 1) ^ 2 by ring]

/-- Theorem 1.6(5c):
1. Exact Bezout denominator extraction of `Q'` out of the denominator into fixed modulus `Q L'`
   when `L' = q_{1,a}' m_a' = q_{1,b}' m_b'` and `gcd(Q L', Q') = 1`.
2. Exact physical off-diagonal Gram-trace duality identity
   `∑_{q ≠ q' ∈ Q_set} M_{q,q'}² = ∑_{n₁, n₂ ∈ N_set} φ(n₁) φ(n₂) [(∑_q W_{q,n₁} W_{q,n₂})² - ∑_q W_{q,n₁}² W_{q,n₂}²]`. -/
theorem paper6_thm1_6_bezout_denominator_extraction_and_gram_duality :
    (∀ {Q Q' L' q1a' q1b' ma' mb' inv_q1a inv_q1b inv_q1a' inv_q1b'
        u_Q u_Q' w_QL' h₁ h₂ twoN : ℤ},
      Q ≠ 0 → Q' ≠ 0 → L' ≠ 0 → q1a' ≠ 0 → q1b' ≠ 0 →
      L' = q1a' * ma' → L' = q1b' * mb' →
      IsCoprime (Q * L') Q' →
      (Q' * u_Q) ≡ 1 [ZMOD Q] →
      (Q * u_Q') ≡ 1 [ZMOD Q'] →
      (q1a' * inv_q1a') ≡ 1 [ZMOD Q'] →
      (q1b' * inv_q1b') ≡ 1 [ZMOD Q'] →
      (Q' * w_QL') ≡ 1 [ZMOD (Q * L')] →
      let Anum : ℤ := twoN * (L' * (h₁ * inv_q1a - h₂ * inv_q1b) - ma' * h₁ + mb' * h₂)
      let lhs : ℚ :=
        ((twoN * (h₁ * inv_q1a - h₂ * inv_q1b) * u_Q : ℤ) : ℚ) / (Q : ℚ) +
        ((twoN * (h₁ * inv_q1a' - h₂ * inv_q1b') * u_Q' : ℤ) : ℚ) / (Q' : ℚ)
      let rhs : ℚ :=
        ((twoN : ℚ) / ((Q * Q' : ℤ) : ℚ)) *
          ((h₁ : ℚ) / (q1a' : ℚ) - (h₂ : ℚ) / (q1b' : ℚ)) +
        ((Anum * w_QL' : ℤ) : ℚ) / ((Q * L' : ℤ) : ℚ)
      (∃ m : ℤ, lhs - rhs = (m : ℚ)) ∧ eRat lhs = eRat rhs) ∧
    (∀ {α β : Type*} [DecidableEq α]
      (Qset : Finset α) (Nset : Finset β) (φ : β → ℝ) (W : α → β → ℝ),
      let M : α → α → ℝ := fun q q' => ∑ n ∈ Nset, φ n * W q n * W q' n
      (∑ q ∈ Qset, ∑ q' ∈ Qset.erase q, (M q q') ^ 2) =
        ∑ n₁ ∈ Nset, ∑ n₂ ∈ Nset,
          φ n₁ * φ n₂ *
            ((∑ q ∈ Qset, W q n₁ * W q n₂) ^ 2 -
              ∑ q ∈ Qset, (W q n₁) ^ 2 * (W q n₂) ^ 2)) := by
  constructor
  · intro Q Q' L' q1a' q1b' ma' mb' inv_q1a inv_q1b inv_q1a' inv_q1b'
      u_Q u_Q' w_QL' h₁ h₂ twoN hQ hQ' hL' hq1a' hq1b' hLa hLb hcop
      huQ huQ' hinv_a' hinv_b' hwQL' Anum lhs rhs
    let D₁ : ℤ := h₁ * inv_q1a - h₂ * inv_q1b
    let D₂ : ℤ := ma' * h₁ - mb' * h₂
    let D₁' : ℤ := h₁ * inv_q1a' - h₂ * inv_q1b'
    let Num : ℤ :=
      twoN * D₁ * L' * (Q' * u_Q) + twoN * D₁' * L' * (Q * u_Q') -
        twoN * D₂ - Anum * (Q' * w_QL')
    rcases Int.modEq_iff_dvd.mp huQ.symm with ⟨t₁, ht₁⟩
    rcases Int.modEq_iff_dvd.mp huQ'.symm with ⟨t₂, ht₂⟩
    rcases Int.modEq_iff_dvd.mp hinv_a'.symm with ⟨t₃, ht₃⟩
    rcases Int.modEq_iff_dvd.mp hinv_b'.symm with ⟨t₄, ht₄⟩
    rcases Int.modEq_iff_dvd.mp hwQL'.symm with ⟨t₅, ht₅⟩
    have hdvd_QL' : (Q * L') ∣ Num := by
      refine ⟨twoN * D₁' * u_Q' + twoN * D₁ * t₁ - twoN * (L' * D₁ - D₂) * t₅, ?_⟩
      dsimp only [Num, Anum, D₁, D₂]
      linear_combination
        (twoN * (h₁ * inv_q1a - h₂ * inv_q1b) * L') * ht₁ -
        (twoN * (L' * (h₁ * inv_q1a - h₂ * inv_q1b) - (ma' * h₁ - mb' * h₂))) * ht₅
    have hdvd_Q' : Q' ∣ Num := by
      refine ⟨twoN * D₁ * L' * u_Q - Anum * w_QL' + twoN * D₁' * L' * t₂ +
        twoN * h₁ * ma' * t₃ - twoN * h₂ * mb' * t₄, ?_⟩
      dsimp only [Num, D₁', D₂]
      linear_combination
        (twoN * (h₁ * inv_q1a' - h₂ * inv_q1b') * L') * ht₂ +
        (twoN * h₁ * inv_q1a') * hLa -
        (twoN * h₂ * inv_q1b') * hLb +
        (twoN * h₁ * ma') * ht₃ -
        (twoN * h₂ * mb') * ht₄
    rcases hdvd_QL' with ⟨k₁, hk₁⟩
    have hdvd_Q'_k1 : Q' ∣ k₁ * (Q * L') := by
      rcases hdvd_Q' with ⟨k₂, hk₂⟩
      exact ⟨k₂, by linarith⟩
    rcases hcop with ⟨u, v, huv⟩
    have hdvd_k1 : Q' ∣ k₁ := by
      rcases hdvd_Q'_k1 with ⟨k₂, hk₂⟩
      refine ⟨u * k₂ + k₁ * v, ?_⟩
      calc
        k₁ = k₁ * (u * (Q * L') + v * Q') := by rw [huv, mul_one]
        _ = u * (k₁ * (Q * L')) + Q' * (k₁ * v) := by ring
        _ = u * (Q' * k₂) + Q' * (k₁ * v) := by rw [hk₂]
        _ = Q' * (u * k₂ + k₁ * v) := by ring
    rcases hdvd_k1 with ⟨m, hm⟩
    have hNum_eq : Num = (Q * Q' * L') * m := by
      rw [hk₁, hm]; ring
    have hexists : ∃ m : ℤ, lhs - rhs = (m : ℚ) := by
      refine ⟨m, ?_⟩
      have hQq : (Q : ℚ) ≠ 0 := by exact_mod_cast hQ
      have hQ'q : (Q' : ℚ) ≠ 0 := by exact_mod_cast hQ'
      have hL'q : (L' : ℚ) ≠ 0 := by exact_mod_cast hL'
      have hq1a'q : (q1a' : ℚ) ≠ 0 := by exact_mod_cast hq1a'
      have hq1b'q : (q1b' : ℚ) ≠ 0 := by exact_mod_cast hq1b'
      have hLa_q : (L' : ℚ) = (q1a' : ℚ) * (ma' : ℚ) := by exact_mod_cast hLa
      have hLb_q : (L' : ℚ) = (q1b' : ℚ) * (mb' : ℚ) := by exact_mod_cast hLb
      have hsub_frac :
          (h₁ : ℚ) / (q1a' : ℚ) - (h₂ : ℚ) / (q1b' : ℚ) = ((D₂ : ℤ) : ℚ) / (L' : ℚ) := by
        dsimp only [D₂]
        push_cast
        field_simp [hq1a'q, hq1b'q, hL'q]
        linear_combination (h₁ : ℚ) * (q1b' : ℚ) * hLa_q - (h₂ : ℚ) * (q1a' : ℚ) * hLb_q
      have hNum_q : ((Num : ℤ) : ℚ) = (Q : ℚ) * (Q' : ℚ) * (L' : ℚ) * (m : ℚ) := by
        exact_mod_cast hNum_eq
      dsimp only [lhs, rhs]
      rw [hsub_frac]
      dsimp only [Num, D₁, D₁'] at hNum_q
      push_cast at hNum_q ⊢
      field_simp [hQq, hQ'q, hL'q]
      linear_combination ((Q : ℚ) ^ 2 * (Q' : ℚ) * (L' : ℚ)) * hNum_q
    exact ⟨hexists, eRat_eq_of_sub_int hexists⟩
  · intro α β _ Qset Nset φ W M
    have hsplit :
        (∑ q ∈ Qset, ∑ q' ∈ Qset.erase q, (M q q') ^ 2) =
          (∑ q ∈ Qset, ∑ q' ∈ Qset, (M q q') ^ 2) - ∑ q ∈ Qset, (M q q) ^ 2 := by
      have hadd : ∀ q ∈ Qset,
          (M q q) ^ 2 + (∑ q' ∈ Qset.erase q, (M q q') ^ 2) = ∑ q' ∈ Qset, (M q q') ^ 2 :=
        fun q hq => Finset.add_sum_erase Qset (fun q' => (M q q') ^ 2) hq
      have hsum := Finset.sum_congr rfl hadd
      rw [Finset.sum_add_distrib] at hsum
      linarith
    rw [hsplit]
    have hexp_M2 : ∀ q q' : α,
        (M q q') ^ 2 =
          ∑ n₁ ∈ Nset, ∑ n₂ ∈ Nset,
            φ n₁ * φ n₂ * ((W q n₁ * W q n₂) * (W q' n₁ * W q' n₂)) := by
      intro q q'
      dsimp only [M]
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun n₁ _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun n₂ _ => by ring)
    have hall :
        (∑ q ∈ Qset, ∑ q' ∈ Qset, (M q q') ^ 2) =
          ∑ n₁ ∈ Nset, ∑ n₂ ∈ Nset,
            φ n₁ * φ n₂ * (∑ q ∈ Qset, W q n₁ * W q n₂) ^ 2 := by
      simp_rw [hexp_M2]
      have hswap1 :
          (∑ q ∈ Qset, ∑ q' ∈ Qset, ∑ n₁ ∈ Nset, ∑ n₂ ∈ Nset,
            φ n₁ * φ n₂ * ((W q n₁ * W q n₂) * (W q' n₁ * W q' n₂))) =
          ∑ n₁ ∈ Nset, ∑ n₂ ∈ Nset, ∑ q ∈ Qset, ∑ q' ∈ Qset,
            φ n₁ * φ n₂ * ((W q n₁ * W q n₂) * (W q' n₁ * W q' n₂)) := by
        calc
          _ = ∑ q ∈ Qset, ∑ n₁ ∈ Nset, ∑ q' ∈ Qset, ∑ n₂ ∈ Nset,
                φ n₁ * φ n₂ * ((W q n₁ * W q n₂) * (W q' n₁ * W q' n₂)) :=
                Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
          _ = ∑ n₁ ∈ Nset, ∑ q ∈ Qset, ∑ n₂ ∈ Nset, ∑ q' ∈ Qset,
                φ n₁ * φ n₂ * ((W q n₁ * W q n₂) * (W q' n₁ * W q' n₂)) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl (fun _ _ =>
                  Finset.sum_congr rfl (fun _ _ => Finset.sum_comm))
          _ = _ := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      rw [hswap1]
      refine Finset.sum_congr rfl (fun n₁ _ => Finset.sum_congr rfl (fun n₂ _ => ?_))
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl (fun q _ => ?_)
      rw [Finset.mul_sum, Finset.mul_sum]
    have hdiag :
        (∑ q ∈ Qset, (M q q) ^ 2) =
          ∑ n₁ ∈ Nset, ∑ n₂ ∈ Nset,
            φ n₁ * φ n₂ * (∑ q ∈ Qset, (W q n₁) ^ 2 * (W q n₂) ^ 2) := by
      simp_rw [hexp_M2]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun n₁ _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun n₂ _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun q _ => by ring)
    rw [hall, hdiag, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun n₁ _ => ?_)
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun n₂ _ => by ring)

end GoldbachZfcReduction
