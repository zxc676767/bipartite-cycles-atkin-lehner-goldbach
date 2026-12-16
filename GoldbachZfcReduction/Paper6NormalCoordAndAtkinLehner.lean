/-
Paper 6, Module 2: Normal-Coordinate Mellin L^1 Scale Invariance, Dirichlet Character
Evaluation Operator Norms, Pure Atkin-Lehner Double-Coset Kloosterman Unification, and
16-Dimensional Oldspace Reproducing Kernel (Theorems 1.3 and 1.4).

Formalizes Theorems 1.3 and 1.4 of Paper 6 in Lean 4 v4.15.0 + Mathlib4 v4.15.0 strictly from ZFC
(`{propext, Classical.choice, Quot.sound}`).
-/
import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Complex.Basic
import Mathlib.Data.Complex.Exponential
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Exponent
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.IntervalIntegral
import Mathlib.NumberTheory.DirichletCharacter.Basic
import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
import Mathlib.NumberTheory.MulChar.Basic
import Mathlib.NumberTheory.MulChar.Lemmas
import Mathlib.RingTheory.RootsOfUnity.Basic
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.RingTheory.RootsOfUnity.EnoughRootsOfUnity

open scoped BigOperators Matrix Classical
open MeasureTheory

namespace GoldbachZfcReduction

/-
================================================================================
Section 2.1: Theorem 1.3 -- Normal-Coordinate Mellin L^1 Scale Invariance,
Character Evaluation Operator Norms ||T_1||_op^2 = phi(N) and
||T_2||_op^2 = phi(N)|P_1|, and Full-Quotient r = 0 GRH Exponent Closure
================================================================================
-/

/-- Theorem 1.3(1): Normal-coordinate dyadic shell scale invariance:
for width `ε > 0` and height `H_ε = 2N / (ε M₁² M₂²)`, the product `H_ε * ε = 2N / (M₁² M₂²)`
is independent of `ε`, and the Fourier transform `f̂_ε(t) = (H_ε ε) ψ̂(ε t)` has `L¹` integral
`∫_{-R/ε}^{R/ε} ‖(H_ε ε) ψ̂(ε t)‖ dt = |H_ε| ∫_{-R}^{R} ‖ψ̂(u)‖ du` (width `ε` and bandwidth
`ε⁻¹` cancel identically). -/
theorem paper6_thm1_3_normal_coord_scale_invariance
    {twoN M₁ M₂ ε Hε R : ℝ} (hε : 0 < ε)
    (hHε : Hε = twoN / (ε * M₁ ^ 2 * M₂ ^ 2))
    (ψhat : ℝ → ℂ) :
    Hε * ε = twoN / (M₁ ^ 2 * M₂ ^ 2) ∧
    (∫ t in (-R / ε)..(R / ε), ‖((Hε * ε : ℝ) : ℂ) * ψhat (ε * t)‖) =
      |Hε| * ∫ u in (-R)..R, ‖ψhat u‖ := by
  have hε_ne : ε ≠ 0 := hε.ne'
  constructor
  · rw [hHε, div_mul_eq_mul_div, mul_comm twoN ε, mul_assoc ε (M₁ ^ 2) (M₂ ^ 2),
      mul_div_mul_left _ _ hε_ne]
  · have hnorm :
        (fun t : ℝ => ‖((Hε * ε : ℝ) : ℂ) * ψhat (ε * t)‖) =
          (fun t : ℝ => (|Hε| * ε) * ‖ψhat (ε * t)‖) := by
      ext t
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos hε]
    rw [hnorm, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_mul_left (fun u => ‖ψhat u‖) hε_ne]
    have hlo : ε * (-R / ε) = -R := mul_div_cancel₀ (-R) hε_ne
    have hhi : ε * (R / ε) = R := mul_div_cancel₀ R hε_ne
    rw [hlo, hhi, smul_eq_mul]
    calc
      (|Hε| * ε) * (ε⁻¹ * ∫ u in (-R)..R, ‖ψhat u‖)
        = |Hε| * (ε * ε⁻¹) * ∫ u in (-R)..R, ‖ψhat u‖ := by ring
      _ = |Hε| * ∫ u in (-R)..R, ‖ψhat u‖ := by rw [mul_inv_cancel₀ hε_ne, mul_one]

/-- Distinct integers in `[0, N)` (in particular any prime box `P₁ ⊂ [M₁, 2M₁]` with `2M₁ < N`)
inject into `ZMod N`. -/
theorem paper6_thm1_3_dyadic_box_injective_mod_N
    {N a₁ a₂ : ℕ} [NeZero N] (ha₁ : a₁ < N) (ha₂ : a₂ < N)
    (heq : (a₁ : ZMod N) = (a₂ : ZMod N)) : a₁ = a₂ := by
  have hv := congrArg ZMod.val heq
  rwa [ZMod.val_natCast_of_lt ha₁, ZMod.val_natCast_of_lt ha₂] at hv

/-- ZFC instance witnessing that `ℂ` contains primitive `n`-th roots of unity and cyclic
`rootsOfUnity n ℂ` for every `n ≠ 0`. -/
noncomputable instance instHasEnoughRootsOfUnityComplex (n : ℕ) [NeZero n] :
    HasEnoughRootsOfUnity ℂ n where
  prim := ⟨Complex.exp (2 * Real.pi * Complex.I / (n : ℂ)),
    Complex.isPrimitiveRoot_exp n (NeZero.ne n)⟩
  cyc := rootsOfUnity.isCyclic ℂ n

/-- Single-variable Dirichlet character evaluation operator
`(T₁ c)(a) = ∑_{χ mod N} c_χ conj(χ(a))`. -/
noncomputable def dirichletCharEval1 (N : ℕ) [NeZero N]
    (c : DirichletCharacter ℂ N → ℂ) (a : ℕ) : ℂ :=
  ∑ χ : DirichletCharacter ℂ N, c χ * star (χ (a : ZMod N))

/-- Two-variable Dirichlet character evaluation operator
`(T₂ c)(a₃, a₄) = ∑_{χ mod N} c_χ χ(a₃) conj(χ(a₄))`. -/
noncomputable def dirichletCharEval2 (N : ℕ) [NeZero N]
    (c : DirichletCharacter ℂ N → ℂ) (a₃ a₄ : ℕ) : ℂ :=
  ∑ χ : DirichletCharacter ℂ N, c χ * χ (a₃ : ZMod N) * star (χ (a₄ : ZMod N))

/-- Helper: for any unit `x : ZMod N` (`IsUnit x`), `star (χ x) = χ (x⁻¹)` and `‖χ x‖ = 1`. -/
private lemma dirichletChar_star_eq_map_inv_and_norm_sq {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) {x : ZMod N} (hx : IsUnit x) :
    star (χ x) = χ x⁻¹ ∧ ‖χ x‖ ^ 2 = 1 := by
  have hinv_mul : x⁻¹ * x = 1 := (ZMod.inv_mul_eq_one_of_isUnit hx x).mpr rfl
  have hprod : χ x⁻¹ * χ x = 1 := by
    rw [← map_mul, hinv_mul, map_one]
  have hchi_ne : χ x ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hprod
    exact zero_ne_one hprod
  have hstar : star (χ x) = χ x⁻¹ := by
    rw [MulChar.star_apply', MulChar.inv_apply_eq_inv']
    calc
      (χ x)⁻¹ = (χ x⁻¹ * χ x) * (χ x)⁻¹ := by rw [hprod, one_mul]
      _ = χ x⁻¹ * (χ x * (χ x)⁻¹) := by ring
      _ = χ x⁻¹ := by rw [mul_inv_cancel₀ hchi_ne, mul_one]
  refine ⟨hstar, ?_⟩
  have hnorm_mul : χ x * star (χ x) = 1 := by
    rw [hstar, mul_comm, hprod]
  have hre := congrArg Complex.re hnorm_mul
  rw [RCLike.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq,
    Complex.one_re] at hre
  exact hre

/-- Theorem 1.3(2a): Column orthogonality of `T₁^*` via Dirichlet character orthogonality mod `N`:
for `Nat.Coprime a₂ N`, `∑_{χ mod N} χ(a₁) conj(χ(a₂)) = φ(N)` if `a₁ ≡ a₂ (mod N)` and `0`
otherwise. -/
theorem paper6_thm1_3_T1_column_orthogonality
    {N : ℕ} [NeZero N] {a₁ a₂ : ℕ} (hcop₂ : Nat.Coprime a₂ N) :
    (∑ χ : DirichletCharacter ℂ N, χ (a₁ : ZMod N) * star (χ (a₂ : ZMod N))) =
      if (a₁ : ZMod N) = (a₂ : ZMod N) then (Nat.totient N : ℂ) else 0 := by
  have hu₂ : IsUnit (a₂ : ZMod N) := (ZMod.isUnit_iff_coprime a₂ N).mpr hcop₂
  have hcongr :
      (∑ χ : DirichletCharacter ℂ N, χ (a₁ : ZMod N) * star (χ (a₂ : ZMod N))) =
      ∑ χ : DirichletCharacter ℂ N, χ ((a₂ : ZMod N)⁻¹) * χ (a₁ : ZMod N) := by
    refine Finset.sum_congr rfl (fun χ _ => ?_)
    rw [(dirichletChar_star_eq_map_inv_and_norm_sq χ hu₂).1, mul_comm]
  rw [hcongr, DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu₂ (a₁ : ZMod N)]
  by_cases h : (a₁ : ZMod N) = (a₂ : ZMod N)
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (fun h' => h h'.symm)]

/-- Helper: row orthogonality of Dirichlet characters over `(ZMod N)ˣ`:
`∑_{u ∈ (ℤ/Nℤ)ˣ} conj(χ₁(u)) χ₂(u) = φ(N) δ_{χ₁, χ₂}`. -/
private lemma dirichletChar_row_orthogonality {N : ℕ} [NeZero N]
    (χ₁ χ₂ : DirichletCharacter ℂ N) :
    (∑ u : (ZMod N)ˣ, star (χ₁ (u : ZMod N)) * χ₂ (u : ZMod N)) =
      if χ₁ = χ₂ then (Nat.totient N : ℂ) else 0 := by
  classical
  let ψ : MulChar (ZMod N) ℂ := χ₁⁻¹ * χ₂
  have hterm : ∀ u : (ZMod N)ˣ, star (χ₁ (u : ZMod N)) * χ₂ (u : ZMod N) = ψ (u : ZMod N) := by
    intro u
    rw [MulChar.star_apply']
    rfl
  simp_rw [hterm]
  by_cases h12 : χ₁ = χ₂
  · subst h12
    rw [if_pos rfl]
    have hψ1 : ψ = 1 := inv_mul_cancel χ₁
    rw [hψ1]
    have h1 : ∀ u : (ZMod N)ˣ, (1 : MulChar (ZMod N) ℂ) (u : ZMod N) = 1 :=
      fun u => MulChar.one_apply_coe u
    simp_rw [h1]
    rw [Finset.sum_const, Finset.card_univ, ZMod.card_units_eq_totient N, nsmul_eq_mul, mul_one]
  · rw [if_neg h12]
    have hψ_ne1 : ψ ≠ 1 := by
      intro h1
      apply h12
      have hmul : χ₁ * (χ₁⁻¹ * χ₂) = χ₁ * 1 := congrArg (χ₁ * ·) h1
      rw [← mul_assoc, mul_inv_cancel, one_mul, mul_one] at hmul
      exact hmul.symm
    have hsum_img :
        (∑ u : (ZMod N)ˣ, ψ (u : ZMod N)) =
          ∑ z ∈ (Finset.univ : Finset (ZMod N)ˣ).image (fun u : (ZMod N)ˣ => (u : ZMod N)), ψ z := by
      symm
      exact Finset.sum_image (fun _ _ _ _ h => Units.ext h)
    have hsum_all :
        (∑ z ∈ (Finset.univ : Finset (ZMod N)ˣ).image (fun u : (ZMod N)ˣ => (u : ZMod N)), ψ z) =
          ∑ z : ZMod N, ψ z := by
      refine Finset.sum_subset (Finset.subset_univ _) (fun z _ hz => ?_)
      have hnot_unit : ¬ IsUnit z := by
        intro hu
        apply hz
        exact Finset.mem_image.mpr ⟨hu.unit, Finset.mem_univ _, hu.unit_spec⟩
      exact MulChar.map_nonunit ψ hnot_unit
    rw [hsum_img, hsum_all]
    exact MulChar.sum_eq_zero_of_ne_one hψ_ne1

/-- Exact Parseval identity on `(ℤ/Nℤ)ˣ` for Dirichlet character evaluation:
`∑_{u ∈ (ℤ/Nℤ)ˣ} ‖∑_χ c_χ conj(χ(u))‖² = φ(N) ∑_χ ‖c_χ‖²`. -/
theorem paper6_thm1_3_dirichlet_char_unit_parseval
    {N : ℕ} [NeZero N] (c : DirichletCharacter ℂ N → ℂ) :
    (∑ u : (ZMod N)ˣ, ‖∑ χ : DirichletCharacter ℂ N, c χ * star (χ (u : ZMod N))‖ ^ 2) =
      (Nat.totient N : ℝ) * ∑ χ : DirichletCharacter ℂ N, ‖c χ‖ ^ 2 := by
  classical
  have hnorm_re : ∀ z : ℂ, ‖z‖ ^ 2 = (z * star z).re := by
    intro z
    rw [RCLike.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  simp_rw [hnorm_re]
  rw [← Complex.re_sum]
  have hcomplex :
      (∑ u : (ZMod N)ˣ,
        (∑ χ₁ : DirichletCharacter ℂ N, c χ₁ * star (χ₁ (u : ZMod N))) *
          star (∑ χ₂ : DirichletCharacter ℂ N, c χ₂ * star (χ₂ (u : ZMod N)))) =
      (Nat.totient N : ℂ) *
        ∑ χ : DirichletCharacter ℂ N, c χ * star (c χ) := by
    have hexp : ∀ u : (ZMod N)ˣ,
        (∑ χ₁ : DirichletCharacter ℂ N, c χ₁ * star (χ₁ (u : ZMod N))) *
          star (∑ χ₂ : DirichletCharacter ℂ N, c χ₂ * star (χ₂ (u : ZMod N))) =
        ∑ χ₁ : DirichletCharacter ℂ N, ∑ χ₂ : DirichletCharacter ℂ N,
          (c χ₁ * star (c χ₂)) * (star (χ₁ (u : ZMod N)) * χ₂ (u : ZMod N)) := by
      intro u
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun χ₁ _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun χ₂ _ => ?_)
      rw [star_mul', star_star]
      ring
    simp_rw [hexp]
    rw [Finset.sum_comm]
    have hswap2 :
        (∑ χ₁ : DirichletCharacter ℂ N, ∑ u : (ZMod N)ˣ, ∑ χ₂ : DirichletCharacter ℂ N,
          (c χ₁ * star (c χ₂)) * (star (χ₁ (u : ZMod N)) * χ₂ (u : ZMod N))) =
        ∑ χ₁ : DirichletCharacter ℂ N, ∑ χ₂ : DirichletCharacter ℂ N,
          (c χ₁ * star (c χ₂)) *
            (∑ u : (ZMod N)ˣ, star (χ₁ (u : ZMod N)) * χ₂ (u : ZMod N)) := by
      refine Finset.sum_congr rfl (fun χ₁ _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun χ₂ _ => ?_)
      rw [← Finset.mul_sum]
    rw [hswap2]
    simp_rw [dirichletChar_row_orthogonality]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun χ₁ _ => ?_)
    have hite : ∀ χ₂ : DirichletCharacter ℂ N,
        (c χ₁ * star (c χ₂)) * (if χ₁ = χ₂ then (Nat.totient N : ℂ) else 0) =
        if χ₁ = χ₂ then (Nat.totient N : ℂ) * (c χ₁ * star (c χ₁)) else 0 := by
      intro χ₂
      by_cases h : χ₁ = χ₂
      · subst h; rw [if_pos rfl, if_pos rfl]; ring
      · rw [if_neg h, if_neg h, mul_zero]
    simp_rw [hite]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hcomplex]
  have hcast :
      ((Nat.totient N : ℂ) * ∑ χ : DirichletCharacter ℂ N, c χ * star (c χ)).re =
      (Nat.totient N : ℝ) * (∑ χ : DirichletCharacter ℂ N, (c χ * star (c χ)).re) := by
    have h1 : ((Nat.totient N : ℂ)) = ((Nat.totient N : ℝ) : ℂ) := by norm_cast
    rw [h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      Complex.re_sum]
  exact hcast

/-- Theorem 1.3(2b): Unconditional ZFC proof that `‖T₁‖_op² = φ(N)`:
(i) `∑_{a ∈ P₁} ‖(T₁ c)(a)‖² ≤ φ(N) ∑_χ ‖c_χ‖²` for every `c`;
(ii) whenever `P₁` is nonempty (`a₀ ∈ P₁`), `c₀(χ) := χ(a₀)` satisfies `∑_χ ‖c₀(χ)‖² = φ(N) > 0`
and attains exact equality `∑_{a ∈ P₁} ‖(T₁ c₀)(a)‖² = φ(N) ∑_χ ‖c₀(χ)‖²`. -/
theorem paper6_thm1_3_T1_operator_norm_sq
    {N : ℕ} [NeZero N] (P₁ : Finset ℕ)
    (hCop : ∀ a ∈ P₁, Nat.Coprime a N)
    (hInj : ∀ a₁ ∈ P₁, ∀ a₂ ∈ P₁, (a₁ : ZMod N) = (a₂ : ZMod N) → a₁ = a₂) :
    (∀ c : DirichletCharacter ℂ N → ℂ,
      (∑ a ∈ P₁, ‖dirichletCharEval1 N c a‖ ^ 2) ≤
        (Nat.totient N : ℝ) * ∑ χ : DirichletCharacter ℂ N, ‖c χ‖ ^ 2) ∧
    (∀ a₀ ∈ P₁,
      let c₀ : DirichletCharacter ℂ N → ℂ := fun χ => χ (a₀ : ZMod N)
      0 < (∑ χ : DirichletCharacter ℂ N, ‖c₀ χ‖ ^ 2) ∧
      (∑ a ∈ P₁, ‖dirichletCharEval1 N c₀ a‖ ^ 2) =
        (Nat.totient N : ℝ) * ∑ χ : DirichletCharacter ℂ N, ‖c₀ χ‖ ^ 2) := by
  classical
  constructor
  · intro c
    -- Embed `a ∈ P₁` into `(ZMod N)ˣ` via `ZMod.unitOfCoprime`
    let f : ℕ → (ZMod N)ˣ := fun a =>
      if ha : a ∈ P₁ then ZMod.unitOfCoprime a (hCop a ha) else 1
    have hf_val : ∀ a ∈ P₁, ((f a : (ZMod N)ˣ) : ZMod N) = (a : ZMod N) := by
      intro a ha
      dsimp only [f]
      rw [dif_pos ha, ZMod.coe_unitOfCoprime]
    have hf_inj : ∀ a₁ ∈ P₁, ∀ a₂ ∈ P₁, f a₁ = f a₂ → a₁ = a₂ := by
      intro a₁ ha₁ a₂ ha₂ heq
      have hv : ((f a₁ : (ZMod N)ˣ) : ZMod N) = ((f a₂ : (ZMod N)ˣ) : ZMod N) :=
        congrArg Units.val heq
      rw [hf_val a₁ ha₁, hf_val a₂ ha₂] at hv
      exact hInj a₁ ha₁ a₂ ha₂ hv
    have hsub :
        (∑ a ∈ P₁, ‖dirichletCharEval1 N c a‖ ^ 2) =
        ∑ u ∈ P₁.image f,
          ‖∑ χ : DirichletCharacter ℂ N, c χ * star (χ (u : ZMod N))‖ ^ 2 := by
      rw [Finset.sum_image hf_inj]
      refine Finset.sum_congr rfl (fun a ha => ?_)
      unfold dirichletCharEval1
      rw [hf_val a ha]
    rw [hsub, ← paper6_thm1_3_dirichlet_char_unit_parseval c]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
  · intro a₀ ha₀
    let c₀ : DirichletCharacter ℂ N → ℂ := fun χ => χ (a₀ : ZMod N)
    change 0 < (∑ χ : DirichletCharacter ℂ N, ‖c₀ χ‖ ^ 2) ∧
      (∑ a ∈ P₁, ‖dirichletCharEval1 N c₀ a‖ ^ 2) =
        (Nat.totient N : ℝ) * ∑ χ : DirichletCharacter ℂ N, ‖c₀ χ‖ ^ 2
    have hu₀ : IsUnit (a₀ : ZMod N) := (ZMod.isUnit_iff_coprime a₀ N).mpr (hCop a₀ ha₀)
    have hc₀_norm :
        (∑ χ : DirichletCharacter ℂ N, ‖c₀ χ‖ ^ 2) = (Nat.totient N : ℝ) := by
      have h1 : ∀ χ : DirichletCharacter ℂ N, ‖c₀ χ‖ ^ 2 = 1 :=
        fun χ => (dirichletChar_star_eq_map_inv_and_norm_sq χ hu₀).2
      simp_rw [h1]
      rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ N, nsmul_eq_mul, mul_one]
    have htot_pos : 0 < Nat.totient N := Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
    refine ⟨by rw [hc₀_norm]; exact_mod_cast htot_pos, ?_⟩
    have heval : ∀ a ∈ P₁,
        dirichletCharEval1 N c₀ a = if a = a₀ then (Nat.totient N : ℂ) else 0 := by
      intro a ha
      unfold dirichletCharEval1
      dsimp only [c₀]
      rw [paper6_thm1_3_T1_column_orthogonality (hCop a ha)]
      by_cases heq : a = a₀
      · subst heq; rw [if_pos rfl, if_pos rfl]
      · have hne_mod : (a₀ : ZMod N) ≠ (a : ZMod N) :=
          fun hm => heq (hInj a ha a₀ ha₀ hm.symm)
        rw [if_neg hne_mod, if_neg heq]
    have hsum_P₁ :
        (∑ a ∈ P₁, ‖dirichletCharEval1 N c₀ a‖ ^ 2) = (Nat.totient N : ℝ) ^ 2 := by
      have hcongr :
          (∑ a ∈ P₁, ‖dirichletCharEval1 N c₀ a‖ ^ 2) =
          ∑ a ∈ P₁, if a = a₀ then (Nat.totient N : ℝ) ^ 2 else 0 := by
        refine Finset.sum_congr rfl (fun a ha => ?_)
        rw [heval a ha]
        by_cases heq : a = a₀
        · rw [if_pos heq, if_pos heq, Complex.norm_natCast]
        · rw [if_neg heq, if_neg heq, norm_zero, sq, zero_mul]
      rw [hcongr, Finset.sum_ite_eq' P₁ a₀ (fun _ => (Nat.totient N : ℝ) ^ 2), if_pos ha₀]
    rw [hsum_P₁, hc₀_norm, sq]

/-- Theorem 1.3(2c): Unconditional ZFC proof that `‖T₂‖_op² = φ(N)|P₁|`:
(i) `∑_{a₃, a₄ ∈ P₁} ‖(T₂ c)(a₃, a₄)‖² ≤ φ(N)|P₁| ∑_χ ‖c_χ‖²` for every `c`;
(ii) whenever `P₁` is nonempty, `c₁(χ) := 1` satisfies `∑_χ ‖c₁(χ)‖² = φ(N) > 0` and attains
exact equality `∑_{a₃, a₄ ∈ P₁} ‖(T₂ c₁)(a₃, a₄)‖² = φ(N)|P₁| ∑_χ ‖c₁(χ)‖²`. -/
theorem paper6_thm1_3_T2_operator_norm_sq
    {N : ℕ} [NeZero N] (P₁ : Finset ℕ)
    (hCop : ∀ a ∈ P₁, Nat.Coprime a N)
    (hInj : ∀ a₁ ∈ P₁, ∀ a₂ ∈ P₁, (a₁ : ZMod N) = (a₂ : ZMod N) → a₁ = a₂) :
    (∀ c : DirichletCharacter ℂ N → ℂ,
      (∑ a₃ ∈ P₁, ∑ a₄ ∈ P₁, ‖dirichletCharEval2 N c a₃ a₄‖ ^ 2) ≤
        (Nat.totient N : ℝ) * (P₁.card : ℝ) * ∑ χ : DirichletCharacter ℂ N, ‖c χ‖ ^ 2) ∧
    (P₁.Nonempty →
      let c₁ : DirichletCharacter ℂ N → ℂ := fun _ => 1
      0 < (∑ χ : DirichletCharacter ℂ N, ‖c₁ χ‖ ^ 2) ∧
      (∑ a₃ ∈ P₁, ∑ a₄ ∈ P₁, ‖dirichletCharEval2 N c₁ a₃ a₄‖ ^ 2) =
        (Nat.totient N : ℝ) * (P₁.card : ℝ) * ∑ χ : DirichletCharacter ℂ N, ‖c₁ χ‖ ^ 2) := by
  classical
  have hT₁ := (paper6_thm1_3_T1_operator_norm_sq P₁ hCop hInj).1
  constructor
  · intro c
    have hrow : ∀ a₃ ∈ P₁,
        (∑ a₄ ∈ P₁, ‖dirichletCharEval2 N c a₃ a₄‖ ^ 2) ≤
          (Nat.totient N : ℝ) * ∑ χ : DirichletCharacter ℂ N, ‖c χ‖ ^ 2 := by
      intro a₃ ha₃
      let ca₃ : DirichletCharacter ℂ N → ℂ := fun χ => c χ * χ (a₃ : ZMod N)
      have heq : ∀ a₄ : ℕ, dirichletCharEval2 N c a₃ a₄ = dirichletCharEval1 N ca₃ a₄ := by
        intro a₄; rfl
      simp_rw [heq]
      have hbound := hT₁ ca₃
      have hu₃ : IsUnit (a₃ : ZMod N) := (ZMod.isUnit_iff_coprime a₃ N).mpr (hCop a₃ ha₃)
      have hnorm_eq : ∀ χ : DirichletCharacter ℂ N, ‖ca₃ χ‖ ^ 2 = ‖c χ‖ ^ 2 := by
        intro χ
        dsimp only [ca₃]
        rw [norm_mul, mul_pow, (dirichletChar_star_eq_map_inv_and_norm_sq χ hu₃).2, mul_one]
      simp_rw [hnorm_eq] at hbound
      exact hbound
    calc
      (∑ a₃ ∈ P₁, ∑ a₄ ∈ P₁, ‖dirichletCharEval2 N c a₃ a₄‖ ^ 2)
        ≤ ∑ _a₃ ∈ P₁, ((Nat.totient N : ℝ) * ∑ χ : DirichletCharacter ℂ N, ‖c χ‖ ^ 2) :=
          Finset.sum_le_sum hrow
      _ = (P₁.card : ℝ) * ((Nat.totient N : ℝ) * ∑ χ : DirichletCharacter ℂ N, ‖c χ‖ ^ 2) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = (Nat.totient N : ℝ) * (P₁.card : ℝ) * ∑ χ : DirichletCharacter ℂ N, ‖c χ‖ ^ 2 := by
          ring
  · intro _hP₁
    let c₁ : DirichletCharacter ℂ N → ℂ := fun _ => 1
    change 0 < (∑ χ : DirichletCharacter ℂ N, ‖c₁ χ‖ ^ 2) ∧
      (∑ a₃ ∈ P₁, ∑ a₄ ∈ P₁, ‖dirichletCharEval2 N c₁ a₃ a₄‖ ^ 2) =
        (Nat.totient N : ℝ) * (P₁.card : ℝ) * ∑ χ : DirichletCharacter ℂ N, ‖c₁ χ‖ ^ 2
    have hc₁_norm :
        (∑ χ : DirichletCharacter ℂ N, ‖c₁ χ‖ ^ 2) = (Nat.totient N : ℝ) := by
      dsimp only [c₁]
      simp only [norm_one, one_pow]
      rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
        DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ N, nsmul_eq_mul, mul_one]
    have htot_pos : 0 < Nat.totient N := Nat.totient_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
    refine ⟨by rw [hc₁_norm]; exact_mod_cast htot_pos, ?_⟩
    have hinner : ∀ a₃ ∈ P₁,
        (∑ a₄ ∈ P₁, ‖dirichletCharEval2 N c₁ a₃ a₄‖ ^ 2) = (Nat.totient N : ℝ) ^ 2 := by
      intro a₃ ha₃
      have hcongr :
          (∑ a₄ ∈ P₁, ‖dirichletCharEval2 N c₁ a₃ a₄‖ ^ 2) =
          ∑ a₄ ∈ P₁, if a₄ = a₃ then (Nat.totient N : ℝ) ^ 2 else 0 := by
        refine Finset.sum_congr rfl (fun a₄ ha₄ => ?_)
        have hev : dirichletCharEval2 N c₁ a₃ a₄ =
            if (a₃ : ZMod N) = (a₄ : ZMod N) then (Nat.totient N : ℂ) else 0 := by
          unfold dirichletCharEval2
          dsimp only [c₁]
          simp only [one_mul]
          exact paper6_thm1_3_T1_column_orthogonality (hCop a₄ ha₄)
        rw [hev]
        by_cases heq : a₄ = a₃
        · subst heq; rw [if_pos rfl, if_pos rfl, Complex.norm_natCast]
        · have hne_mod : (a₃ : ZMod N) ≠ (a₄ : ZMod N) :=
            fun hm => heq (hInj a₄ ha₄ a₃ ha₃ hm.symm)
          rw [if_neg hne_mod, if_neg heq, norm_zero, sq, zero_mul]
      rw [hcongr, Finset.sum_ite_eq' P₁ a₃ (fun _ => (Nat.totient N : ℝ) ^ 2), if_pos ha₃]
    calc
      (∑ a₃ ∈ P₁, ∑ a₄ ∈ P₁, ‖dirichletCharEval2 N c₁ a₃ a₄‖ ^ 2)
        = ∑ _a₃ ∈ P₁, (Nat.totient N : ℝ) ^ 2 := Finset.sum_congr rfl hinner
      _ = (P₁.card : ℝ) * (Nat.totient N : ℝ) ^ 2 := by rw [Finset.sum_const, nsmul_eq_mul]
      _ = (Nat.totient N : ℝ) * (P₁.card : ℝ) * ∑ χ : DirichletCharacter ℂ N, ‖c₁ χ‖ ^ 2 := by
          rw [hc₁_norm]; ring

/-- Theorem 1.3(3), equation `(1.9)`: Harman-square `r = 0` ratio factorization, dyadic cutoff
balancing, and strict negative exponent margins across `2α₁ + α₂ > 1` (100 percent of `[1/3, 0.451]²`)
and `(1/4)α₁ + α₂ > 1/2`. -/
theorem paper6_thm1_3_harman_r0_exponent_closure
    {N M₁ M₂ C₁ C₂ : ℝ} (hN : 0 < N) (hM₁ : 0 < M₁) (hM₂ : 0 < M₂) :
    (Real.sqrt N * (M₁ * Real.sqrt M₁) * M₂) / (M₁ ^ 2 * M₂ ^ 2) =
      Real.sqrt (N / (M₁ ^ 2 * M₂)) * Real.sqrt (M₁ / M₂) ∧
    (let ε₁ := Real.sqrt N / ((M₁ * Real.sqrt M₁) * M₂)
     C₁ * (N / ε₁) + C₂ * (ε₁ * M₁ ^ 3 * M₂ ^ 2) =
       (C₁ + C₂) * (Real.sqrt N * (M₁ * Real.sqrt M₁) * M₂)) ∧
    (∀ {α₁ α₂ : ℝ}, α₁ ≤ α₂ → 1 < 2 * α₁ + α₂ →
      (1 / 2 + (3 / 2) * α₁ + α₂) - (2 * α₁ + 2 * α₂) < 0) ∧
    (∀ {α₁ α₂ : ℝ}, (1 : ℝ) / 3 < α₁ → α₁ ≤ α₂ → α₂ ≤ (451 : ℝ) / 1000 →
      (1 / 2 + (3 / 2) * α₁ + α₂) - (2 * α₁ + 2 * α₂) < 0) ∧
    (∀ {α₁ α₂ : ℝ}, (1 : ℝ) / 2 < (1 / 4) * α₁ + α₂ →
      (1 / 2 + (7 / 4) * α₁ + α₂) - (2 * α₁ + 2 * α₂) < 0) := by
  have hsqN : Real.sqrt N ^ 2 = N := Real.sq_sqrt hN.le
  have hsqM₁ : Real.sqrt M₁ ^ 2 = M₁ := Real.sq_sqrt hM₁.le
  have hsqM₂ : Real.sqrt M₂ ^ 2 = M₂ := Real.sq_sqrt hM₂.le
  have hsN_pos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hN
  have hsM₁_pos : 0 < Real.sqrt M₁ := Real.sqrt_pos.mpr hM₁
  have hsM₂_pos : 0 < Real.sqrt M₂ := Real.sqrt_pos.mpr hM₂
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Real.sqrt_div hN.le, Real.sqrt_div hM₁.le,
      Real.sqrt_mul (sq_nonneg M₁), Real.sqrt_sq hM₁.le]
    field_simp [hM₁.ne', hM₂.ne', hsM₁_pos.ne', hsM₂_pos.ne']
    have hm2 : Real.sqrt M₂ * Real.sqrt M₂ = M₂ := Real.mul_self_sqrt hM₂.le
    calc
      Real.sqrt N * (M₁ * Real.sqrt M₁) * M₂ * (M₁ * Real.sqrt M₂ * Real.sqrt M₂)
        = Real.sqrt N * Real.sqrt M₁ * M₁ ^ 2 * M₂ * (Real.sqrt M₂ * Real.sqrt M₂) := by ring
      _ = Real.sqrt N * Real.sqrt M₁ * (M₁ ^ 2 * M₂ ^ 2) := by rw [hm2]; ring
  · intro ε₁
    dsimp only [ε₁]
    field_simp [hsN_pos.ne', hM₁.ne', hsM₁_pos.ne', hM₂.ne']
    have hm1 : Real.sqrt M₁ * Real.sqrt M₁ = M₁ := Real.mul_self_sqrt hM₁.le
    have hn1 : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hN.le
    calc
      C₁ * (N * (M₁ * Real.sqrt M₁ * M₂)) * (M₁ * Real.sqrt M₁ * M₂) +
          C₂ * (Real.sqrt N * M₁ ^ 3 * M₂ ^ 2) * Real.sqrt N
        = C₁ * N * M₁ ^ 2 * (Real.sqrt M₁ * Real.sqrt M₁) * M₂ ^ 2 +
            C₂ * (Real.sqrt N * Real.sqrt N) * M₁ ^ 3 * M₂ ^ 2 := by ring
      _ = (C₁ + C₂) * N * M₁ ^ 3 * M₂ ^ 2 := by rw [hm1, hn1]; ring
      _ = (C₁ + C₂) * (Real.sqrt N * Real.sqrt N) * M₁ ^ 2 *
            (Real.sqrt M₁ * Real.sqrt M₁) * M₂ ^ 2 := by rw [hm1, hn1]; ring
      _ = (C₁ + C₂) * (Real.sqrt N * (M₁ * Real.sqrt M₁) * M₂) *
            (Real.sqrt N * (M₁ * Real.sqrt M₁ * M₂)) := by ring
  · intro α₁ α₂ h12 hcontr
    linarith
  · intro α₁ α₂ hlo h12 _hhi
    linarith
  · intro α₁ α₂ houter
    linarith

/-
================================================================================
Section 2.2: Theorem 1.4(1)-(2) -- Determinant Phase Cancellation, Remainder-Free
Bezout Reciprocity, Pure Atkin-Lehner W_{a_1 a_2} Double-Coset Unification, and
Universal Bessel Equilibrium
================================================================================
-/

/-- `2 × 2` matrix constructor on `Fin 2` without bang-literal syntax. -/
def mat2x2 {R : Type*} (a b c d : R) : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j =>
    if i = 0 then (if j = 0 then a else b)
    else (if j = 0 then c else d)

theorem mat2x2_mul {R : Type*} [Semiring R] (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : R) :
    mat2x2 a₁ b₁ c₁ d₁ * mat2x2 a₂ b₂ c₂ d₂ =
      mat2x2 (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂)
        (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, mat2x2]

theorem smul_mat2x2 {R : Type*} [Semiring R] (s a b c d : R) :
    s • mat2x2 a b c d = mat2x2 (s * a) (s * b) (s * c) (s * d) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat2x2]

theorem mat2x2_one {R : Type*} [Zero R] [One R] :
    mat2x2 (1 : R) 0 0 1 = (1 : Matrix (Fin 2) (Fin 2) R) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mat2x2]

/-- Additive character `e(q) = exp(2π i q)` on `ℚ`. -/
noncomputable def eRat (q : ℚ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ((q : ℝ) : ℂ))

theorem eRat_add (q₁ q₂ : ℚ) : eRat (q₁ + q₂) = eRat q₁ * eRat q₂ := by
  unfold eRat
  push_cast
  rw [mul_add, Complex.exp_add]

theorem eRat_int (m : ℤ) : eRat (m : ℚ) = 1 := by
  unfold eRat
  push_cast
  rw [Complex.exp_eq_one_iff]
  exact ⟨m, by ring⟩

theorem eRat_eq_of_sub_int {q₁ q₂ : ℚ} (h : ∃ m : ℤ, q₁ - q₂ = (m : ℚ)) :
    eRat q₁ = eRat q₂ := by
  rcases h with ⟨m, hm⟩
  have hq : q₁ = q₂ + (m : ℚ) := eq_add_of_sub_eq' hm
  rw [hq, eRat_add, eRat_int, mul_one]

/-- Helper: Bezout Euclid lemma `m ∣ x * K → IsCoprime K m → m ∣ x` over `ℤ`. -/
private lemma int_dvd_of_dvd_mul_isCoprime {m x K : ℤ}
    (hdvd : m ∣ x * K) (hcop : IsCoprime K m) : m ∣ x := by
  rcases hcop with ⟨u, v, huv⟩
  rcases hdvd with ⟨q, hq⟩
  refine ⟨u * q + x * v, ?_⟩
  calc
    x = x * (u * K + v * m) := by rw [huv, mul_one]
    _ = u * (x * K) + m * (x * v) := by ring
    _ = u * (m * q) + m * (x * v) := by rw [hq]
    _ = m * (u * q + x * v) := by ring

/-- Theorem 1.4(1a), equation `(1.11)`: Exact determinant phase cancellation modulo `1`:
whenever `k₂ ℓ = a₁ b₄ (a₃ - a₂) + b₃ a₂ (a₁ - a₄)`, `q = a₂ a₄ b₃ ≠ 0`, `a₄ ≠ 0`,
`gcd(k₂ a₁ a₃ b₄, q) = 1`, `(a₁ a₃ b₄) u_q ≡ 1 (mod q)`, `(k₂ a₃) v_q ≡ 1 (mod q)`, and
`(k₂ a₃ b₄) w_{a₄} ≡ 1 (mod a₄)`, the rational phase difference is an exact integer (hence
identical under `e(·)`). -/
theorem paper6_thm1_4_determinant_phase_cancellation
    {a₁ a₂ a₃ a₄ b₃ b₄ k₂ ℓ twoN u_q v_q w_a4 : ℤ}
    (ha₂ : a₂ ≠ 0) (ha₄ : a₄ ≠ 0) (hb₃ : b₃ ≠ 0)
    (hk₂_psi : k₂ * ℓ = a₁ * b₄ * (a₃ - a₂) + b₃ * a₂ * (a₁ - a₄))
    (hCop : IsCoprime (k₂ * a₁ * a₃ * b₄) (a₂ * a₄ * b₃))
    (hu_q : ((a₁ * a₃ * b₄) * u_q) ≡ 1 [ZMOD (a₂ * a₄ * b₃)])
    (hv_q : ((k₂ * a₃) * v_q) ≡ 1 [ZMOD (a₂ * a₄ * b₃)])
    (hw_a4 : ((k₂ * a₃ * b₄) * w_a4) ≡ 1 [ZMOD a₄]) :
    let q := a₂ * a₄ * b₃
    (∃ m : ℤ,
      ((twoN * ℓ * u_q : ℤ) : ℚ) / (q : ℚ) -
        (((twoN * (a₃ - a₂) * v_q : ℤ) : ℚ) / (q : ℚ) +
          ((twoN * w_a4 : ℤ) : ℚ) / (a₄ : ℚ)) = (m : ℚ)) ∧
    eRat (((twoN * ℓ * u_q : ℤ) : ℚ) / ((a₂ * a₄ * b₃ : ℤ) : ℚ)) =
      eRat (((twoN * (a₃ - a₂) * v_q : ℤ) : ℚ) / ((a₂ * a₄ * b₃ : ℤ) : ℚ)) *
        eRat (((twoN * w_a4 : ℤ) : ℚ) / (a₄ : ℚ)) := by
  let q : ℤ := a₂ * a₄ * b₃
  have hq_ne : (q : ℚ) ≠ 0 := by
    dsimp only [q]
    exact_mod_cast mul_ne_zero (mul_ne_zero ha₂ ha₄) hb₃
  have ha₄_q : (a₄ : ℚ) ≠ 0 := by exact_mod_cast ha₄
  -- Show `q ∣ (ℓ * u_q - (a₃ - a₂) * v_q - a₂ * b₃ * w_a4)` by multiplying by `K = k₂ * a₁ * a₃ * b₄`
  rcases Int.modEq_iff_dvd.mp hu_q.symm with ⟨t₁, ht₁⟩
  rcases Int.modEq_iff_dvd.mp hv_q.symm with ⟨t₂, ht₂⟩
  rcases Int.modEq_iff_dvd.mp hw_a4.symm with ⟨t₃, ht₃⟩
  have hdvd_K :
      q ∣ (ℓ * u_q - (a₃ - a₂) * v_q - a₂ * b₃ * w_a4) * (k₂ * a₁ * a₃ * b₄) := by
    refine ⟨(k₂ * ℓ) * t₁ - a₁ * b₄ * (a₃ - a₂) * t₂ - a₁ * t₃ - 1, ?_⟩
    dsimp only [q]
    linear_combination
      (k₂ * ℓ) * ht₁ - a₁ * b₄ * (a₃ - a₂) * ht₂ - a₂ * b₃ * a₁ * ht₃ + hk₂_psi
  have hdvd_base : q ∣ (ℓ * u_q - (a₃ - a₂) * v_q - a₂ * b₃ * w_a4) :=
    int_dvd_of_dvd_mul_isCoprime hdvd_K hCop
  rcases hdvd_base with ⟨m₀, hm₀⟩
  have hexists :
      ∃ m : ℤ,
        ((twoN * ℓ * u_q : ℤ) : ℚ) / (q : ℚ) -
          (((twoN * (a₃ - a₂) * v_q : ℤ) : ℚ) / (q : ℚ) +
            ((twoN * w_a4 : ℤ) : ℚ) / (a₄ : ℚ)) = (m : ℚ) := by
    refine ⟨twoN * m₀, ?_⟩
    have hnum_z :
        twoN * ℓ * u_q - twoN * (a₃ - a₂) * v_q - twoN * w_a4 * (a₂ * b₃) =
          q * (twoN * m₀) := by
      calc
        twoN * ℓ * u_q - twoN * (a₃ - a₂) * v_q - twoN * w_a4 * (a₂ * b₃)
          = twoN * (ℓ * u_q - (a₃ - a₂) * v_q - a₂ * b₃ * w_a4) := by ring
        _ = twoN * (q * m₀) := by rw [hm₀]
        _ = q * (twoN * m₀) := by ring
    have hnum_q :
        (twoN : ℚ) * (ℓ : ℚ) * (u_q : ℚ) -
          (twoN : ℚ) * ((a₃ : ℚ) - (a₂ : ℚ)) * (v_q : ℚ) -
          (twoN : ℚ) * (w_a4 : ℚ) * ((a₂ : ℚ) * (b₃ : ℚ)) =
          (q : ℚ) * ((twoN : ℚ) * (m₀ : ℚ)) := by
      exact_mod_cast hnum_z
    have hq_def : (q : ℚ) = (a₂ : ℚ) * (a₄ : ℚ) * (b₃ : ℚ) := by
      dsimp only [q]; push_cast; ring
    push_cast
    field_simp [hq_ne, ha₄_q]
    linear_combination (a₄ : ℚ) * (q : ℚ) * hnum_q -
      (twoN : ℚ) * (w_a4 : ℚ) * (q : ℚ) * hq_def
  refine ⟨hexists, ?_⟩
  rw [← eRat_add]
  exact eRat_eq_of_sub_int hexists

/-- Theorem 1.4(1b): Remainder-free Bezout reciprocity:
(i) exact identity `u / B + v / A = 1 / (A B)` whenever `A u + B v = 1` (`A, B ≠ 0`);
(ii) modular-inverse reciprocity `u / B ≡ 1 / (A B) - v / A (mod 1)` for arbitrary representatives
`A u ≡ 1 (mod B)` and `B v ≡ 1 (mod A)` (`gcd(A, B) = 1`). -/
theorem paper6_thm1_4_bezout_reciprocity_mod_one
    {A B u v : ℤ} (hA : A ≠ 0) (hB : B ≠ 0) :
    (A * u + B * v = 1 →
      (u : ℚ) / (B : ℚ) + (v : ℚ) / (A : ℚ) = 1 / ((A * B : ℤ) : ℚ)) ∧
    ((A * u) ≡ 1 [ZMOD B] → (B * v) ≡ 1 [ZMOD A] → IsCoprime A B →
      ∃ m : ℤ, (u : ℚ) / (B : ℚ) - (1 / ((A * B : ℤ) : ℚ) - (v : ℚ) / (A : ℚ)) = (m : ℚ)) := by
  have hAq : (A : ℚ) ≠ 0 := by exact_mod_cast hA
  have hBq : (B : ℚ) ≠ 0 := by exact_mod_cast hB
  constructor
  · intro hbez
    have hbez_q : (A : ℚ) * (u : ℚ) + (B : ℚ) * (v : ℚ) = 1 := by exact_mod_cast hbez
    push_cast
    rw [div_add_div _ _ hBq hAq, mul_comm (B : ℚ) (A : ℚ)]
    congr 1
    linarith
  · intro hu hv hcop
    -- Both `B` and `A` divide `A u + B v - 1`, so `A * B ∣ (A u + B v - 1)`
    rcases Int.modEq_iff_dvd.mp hu.symm with ⟨kB, hkB⟩
    rcases Int.modEq_iff_dvd.mp hv.symm with ⟨kA, hkA⟩
    have hdB : B ∣ (A * u + B * v - 1) := ⟨kB + v, by linarith⟩
    have hdA : A ∣ (A * u + B * v - 1) := ⟨kA + u, by linarith⟩
    rcases hdA with ⟨qA, hqA⟩
    have hdB_qA : B ∣ qA * A := by
      rcases hdB with ⟨qB, hqB⟩
      refine ⟨qB, ?_⟩
      linarith
    rcases int_dvd_of_dvd_mul_isCoprime hdB_qA hcop with ⟨m, hm⟩
    refine ⟨m, ?_⟩
    have hAB_z : A * u + B * v - 1 = (A * B) * m := by
      rw [hqA, hm]; ring
    have hAB_q : (A : ℚ) * (u : ℚ) + (B : ℚ) * (v : ℚ) - 1 =
        (A : ℚ) * (B : ℚ) * (m : ℚ) := by
      exact_mod_cast hAB_z
    push_cast
    field_simp [hAq, hBq]
    linear_combination ((A : ℚ) * (B : ℚ)) * hAB_q

/-- Unit-width Atkin-Lehner scaling matrix
`W_r^{(D₄)} = (1/√r) [[r, y], [r s, r w₀]] = [[√r, y/√r], [s √r, w₀ √r]]`. -/
noncomputable def atkinLehnerMatrix (r s y w₀ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  mat2x2 (Real.sqrt r) (y / Real.sqrt r) (s * Real.sqrt r) (w₀ * Real.sqrt r)

/-- Theorem 1.4(2a): `W_r^{(D₄)} ∈ SL₂(ℝ)` (`det W_r^{(D₄)} = 1`) whenever `r > 0` and
`r w₀ - s y = 1`. -/
theorem paper6_thm1_4_atkin_lehner_matrix_det_one
    {r s y w₀ : ℝ} (hr : 0 < r) (hbez : r * w₀ - s * y = 1) :
    Matrix.det (atkinLehnerMatrix r s y w₀) = 1 := by
  have hsr : Real.sqrt r ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
  have hsq : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hr.le
  rw [Matrix.det_fin_two]
  simp only [atkinLehnerMatrix, mat2x2, Matrix.of_apply, ↓reduceIte, Fin.one_eq_zero_iff,
    OfNat.one_ne_ofNat]
  calc
    Real.sqrt r * (w₀ * Real.sqrt r) - (y / Real.sqrt r) * (s * Real.sqrt r)
      = (Real.sqrt r * Real.sqrt r) * w₀ - s * y * (Real.sqrt r / Real.sqrt r) := by ring
    _ = r * w₀ - s * y * 1 := by rw [hsq, div_self hsr]
    _ = 1 := by linarith

/-- The symplectic Kuznetsov dual polynomial
`N_{Kuz}(b₃^*, b₄^*; a₁, a₂, a₃, a₄) = a₂ a₃ (a₁ - a₄) b₄^* + a₁ a₄ (a₃ - a₂) b₃^*`. -/
def kuznetsovDualPoly (b₃s b₄s a₁ a₂ a₃ a₄ : ℤ) : ℤ :=
  a₂ * a₃ * (a₁ - a₄) * b₄s + a₁ * a₄ * (a₃ - a₂) * b₃s

/-- Theorem 1.4(2b): Local congruences of `N_{Kuz}` modulo `a₁, a₂, a₃, a₄` and exact cusp twist
cancellation `e(-N_{Kuz} (s⁻¹ mod r) / r) = e(b₄^* / a₁ - b₃^* / a₂)` (`r = a₁ a₂`, `s = a₃ a₄`). -/
theorem paper6_thm1_4_nkuz_local_congruences_and_cusp_twist
    {b₃s b₄s a₁ a₂ a₃ a₄ sInv : ℤ} :
    kuznetsovDualPoly b₃s b₄s a₁ a₂ a₃ a₄ ≡ (- a₂ * a₃ * a₄ * b₄s) [ZMOD a₁] ∧
    kuznetsovDualPoly b₃s b₄s a₁ a₂ a₃ a₄ ≡ (a₁ * a₃ * a₄ * b₃s) [ZMOD a₂] ∧
    kuznetsovDualPoly b₃s b₄s a₁ a₂ a₃ a₄ ≡ (- a₁ * a₂ * a₄ * b₃s) [ZMOD a₃] ∧
    kuznetsovDualPoly b₃s b₄s a₁ a₂ a₃ a₄ ≡ (a₁ * a₂ * a₃ * b₄s) [ZMOD a₄] ∧
    (a₁ ≠ 0 → a₂ ≠ 0 → IsCoprime a₁ a₂ →
      ((a₃ * a₄) * sInv) ≡ 1 [ZMOD (a₁ * a₂)] →
      (∃ m : ℤ,
        (- (kuznetsovDualPoly b₃s b₄s a₁ a₂ a₃ a₄ : ℚ) * (sInv : ℚ)) / ((a₁ * a₂ : ℤ) : ℚ) -
          ((b₄s : ℚ) / (a₁ : ℚ) - (b₃s : ℚ) / (a₂ : ℚ)) = (m : ℚ)) ∧
      eRat ((- (kuznetsovDualPoly b₃s b₄s a₁ a₂ a₃ a₄ : ℚ) * (sInv : ℚ)) / ((a₁ * a₂ : ℤ) : ℚ)) =
        eRat ((b₄s : ℚ) / (a₁ : ℚ) - (b₃s : ℚ) / (a₂ : ℚ))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Int.modEq_iff_dvd]
    refine ⟨- (a₂ * a₃ * b₄s + a₄ * (a₃ - a₂) * b₃s), ?_⟩
    unfold kuznetsovDualPoly; ring
  · rw [Int.modEq_iff_dvd]
    refine ⟨- (a₃ * (a₁ - a₄) * b₄s - a₁ * a₄ * b₃s), ?_⟩
    unfold kuznetsovDualPoly; ring
  · rw [Int.modEq_iff_dvd]
    refine ⟨- (a₂ * (a₁ - a₄) * b₄s + a₁ * a₄ * b₃s), ?_⟩
    unfold kuznetsovDualPoly; ring
  · rw [Int.modEq_iff_dvd]
    refine ⟨a₂ * a₃ * b₄s - a₁ * (a₃ - a₂) * b₃s, ?_⟩
    unfold kuznetsovDualPoly; ring
  · intro ha₁ ha₂ hcop12 hsInv
    rcases Int.modEq_iff_dvd.mp hsInv.symm with ⟨k, hk⟩
    have hs1 : (a₃ * a₄) * sInv = 1 + (a₁ * a₂) * k := by linarith
    -- Show `a₁ * a₂ ∣ (- N_{Kuz} * sInv - a₂ * b₄s + a₁ * b₃s)`
    have hd1 : a₁ ∣ (- kuznetsovDualPoly b₃s b₄s a₁ a₂ a₃ a₄ * sInv - a₂ * b₄s + a₁ * b₃s) := by
      refine ⟨- a₂ * a₃ * b₄s * sInv - a₄ * (a₃ - a₂) * b₃s * sInv + a₂ ^ 2 * b₄s * k + b₃s, ?_⟩
      unfold kuznetsovDualPoly
      linear_combination (a₂ * b₄s) * hs1
    have hd2 : a₂ ∣ (- kuznetsovDualPoly b₃s b₄s a₁ a₂ a₃ a₄ * sInv - a₂ * b₄s + a₁ * b₃s) := by
      refine ⟨- a₃ * (a₁ - a₄) * b₄s * sInv + a₁ * a₄ * b₃s * sInv - a₁ ^ 2 * b₃s * k - b₄s, ?_⟩
      unfold kuznetsovDualPoly
      linear_combination - (a₁ * b₃s) * hs1
    rcases hd1 with ⟨q₁, hq₁⟩
    have hd2_q1 : a₂ ∣ q₁ * a₁ := by
      rcases hd2 with ⟨q₂, hq₂⟩
      exact ⟨q₂, by linarith⟩
    rcases int_dvd_of_dvd_mul_isCoprime hd2_q1 hcop12 with ⟨m, hm⟩
    have hexists :
        ∃ m : ℤ,
          (- (kuznetsovDualPoly b₃s b₄s a₁ a₂ a₃ a₄ : ℚ) * (sInv : ℚ)) / ((a₁ * a₂ : ℤ) : ℚ) -
            ((b₄s : ℚ) / (a₁ : ℚ) - (b₃s : ℚ) / (a₂ : ℚ)) = (m : ℚ) := by
      refine ⟨m, ?_⟩
      have hz :
          - kuznetsovDualPoly b₃s b₄s a₁ a₂ a₃ a₄ * sInv - a₂ * b₄s + a₁ * b₃s =
            (a₁ * a₂) * m := by
        rw [hq₁, hm]; ring
      have hq :
          - (kuznetsovDualPoly b₃s b₄s a₁ a₂ a₃ a₄ : ℚ) * (sInv : ℚ) -
            (a₂ : ℚ) * (b₄s : ℚ) + (a₁ : ℚ) * (b₃s : ℚ) =
            (a₁ : ℚ) * (a₂ : ℚ) * (m : ℚ) := by
        exact_mod_cast hz
      have ha₁_q : (a₁ : ℚ) ≠ 0 := by exact_mod_cast ha₁
      have ha₂_q : (a₂ : ℚ) ≠ 0 := by exact_mod_cast ha₂
      push_cast
      field_simp [ha₁_q, ha₂_q]
      linear_combination ((a₁ : ℚ) * (a₂ : ℚ)) * hq
    exact ⟨hexists, eRat_eq_of_sub_int hexists⟩

/-- Additive character `e_c(z) = exp(2π i (z.val / c))` on `ZMod c`. -/
noncomputable def eZMod (c : ℕ) (z : ZMod c) : ℂ :=
  eRat ((z.val : ℚ) / (c : ℚ))

theorem eZMod_intCast {c : ℕ} [NeZero c] (n : ℤ) :
    eZMod c (n : ZMod c) = eRat ((n : ℚ) / (c : ℚ)) := by
  unfold eZMod
  apply eRat_eq_of_sub_int
  have hc_ne : (c : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne c
  have hcast_eq : ((((n : ZMod c).val : ℕ) : ℤ) : ZMod c) = (n : ZMod c) := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hdvd : (c : ℤ) ∣ ((((n : ZMod c).val : ℕ) : ℤ) - n) :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ c).mp hcast_eq.symm
  rcases hdvd with ⟨m, hm⟩
  refine ⟨m, ?_⟩
  have hq : (((n : ZMod c).val : ℚ) - (n : ℚ)) = (c : ℚ) * (m : ℚ) := by
    exact_mod_cast hm
  rw [← sub_div, hq, mul_div_cancel_left₀ _ hc_ne]

theorem eZMod_add {c : ℕ} [NeZero c] (z₁ z₂ : ZMod c) :
    eZMod c (z₁ + z₂) = eZMod c z₁ * eZMod c z₂ := by
  have hz₁ : z₁ = ((z₁.val : ℤ) : ZMod c) := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hz₂ : z₂ = ((z₂.val : ℤ) : ZMod c) := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  conv_lhs => rw [hz₁, hz₂, ← Int.cast_add]
  rw [eZMod_intCast]
  conv_rhs => rw [hz₁, hz₂]
  rw [eZMod_intCast, eZMod_intCast, ← eRat_add]
  congr 1
  push_cast
  ring

/-- Classical Kloosterman sum `S(m, n; c) = ∑_{x ∈ (ℤ/cℤ)ˣ} e_c(m x + n x⁻¹)`. -/
noncomputable def kloostermanSum (c : ℕ) [NeZero c] (m n : ZMod c) : ℂ :=
  ∑ x : (ZMod c)ˣ, eZMod c (m * (x : ZMod c) + n * ((x⁻¹ : (ZMod c)ˣ) : ZMod c))

/-- Symmetry `S(m, n; c) = S(n, m; c)` and unit rescaling invariance `S(u m, n; c) = S(m, u n; c)`
for `u ∈ (ℤ/cℤ)ˣ`. -/
theorem paper6_thm1_4_kloosterman_rescaling_and_symm
    {c : ℕ} [NeZero c] (m n : ZMod c) (u : (ZMod c)ˣ) :
    kloostermanSum c m n = kloostermanSum c n m ∧
    kloostermanSum c ((u : ZMod c) * m) n = kloostermanSum c m ((u : ZMod c) * n) := by
  constructor
  · unfold kloostermanSum
    refine (Equiv.sum_comp (Equiv.inv (ZMod c)ˣ)
      (fun x => eZMod c (m * (x : ZMod c) + n * ((x⁻¹ : (ZMod c)ˣ) : ZMod c)))).symm.trans ?_
    refine Finset.sum_congr rfl (fun x _ => ?_)
    dsimp only [Equiv.inv_apply]
    rw [inv_inv, add_comm]
  · unfold kloostermanSum
    refine (Equiv.sum_comp (Equiv.mulLeft u⁻¹)
      (fun x : (ZMod c)ˣ =>
        eZMod c (((u : ZMod c) * m) * (x : ZMod c) + n * ((x⁻¹ : (ZMod c)ˣ) : ZMod c)))).symm.trans ?_
    refine Finset.sum_congr rfl (fun x _ => ?_)
    change eZMod c (((u : ZMod c) * m) * ((u⁻¹ * x : (ZMod c)ˣ) : ZMod c) +
        n * (((u⁻¹ * x)⁻¹ : (ZMod c)ˣ) : ZMod c)) = _
    have h1 : ((u⁻¹ * x : (ZMod c)ˣ) : ZMod c) = ((u⁻¹ : (ZMod c)ˣ) : ZMod c) * (x : ZMod c) :=
      Units.val_mul u⁻¹ x
    have h2 : (((u⁻¹ * x)⁻¹ : (ZMod c)ˣ) : ZMod c) = ((x⁻¹ : (ZMod c)ˣ) : ZMod c) * (u : ZMod c) := by
      rw [mul_inv_rev, Units.val_mul, inv_inv]
    rw [h1, h2]
    congr 1
    have huu : (u : ZMod c) * ((u⁻¹ : (ZMod c)ˣ) : ZMod c) = 1 := Units.mul_inv u
    calc
      (u : ZMod c) * m * (((u⁻¹ : (ZMod c)ˣ) : ZMod c) * (x : ZMod c)) +
          n * (((x⁻¹ : (ZMod c)ˣ) : ZMod c) * (u : ZMod c))
        = ((u : ZMod c) * ((u⁻¹ : (ZMod c)ˣ) : ZMod c)) * (m * (x : ZMod c)) +
            ((u : ZMod c) * n) * ((x⁻¹ : (ZMod c)ˣ) : ZMod c) := by ring
      _ = m * (x : ZMod c) + ((u : ZMod c) * n) * ((x⁻¹ : (ZMod c)ˣ) : ZMod c) := by
            rw [huu, one_mul]

/-- Theorem 1.4(2c): CRT twisted multiplicativity of Kloosterman sums across coprime moduli
`gcd(c₁, c₂) = 1`: `S(M, N; c₁ c₂) = S(M c₂⁻¹, N c₂⁻¹; c₁) * S(M c₁⁻¹, N c₁⁻¹; c₂)`. -/
theorem paper6_thm1_4_kloosterman_crt_multiplicativity
    {c₁ c₂ : ℕ} [NeZero c₁] [NeZero c₂] (hcop : Nat.Coprime c₁ c₂) (M N : ℤ) :
    letI : NeZero (c₁ * c₂) := ⟨mul_ne_zero (NeZero.ne c₁) (NeZero.ne c₂)⟩
    let u₂ : (ZMod c₁)ˣ := (ZMod.unitOfCoprime c₂ hcop.symm)⁻¹
    let u₁ : (ZMod c₂)ˣ := (ZMod.unitOfCoprime c₁ hcop)⁻¹
    kloostermanSum (c₁ * c₂) (M : ZMod (c₁ * c₂)) (N : ZMod (c₁ * c₂)) =
      kloostermanSum c₁ ((M : ZMod c₁) * (u₂ : ZMod c₁)) ((N : ZMod c₁) * (u₂ : ZMod c₁)) *
      kloostermanSum c₂ ((M : ZMod c₂) * (u₁ : ZMod c₂)) ((N : ZMod c₂) * (u₁ : ZMod c₂)) := by
  letI : NeZero (c₁ * c₂) := ⟨mul_ne_zero (NeZero.ne c₁) (NeZero.ne c₂)⟩
  intro u₂ u₁
  let eRing : ZMod (c₁ * c₂) ≃+* ZMod c₁ × ZMod c₂ := ZMod.chineseRemainder hcop
  let eUnits : (ZMod (c₁ * c₂))ˣ ≃* (ZMod c₁)ˣ × (ZMod c₂)ˣ :=
    (Units.mapEquiv eRing.toMulEquiv).trans MulEquiv.prodUnits
  -- Bezout integers `a₁, a₂` with `a₁ * c₁ + a₂ * c₂ = 1`
  have hcop_int : IsCoprime (c₁ : ℤ) (c₂ : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
  rcases hcop_int with ⟨a₁, a₂, hbez⟩
  have ha₂_mod1 : (a₂ : ZMod c₁) = (u₂ : ZMod c₁) := by
    have h1 : (a₁ : ZMod c₁) * (c₁ : ZMod c₁) + (a₂ : ZMod c₁) * (c₂ : ZMod c₁) = 1 := by
      have hcast := congrArg (Int.cast : ℤ → ZMod c₁) hbez
      simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one] using hcast
    rw [ZMod.natCast_self, mul_zero, zero_add, mul_comm (a₂ : ZMod c₁)] at h1
    have hc2_unit : ((ZMod.unitOfCoprime c₂ hcop.symm : (ZMod c₁)ˣ) : ZMod c₁) = (c₂ : ZMod c₁) :=
      ZMod.coe_unitOfCoprime c₂ hcop.symm
    calc
      (a₂ : ZMod c₁)
        = (u₂ : ZMod c₁) * ((c₂ : ZMod c₁) * (a₂ : ZMod c₁)) := by
            dsimp only [u₂]
            rw [← hc2_unit, ← mul_assoc, Units.inv_mul, one_mul]
      _ = (u₂ : ZMod c₁) := by rw [h1, mul_one]
  have ha₁_mod2 : (a₁ : ZMod c₂) = (u₁ : ZMod c₂) := by
    have h1 : (a₁ : ZMod c₂) * (c₁ : ZMod c₂) + (a₂ : ZMod c₂) * (c₂ : ZMod c₂) = 1 := by
      have hcast := congrArg (Int.cast : ℤ → ZMod c₂) hbez
      simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one] using hcast
    rw [ZMod.natCast_self, mul_zero, add_zero, mul_comm (a₁ : ZMod c₂)] at h1
    have hc1_unit : ((ZMod.unitOfCoprime c₁ hcop : (ZMod c₂)ˣ) : ZMod c₂) = (c₁ : ZMod c₂) :=
      ZMod.coe_unitOfCoprime c₁ hcop
    calc
      (a₁ : ZMod c₂)
        = (u₁ : ZMod c₂) * ((c₁ : ZMod c₂) * (a₁ : ZMod c₂)) := by
            dsimp only [u₁]
            rw [← hc1_unit, ← mul_assoc, Units.inv_mul, one_mul]
      _ = (u₁ : ZMod c₂) := by rw [h1, mul_one]
  -- Additive character CRT splitting via `eRing`
  have heZMod_split : ∀ z : ZMod (c₁ * c₂),
      eZMod (c₁ * c₂) z =
        eZMod c₁ ((u₂ : ZMod c₁) * (eRing z).1) *
        eZMod c₂ ((u₁ : ZMod c₂) * (eRing z).2) := by
    intro z
    let z₁ : ZMod c₁ := (eRing z).1
    let z₂ : ZMod c₂ := (eRing z).2
    let Z : ℤ := (c₂ : ℤ) * a₂ * (z₁.val : ℤ) + (c₁ : ℤ) * a₁ * (z₂.val : ℤ)
    have hZ_eq : (Z : ZMod (c₁ * c₂)) = z := by
      apply eRing.injective
      rw [map_intCast]
      ext
      · change (Z : ZMod c₁) = z₁
        dsimp only [Z]
        push_cast
        have h1 : (c₂ : ZMod c₁) * (a₂ : ZMod c₁) = 1 := by
          have hc := congrArg (Int.cast : ℤ → ZMod c₁) hbez
          simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one,
            ZMod.natCast_self, mul_zero, zero_add] at hc
          rwa [mul_comm] at hc
        rw [ZMod.natCast_self, zero_mul, zero_mul, add_zero, h1, one_mul, ZMod.natCast_zmod_val]
      · change (Z : ZMod c₂) = z₂
        dsimp only [Z]
        push_cast
        have h2 : (c₁ : ZMod c₂) * (a₁ : ZMod c₂) = 1 := by
          have hc := congrArg (Int.cast : ℤ → ZMod c₂) hbez
          simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, Int.cast_one,
            ZMod.natCast_self, mul_zero, add_zero] at hc
          rwa [mul_comm] at hc
        rw [ZMod.natCast_self, zero_mul, zero_mul, zero_add, h2, one_mul, ZMod.natCast_zmod_val]
    conv_lhs => rw [← hZ_eq]
    rw [eZMod_intCast]
    have hc₁_q : (c₁ : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne c₁
    have hc₂_q : (c₂ : ℚ) ≠ 0 := by exact_mod_cast NeZero.ne c₂
    have hfrac :
        (Z : ℚ) / ((c₁ * c₂ : ℕ) : ℚ) =
          ((a₂ * (z₁.val : ℤ) : ℤ) : ℚ) / (c₁ : ℚ) +
          ((a₁ * (z₂.val : ℤ) : ℤ) : ℚ) / (c₂ : ℚ) := by
      dsimp only [Z]
      push_cast
      field_simp [hc₁_q, hc₂_q]
      ring
    rw [hfrac, eRat_add, ← eZMod_intCast, ← eZMod_intCast]
    push_cast
    rw [ha₂_mod1, ha₁_mod2, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
  -- Reindex `kloostermanSum (c₁ * c₂)` along `eUnits.symm`
  unfold kloostermanSum
  rw [← Equiv.sum_comp eUnits.symm.toEquiv]
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun x₁ _ => Finset.sum_congr rfl (fun x₂ _ => ?_))
  let x : (ZMod (c₁ * c₂))ˣ := eUnits.symm (x₁, x₂)
  change eZMod (c₁ * c₂) ((M : ZMod (c₁ * c₂)) * (x : ZMod (c₁ * c₂)) +
      (N : ZMod (c₁ * c₂)) * ((x⁻¹ : (ZMod (c₁ * c₂))ˣ) : ZMod (c₁ * c₂))) = _
  rw [heZMod_split]
  have hx_eUnits : eUnits x = (x₁, x₂) := eUnits.apply_symm_apply (x₁, x₂)
  have hx_inv_eUnits : eUnits x⁻¹ = (x₁⁻¹, x₂⁻¹) := by
    rw [map_inv, hx_eUnits]; rfl
  have hx_ring1 : (eRing (x : ZMod (c₁ * c₂))).1 = (x₁ : ZMod c₁) := by
    have h := congrArg (fun p : (ZMod c₁)ˣ × (ZMod c₂)ˣ => (p.1 : ZMod c₁)) hx_eUnits
    exact h
  have hx_ring2 : (eRing (x : ZMod (c₁ * c₂))).2 = (x₂ : ZMod c₂) := by
    have h := congrArg (fun p : (ZMod c₁)ˣ × (ZMod c₂)ˣ => (p.2 : ZMod c₂)) hx_eUnits
    exact h
  have hxinv_ring1 : (eRing ((x⁻¹ : (ZMod (c₁ * c₂))ˣ) : ZMod (c₁ * c₂))).1 =
      ((x₁⁻¹ : (ZMod c₁)ˣ) : ZMod c₁) := by
    have h := congrArg (fun p : (ZMod c₁)ˣ × (ZMod c₂)ˣ => (p.1 : ZMod c₁)) hx_inv_eUnits
    exact h
  have hxinv_ring2 : (eRing ((x⁻¹ : (ZMod (c₁ * c₂))ˣ) : ZMod (c₁ * c₂))).2 =
      ((x₂⁻¹ : (ZMod c₂)ˣ) : ZMod c₂) := by
    have h := congrArg (fun p : (ZMod c₁)ˣ × (ZMod c₂)ˣ => (p.2 : ZMod c₂)) hx_inv_eUnits
    exact h
  have hmap1 :
      (eRing ((M : ZMod (c₁ * c₂)) * (x : ZMod (c₁ * c₂)) +
        (N : ZMod (c₁ * c₂)) * ((x⁻¹ : (ZMod (c₁ * c₂))ˣ) : ZMod (c₁ * c₂)))).1 =
      (M : ZMod c₁) * (x₁ : ZMod c₁) + (N : ZMod c₁) * ((x₁⁻¹ : (ZMod c₁)ˣ) : ZMod c₁) := by
    simp only [map_add, map_mul, map_intCast, Prod.fst_add, Prod.fst_mul, Prod.fst_intCast,
      hx_ring1, hxinv_ring1]
  have hmap2 :
      (eRing ((M : ZMod (c₁ * c₂)) * (x : ZMod (c₁ * c₂)) +
        (N : ZMod (c₁ * c₂)) * ((x⁻¹ : (ZMod (c₁ * c₂))ˣ) : ZMod (c₁ * c₂)))).2 =
      (M : ZMod c₂) * (x₂ : ZMod c₂) + (N : ZMod c₂) * ((x₂⁻¹ : (ZMod c₂)ˣ) : ZMod c₂) := by
    simp only [map_add, map_mul, map_intCast, Prod.snd_add, Prod.snd_mul, Prod.snd_intCast,
      hx_ring2, hxinv_ring2]
  rw [hmap1, hmap2]
  congr 2 <;> ring

/-- Ring-homomorphism CRT twisted multiplicativity of Kloosterman sums for arbitrary elements
`m n : ZMod (c₁ * c₂)` across coprime moduli `gcd(c₁, c₂) = 1`. -/
theorem kloosterman_crt_castHom
    {c₁ c₂ : ℕ} [NeZero c₁] [NeZero c₂] (hcop : Nat.Coprime c₁ c₂)
    (m n : ZMod (c₁ * c₂)) :
    letI : NeZero (c₁ * c₂) := ⟨mul_ne_zero (NeZero.ne c₁) (NeZero.ne c₂)⟩
    let π₁ : ZMod (c₁ * c₂) →+* ZMod c₁ := ZMod.castHom (dvd_mul_right c₁ c₂) (ZMod c₁)
    let π₂ : ZMod (c₁ * c₂) →+* ZMod c₂ := ZMod.castHom (dvd_mul_left c₂ c₁) (ZMod c₂)
    let u₂ : (ZMod c₁)ˣ := (ZMod.unitOfCoprime c₂ hcop.symm)⁻¹
    let u₁ : (ZMod c₂)ˣ := (ZMod.unitOfCoprime c₁ hcop)⁻¹
    kloostermanSum (c₁ * c₂) m n =
      kloostermanSum c₁ (π₁ m * (u₂ : ZMod c₁)) (π₁ n * (u₂ : ZMod c₁)) *
      kloostermanSum c₂ (π₂ m * (u₁ : ZMod c₂)) (π₂ n * (u₁ : ZMod c₂)) := by
  letI : NeZero (c₁ * c₂) := ⟨mul_ne_zero (NeZero.ne c₁) (NeZero.ne c₂)⟩
  let π₁ : ZMod (c₁ * c₂) →+* ZMod c₁ := ZMod.castHom (dvd_mul_right c₁ c₂) (ZMod c₁)
  let π₂ : ZMod (c₁ * c₂) →+* ZMod c₂ := ZMod.castHom (dvd_mul_left c₂ c₁) (ZMod c₂)
  have hm : (((m.val : ℕ) : ℤ) : ZMod (c₁ * c₂)) = m := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have hn : (((n.val : ℕ) : ℤ) : ZMod (c₁ * c₂)) = n := by
    rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  have h1m : (((m.val : ℕ) : ℤ) : ZMod c₁) = π₁ m :=
    (map_intCast π₁ (m.val : ℤ)).symm.trans (congrArg π₁ hm)
  have h1n : (((n.val : ℕ) : ℤ) : ZMod c₁) = π₁ n :=
    (map_intCast π₁ (n.val : ℤ)).symm.trans (congrArg π₁ hn)
  have h2m : (((m.val : ℕ) : ℤ) : ZMod c₂) = π₂ m :=
    (map_intCast π₂ (m.val : ℤ)).symm.trans (congrArg π₂ hm)
  have h2n : (((n.val : ℕ) : ℤ) : ZMod c₂) = π₂ n :=
    (map_intCast π₂ (n.val : ℤ)).symm.trans (congrArg π₂ hn)
  simpa only [hm, hn, h1m, h1n, h2m, h2n] using
    paper6_thm1_4_kloosterman_crt_multiplicativity hcop ((m.val : ℕ) : ℤ) ((n.val : ℕ) : ℤ)

/-- Helper: under any ring homomorphism `f : R →+* S`, if `x * a = 1` in `R` and `(u : S) = f a`,
then `f x = (u⁻¹ : S)`. -/
private theorem ringHom_map_inv_of_mul_eq_one
    {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    {x a : R} (hxa : x * a = 1) (u : Sˣ) (hu : (u : S) = f a) :
    f x = ((u⁻¹ : Sˣ) : S) := by
  calc
    f x = f x * ((u : S) * ((u⁻¹ : Sˣ) : S)) := by rw [Units.mul_inv, mul_one]
    _ = (f x * f a) * ((u⁻¹ : Sˣ) : S) := by rw [hu, mul_assoc]
    _ = f (x * a) * ((u⁻¹ : Sˣ) : S) := by rw [← map_mul]
    _ = ((u⁻¹ : Sˣ) : S) := by rw [hxa, map_one, one_mul]

/-- Theorem 1.4(2d), equations `(1.12)-(1.13)`: Exact collapse of the 3-flip cyclic Kloosterman
ring `T₃` modulo `(a₄, k₂, a₃)` into the single composite-modulus Kloosterman sum
`S(2Nh, N_{Kuz} (a₁ a₂)⁻¹; a₃ a₄ k₂)` across pairwise coprime `(a₁, a₂, a₃, a₄, k₂)` with
`gcd(k₂, |a₃ - a₂|) = 1`. -/
theorem paper6_thm1_4_t3_kloosterman_unification
    {a₁ a₂ a₃ a₄ k₂ : ℕ} [NeZero a₁] [NeZero a₂] [NeZero a₃] [NeZero a₄] [NeZero k₂]
    (h13 : Nat.Coprime a₁ a₃) (h14 : Nat.Coprime a₁ a₄) (h1k : Nat.Coprime a₁ k₂)
    (h23 : Nat.Coprime a₂ a₃) (h24 : Nat.Coprime a₂ a₄) (h2k : Nat.Coprime a₂ k₂)
    (h34 : Nat.Coprime a₃ a₄) (h3k : Nat.Coprime a₃ k₂) (h4k : Nat.Coprime a₄ k₂)
    (hdiff_k : IsUnit (((a₃ : ℤ) - (a₂ : ℤ) : ℤ) : ZMod k₂))
    (twoN h b₃s b₄s : ℤ) :
    let C : ℕ := (a₄ * k₂) * a₃
    letI : NeZero C := ⟨mul_ne_zero (mul_ne_zero (NeZero.ne a₄) (NeZero.ne k₂)) (NeZero.ne a₃)⟩
    let r : ℕ := a₁ * a₂
    let hcop_rC : Nat.Coprime r C :=
      ((h14.mul_right h1k).mul_right h13).mul ((h24.mul_right h2k).mul_right h23)
    let rInvC : (ZMod C)ˣ := (ZMod.unitOfCoprime r hcop_rC)⁻¹
    let nk : ℤ := kuznetsovDualPoly b₃s b₄s (a₁ : ℤ) (a₂ : ℤ) (a₃ : ℤ) (a₄ : ℤ)
    -- Factor 1 (mod a₄): `S(2Nh, b₄^* (k₂² a₃)⁻¹; a₄)`
    let uk_a4 : (ZMod a₄)ˣ := ZMod.unitOfCoprime k₂ h4k.symm
    let ua3_a4 : (ZMod a₄)ˣ := ZMod.unitOfCoprime a₃ h34
    let S₁ : ℂ := kloostermanSum a₄ ((twoN * h : ℤ) : ZMod a₄)
      ((b₄s : ZMod a₄) * (((uk_a4 * uk_a4 * ua3_a4)⁻¹ : (ZMod a₄)ˣ) : ZMod a₄))
    -- Factor 2 (mod k₂): `S(A_{k₂}(b₃^*), B_{k₂}; k₂)`
    let ua1_k : (ZMod k₂)ˣ := ZMod.unitOfCoprime a₁ h1k
    let ua2_k : (ZMod k₂)ˣ := ZMod.unitOfCoprime a₂ h2k
    let ua3_k : (ZMod k₂)ˣ := ZMod.unitOfCoprime a₃ h3k
    let ua4_k : (ZMod k₂)ˣ := ZMod.unitOfCoprime a₄ h4k
    let udiff_k : (ZMod k₂)ˣ := hdiff_k.unit
    let Ak2 : ZMod k₂ :=
      (b₄s : ZMod k₂) * (a₂ : ZMod k₂) * ((a₄ : ZMod k₂) - (a₁ : ZMod k₂)) *
        (((ua1_k * ua4_k * udiff_k)⁻¹ : (ZMod k₂)ˣ) : ZMod k₂) -
      (b₃s : ZMod k₂) * (((ua3_k⁻¹ : (ZMod k₂)ˣ) : ZMod k₂))
    let Bk2 : ZMod k₂ :=
      - ((twoN : ZMod k₂) * ((a₃ : ZMod k₂) - (a₂ : ZMod k₂)) * (h : ZMod k₂) *
        (((ua2_k * ua3_k * ua4_k)⁻¹ : (ZMod k₂)ˣ) : ZMod k₂))
    let S₂ : ℂ := kloostermanSum k₂ Ak2 Bk2
    -- Factor 3 (mod a₃): `S(-b₃^*, 2Nh (k₂² a₄)⁻¹; a₃)`
    let uk_a3 : (ZMod a₃)ˣ := ZMod.unitOfCoprime k₂ h3k.symm
    let ua4_a3 : (ZMod a₃)ˣ := ZMod.unitOfCoprime a₄ h34.symm
    let S₃ : ℂ := kloostermanSum a₃ ((- b₃s : ℤ) : ZMod a₃)
      (((twoN * h : ℤ) : ZMod a₃) * (((uk_a3 * uk_a3 * ua4_a3)⁻¹ : (ZMod a₃)ˣ) : ZMod a₃))
    kloostermanSum C ((twoN * h : ℤ) : ZMod C) ((nk : ZMod C) * (rInvC : ZMod C)) =
      S₁ * S₂ * S₃ := by
  intro C r hcop_rC rInvC nk uk_a4 ua3_a4 S₁ ua1_k ua2_k ua3_k ua4_k udiff_k Ak2 Bk2 S₂
    uk_a3 ua4_a3 S₃
  letI : NeZero (a₄ * k₂) := ⟨mul_ne_zero (NeZero.ne a₄) (NeZero.ne k₂)⟩
  have hcop_4k_3 : Nat.Coprime (a₄ * k₂) a₃ := h34.symm.mul h3k.symm
  have hrInv_mul : ((rInvC : ZMod C)) * (r : ZMod C) = 1 := by
    dsimp only [rInvC]
    rw [← ZMod.coe_unitOfCoprime r hcop_rC, Units.inv_mul]
  -- Apply CRT twice: first across `C = (a₄ * k₂) * a₃`, then across `a₄ * k₂`
  let π₁ : ZMod C →+* ZMod (a₄ * k₂) := ZMod.castHom (dvd_mul_right (a₄ * k₂) a₃) (ZMod (a₄ * k₂))
  let π₂ : ZMod C →+* ZMod a₃ := ZMod.castHom (dvd_mul_left a₃ (a₄ * k₂)) (ZMod a₃)
  let ρ₁ : ZMod (a₄ * k₂) →+* ZMod a₄ := ZMod.castHom (dvd_mul_right a₄ k₂) (ZMod a₄)
  let ρ₂ : ZMod (a₄ * k₂) →+* ZMod k₂ := ZMod.castHom (dvd_mul_left k₂ a₄) (ZMod k₂)
  let u3_4k : (ZMod (a₄ * k₂))ˣ := (ZMod.unitOfCoprime a₃ hcop_4k_3.symm)⁻¹
  let u4k_3 : (ZMod a₃)ˣ := (ZMod.unitOfCoprime (a₄ * k₂) hcop_4k_3)⁻¹
  let uk_4 : (ZMod a₄)ˣ := (ZMod.unitOfCoprime k₂ h4k.symm)⁻¹
  let u4_k : (ZMod k₂)ˣ := (ZMod.unitOfCoprime a₄ h4k)⁻¹
  have hstep1 := kloosterman_crt_castHom hcop_4k_3
    ((twoN * h : ℤ) : ZMod C) ((nk : ZMod C) * (rInvC : ZMod C))
  have hstep2 := kloosterman_crt_castHom h4k
    (π₁ ((twoN * h : ℤ) : ZMod C) * (u3_4k : ZMod (a₄ * k₂)))
    (π₁ ((nk : ZMod C) * (rInvC : ZMod C)) * (u3_4k : ZMod (a₄ * k₂)))
  change kloostermanSum ((a₄ * k₂) * a₃) _ _ = _
  rw [hstep1, hstep2]
  -- Now prove each of the 3 local factors equals `S₁`, `S₂`, `S₃` respectively
  congr 1
  · congr 1
    -- Factor 1 (mod a₄)
    · have hu3_mul : (u3_4k : ZMod (a₄ * k₂)) * (a₃ : ZMod (a₄ * k₂)) = 1 := by
        dsimp only [u3_4k]
        rw [← ZMod.coe_unitOfCoprime a₃ hcop_4k_3.symm, Units.inv_mul]
      have hρ₁_u3 : ρ₁ (u3_4k : ZMod (a₄ * k₂)) = ((ua3_a4⁻¹ : (ZMod a₄)ˣ) : ZMod a₄) :=
        ringHom_map_inv_of_mul_eq_one ρ₁ hu3_mul ua3_a4
          (by dsimp only [ua3_a4]; rw [ZMod.coe_unitOfCoprime, map_natCast])
      let ua1_a4 : (ZMod a₄)ˣ := ZMod.unitOfCoprime a₁ h14
      let ua2_a4 : (ZMod a₄)ˣ := ZMod.unitOfCoprime a₂ h24
      have hρ₁_rInv : (ρ₁.comp π₁) (rInvC : ZMod C) =
          (((ua1_a4 * ua2_a4)⁻¹ : (ZMod a₄)ˣ) : ZMod a₄) :=
        ringHom_map_inv_of_mul_eq_one (ρ₁.comp π₁) hrInv_mul (ua1_a4 * ua2_a4) (by
          dsimp only [ua1_a4, ua2_a4, r]
          rw [Units.val_mul, ZMod.coe_unitOfCoprime, ZMod.coe_unitOfCoprime,
            map_natCast, Nat.cast_mul])
      have huk_eq : uk_4 = uk_a4⁻¹ := rfl
      have harg1 :
          ρ₁ (π₁ ((twoN * h : ℤ) : ZMod C) * (u3_4k : ZMod (a₄ * k₂))) * (uk_4 : ZMod a₄) =
            (((ua3_a4 * uk_a4)⁻¹ : (ZMod a₄)ˣ) : ZMod a₄) * ((twoN * h : ℤ) : ZMod a₄) := by
        rw [map_mul, map_intCast, map_intCast, hρ₁_u3, huk_eq, mul_inv_rev, Units.val_mul]
        ring
      have hnk_a4 : (nk : ZMod a₄) =
          ((ua1_a4 * ua2_a4 : (ZMod a₄)ˣ) : ZMod a₄) * (ua3_a4 : ZMod a₄) * (b₄s : ZMod a₄) := by
        dsimp only [nk, kuznetsovDualPoly, ua1_a4, ua2_a4, ua3_a4]
        rw [Units.val_mul, ZMod.coe_unitOfCoprime, ZMod.coe_unitOfCoprime, ZMod.coe_unitOfCoprime]
        push_cast
        rw [ZMod.natCast_self]
        ring
      have harg2 :
          ρ₁ (π₁ ((nk : ZMod C) * (rInvC : ZMod C)) * (u3_4k : ZMod (a₄ * k₂))) *
              (uk_4 : ZMod a₄) =
            (b₄s : ZMod a₄) * ((uk_a4⁻¹ : (ZMod a₄)ˣ) : ZMod a₄) := by
        rw [map_mul, map_mul, map_mul, map_intCast, map_intCast, hρ₁_u3, huk_eq]
        change (nk : ZMod a₄) * ((ρ₁.comp π₁) (rInvC : ZMod C)) *
            ((ua3_a4⁻¹ : (ZMod a₄)ˣ) : ZMod a₄) * ((uk_a4⁻¹ : (ZMod a₄)ˣ) : ZMod a₄) = _
        rw [hρ₁_rInv, hnk_a4]
        have h12 : ((ua1_a4 * ua2_a4 : (ZMod a₄)ˣ) : ZMod a₄) *
            (((ua1_a4 * ua2_a4)⁻¹ : (ZMod a₄)ˣ) : ZMod a₄) = 1 := Units.mul_inv _
        have h3 : (ua3_a4 : ZMod a₄) * ((ua3_a4⁻¹ : (ZMod a₄)ˣ) : ZMod a₄) = 1 :=
          Units.mul_inv _
        calc
          ((ua1_a4 * ua2_a4 : (ZMod a₄)ˣ) : ZMod a₄) * (ua3_a4 : ZMod a₄) * (b₄s : ZMod a₄) *
              (((ua1_a4 * ua2_a4)⁻¹ : (ZMod a₄)ˣ) : ZMod a₄) *
              ((ua3_a4⁻¹ : (ZMod a₄)ˣ) : ZMod a₄) * ((uk_a4⁻¹ : (ZMod a₄)ˣ) : ZMod a₄)
            = (((ua1_a4 * ua2_a4 : (ZMod a₄)ˣ) : ZMod a₄) *
                (((ua1_a4 * ua2_a4)⁻¹ : (ZMod a₄)ˣ) : ZMod a₄)) *
              ((ua3_a4 : ZMod a₄) * ((ua3_a4⁻¹ : (ZMod a₄)ˣ) : ZMod a₄)) *
              ((b₄s : ZMod a₄) * ((uk_a4⁻¹ : (ZMod a₄)ˣ) : ZMod a₄)) := by ring
          _ = (b₄s : ZMod a₄) * ((uk_a4⁻¹ : (ZMod a₄)ˣ) : ZMod a₄) := by
                rw [h12, h3, one_mul, one_mul]
      rw [harg1, harg2,
        (paper6_thm1_4_kloosterman_rescaling_and_symm
          ((twoN * h : ℤ) : ZMod a₄)
          ((b₄s : ZMod a₄) * ((uk_a4⁻¹ : (ZMod a₄)ˣ) : ZMod a₄))
          ((ua3_a4 * uk_a4)⁻¹)).2]
      dsimp only [S₁]
      congr 1
      simp only [mul_inv_rev, Units.val_mul]
      ring
    -- Factor 2 (mod k₂)
    · have hu3_mul : (u3_4k : ZMod (a₄ * k₂)) * (a₃ : ZMod (a₄ * k₂)) = 1 := by
        dsimp only [u3_4k]
        rw [← ZMod.coe_unitOfCoprime a₃ hcop_4k_3.symm, Units.inv_mul]
      have hρ₂_u3 : ρ₂ (u3_4k : ZMod (a₄ * k₂)) = ((ua3_k⁻¹ : (ZMod k₂)ˣ) : ZMod k₂) :=
        ringHom_map_inv_of_mul_eq_one ρ₂ hu3_mul ua3_k
          (by dsimp only [ua3_k]; rw [ZMod.coe_unitOfCoprime, map_natCast])
      have hρ₂_rInv : (ρ₂.comp π₁) (rInvC : ZMod C) =
          (((ua1_k * ua2_k)⁻¹ : (ZMod k₂)ˣ) : ZMod k₂) :=
        ringHom_map_inv_of_mul_eq_one (ρ₂.comp π₁) hrInv_mul (ua1_k * ua2_k) (by
          dsimp only [ua1_k, ua2_k, r]
          rw [Units.val_mul, ZMod.coe_unitOfCoprime, ZMod.coe_unitOfCoprime,
            map_natCast, Nat.cast_mul])
      have hu4_eq : u4_k = ua4_k⁻¹ := rfl
      let v : (ZMod k₂)ˣ := - (udiff_k * ua2_k⁻¹)
      have hudiff_val : (udiff_k : ZMod k₂) = (a₃ : ZMod k₂) - (a₂ : ZMod k₂) := by
        have hv : (udiff_k : ZMod k₂) = (((a₃ : ℤ) - (a₂ : ℤ) : ℤ) : ZMod k₂) :=
          IsUnit.unit_spec hdiff_k
        rw [hv]; push_cast; rfl
      have hua1_val : (ua1_k : ZMod k₂) = (a₁ : ZMod k₂) := ZMod.coe_unitOfCoprime a₁ h1k
      have hua2_val : (ua2_k : ZMod k₂) = (a₂ : ZMod k₂) := ZMod.coe_unitOfCoprime a₂ h2k
      have hua3_val : (ua3_k : ZMod k₂) = (a₃ : ZMod k₂) := ZMod.coe_unitOfCoprime a₃ h3k
      have hua4_val : (ua4_k : ZMod k₂) = (a₄ : ZMod k₂) := ZMod.coe_unitOfCoprime a₄ h4k
      have harg1 :
          ρ₂ (π₁ ((twoN * h : ℤ) : ZMod C) * (u3_4k : ZMod (a₄ * k₂))) * (u4_k : ZMod k₂) =
            (twoN : ZMod k₂) * (h : ZMod k₂) *
              ((ua3_k⁻¹ : (ZMod k₂)ˣ) : ZMod k₂) * ((ua4_k⁻¹ : (ZMod k₂)ˣ) : ZMod k₂) := by
        rw [map_mul, map_intCast, map_intCast, Int.cast_mul, hρ₂_u3, hu4_eq]
      have harg2 :
          ρ₂ (π₁ ((nk : ZMod C) * (rInvC : ZMod C)) * (u3_4k : ZMod (a₄ * k₂))) *
              (u4_k : ZMod k₂) =
            (v : ZMod k₂) * Ak2 := by
        rw [map_mul, map_mul, map_mul, map_intCast, map_intCast, hρ₂_u3, hu4_eq]
        change (nk : ZMod k₂) * ((ρ₂.comp π₁) (rInvC : ZMod C)) *
            ((ua3_k⁻¹ : (ZMod k₂)ˣ) : ZMod k₂) * ((ua4_k⁻¹ : (ZMod k₂)ˣ) : ZMod k₂) = _
        rw [hρ₂_rInv]
        dsimp only [v, Ak2, nk, kuznetsovDualPoly]
        simp only [Units.val_neg, Units.val_mul, mul_inv_rev]
        rw [hudiff_val]
        push_cast
        have h1 : (a₁ : ZMod k₂) * ((ua1_k⁻¹ : (ZMod k₂)ˣ) : ZMod k₂) = 1 := by
          rw [← hua1_val, Units.mul_inv]
        have h2 : (a₂ : ZMod k₂) * ((ua2_k⁻¹ : (ZMod k₂)ˣ) : ZMod k₂) = 1 := by
          rw [← hua2_val, Units.mul_inv]
        have h3 : (a₃ : ZMod k₂) * ((ua3_k⁻¹ : (ZMod k₂)ˣ) : ZMod k₂) = 1 := by
          rw [← hua3_val, Units.mul_inv]
        have h4 : (a₄ : ZMod k₂) * ((ua4_k⁻¹ : (ZMod k₂)ˣ) : ZMod k₂) = 1 := by
          rw [← hua4_val, Units.mul_inv]
        have hd : ((a₃ : ZMod k₂) - (a₂ : ZMod k₂)) *
            ((udiff_k⁻¹ : (ZMod k₂)ˣ) : ZMod k₂) = 1 := by
          rw [← hudiff_val, Units.mul_inv]
        linear_combination
          ((b₄s : ZMod k₂) * (a₂ : ZMod k₂) * ((a₁ : ZMod k₂) - (a₄ : ZMod k₂)) *
              ((ua1_k⁻¹ : (ZMod k₂)ˣ) : ZMod k₂) * ((ua2_k⁻¹ : (ZMod k₂)ˣ) : ZMod k₂) *
              ((ua4_k⁻¹ : (ZMod k₂)ˣ) : ZMod k₂)) * h3 +
          ((b₃s : ZMod k₂) * ((a₃ : ZMod k₂) - (a₂ : ZMod k₂)) * (a₄ : ZMod k₂) *
              ((ua2_k⁻¹ : (ZMod k₂)ˣ) : ZMod k₂) * ((ua3_k⁻¹ : (ZMod k₂)ˣ) : ZMod k₂) *
              ((ua4_k⁻¹ : (ZMod k₂)ˣ) : ZMod k₂)) * h1 +
          ((b₃s : ZMod k₂) * ((a₃ : ZMod k₂) - (a₂ : ZMod k₂)) *
              ((ua2_k⁻¹ : (ZMod k₂)ˣ) : ZMod k₂) * ((ua3_k⁻¹ : (ZMod k₂)ˣ) : ZMod k₂)) * h4 +
          ((b₄s : ZMod k₂) * ((a₃ : ZMod k₂) - (a₂ : ZMod k₂)) *
              ((a₄ : ZMod k₂) - (a₁ : ZMod k₂)) *
              ((udiff_k⁻¹ : (ZMod k₂)ˣ) : ZMod k₂) * ((ua4_k⁻¹ : (ZMod k₂)ˣ) : ZMod k₂) *
              ((ua1_k⁻¹ : (ZMod k₂)ˣ) : ZMod k₂) +
            (b₄s : ZMod k₂) * ((a₁ : ZMod k₂) - (a₄ : ZMod k₂)) *
              ((ua1_k⁻¹ : (ZMod k₂)ˣ) : ZMod k₂) * ((ua4_k⁻¹ : (ZMod k₂)ˣ) : ZMod k₂)) * h2 +
          ((b₄s : ZMod k₂) * ((a₄ : ZMod k₂) - (a₁ : ZMod k₂)) *
              ((ua4_k⁻¹ : (ZMod k₂)ˣ) : ZMod k₂) * ((ua1_k⁻¹ : (ZMod k₂)ˣ) : ZMod k₂)) * hd
      rw [harg1, harg2]
      rw [(paper6_thm1_4_kloosterman_rescaling_and_symm _ ((v : ZMod k₂) * Ak2) 1).1]
      rw [(paper6_thm1_4_kloosterman_rescaling_and_symm Ak2 _ v).2]
      dsimp only [S₂, Bk2, v]
      congr 1
      simp only [Units.val_neg, Units.val_mul, mul_inv_rev, hudiff_val]
      ring
  -- Factor 3 (mod a₃)
  · let ua1_a3 : (ZMod a₃)ˣ := ZMod.unitOfCoprime a₁ h13
    let ua2_a3 : (ZMod a₃)ˣ := ZMod.unitOfCoprime a₂ h23
    have hπ₂_rInv : π₂ (rInvC : ZMod C) =
        (((ua1_a3 * ua2_a3)⁻¹ : (ZMod a₃)ˣ) : ZMod a₃) :=
      ringHom_map_inv_of_mul_eq_one π₂ hrInv_mul (ua1_a3 * ua2_a3) (by
        dsimp only [ua1_a3, ua2_a3, r]
        rw [Units.val_mul, ZMod.coe_unitOfCoprime, ZMod.coe_unitOfCoprime,
          map_natCast, Nat.cast_mul])
    have hu4k_3_val : (u4k_3 : ZMod a₃) = (((ua4_a3 * uk_a3)⁻¹ : (ZMod a₃)ˣ) : ZMod a₃) := by
      have hm : (u4k_3 : ZMod a₃) * ((a₄ * k₂ : ℕ) : ZMod a₃) = 1 := by
        dsimp only [u4k_3]
        rw [← ZMod.coe_unitOfCoprime (a₄ * k₂) hcop_4k_3, Units.inv_mul]
      exact ringHom_map_inv_of_mul_eq_one (RingHom.id (ZMod a₃)) hm (ua4_a3 * uk_a3) (by
        dsimp only [ua4_a3, uk_a3, RingHom.id_apply]
        rw [Units.val_mul, ZMod.coe_unitOfCoprime, ZMod.coe_unitOfCoprime, Nat.cast_mul])
    have hnk_a3 : (nk : ZMod a₃) =
        - (((ua1_a3 * ua2_a3 : (ZMod a₃)ˣ) : ZMod a₃) * (ua4_a3 : ZMod a₃) * (b₃s : ZMod a₃)) := by
      dsimp only [nk, kuznetsovDualPoly, ua1_a3, ua2_a3, ua4_a3]
      rw [Units.val_mul, ZMod.coe_unitOfCoprime, ZMod.coe_unitOfCoprime, ZMod.coe_unitOfCoprime]
      push_cast
      rw [ZMod.natCast_self]
      ring
    have harg1 :
        π₂ ((twoN * h : ℤ) : ZMod C) * (u4k_3 : ZMod a₃) =
          ((twoN * h : ℤ) : ZMod a₃) * (((ua4_a3 * uk_a3)⁻¹ : (ZMod a₃)ˣ) : ZMod a₃) := by
      rw [map_intCast, hu4k_3_val]
    have harg2 :
        π₂ ((nk : ZMod C) * (rInvC : ZMod C)) * (u4k_3 : ZMod a₃) =
          ((uk_a3⁻¹ : (ZMod a₃)ˣ) : ZMod a₃) * ((- b₃s : ℤ) : ZMod a₃) := by
      rw [map_mul, map_intCast, hπ₂_rInv, hnk_a3, hu4k_3_val]
      simp only [mul_inv_rev, Units.val_mul, Int.cast_neg]
      have h12 : ((ua1_a3 : ZMod a₃) * (ua2_a3 : ZMod a₃)) *
          (((ua2_a3⁻¹ : (ZMod a₃)ˣ) : ZMod a₃) * ((ua1_a3⁻¹ : (ZMod a₃)ˣ) : ZMod a₃)) = 1 := by
        have h := Units.mul_inv (ua1_a3 * ua2_a3)
        simpa only [mul_inv_rev, Units.val_mul] using h
      have h4 : (ua4_a3 : ZMod a₃) * ((ua4_a3⁻¹ : (ZMod a₃)ˣ) : ZMod a₃) = 1 := Units.mul_inv _
      linear_combination
        (- ((ua4_a3 : ZMod a₃) * (b₃s : ZMod a₃) * ((uk_a3⁻¹ : (ZMod a₃)ˣ) : ZMod a₃) *
            ((ua4_a3⁻¹ : (ZMod a₃)ˣ) : ZMod a₃))) * h12 +
        (- ((b₃s : ZMod a₃) * ((uk_a3⁻¹ : (ZMod a₃)ˣ) : ZMod a₃))) * h4
    rw [harg1, harg2]
    rw [(paper6_thm1_4_kloosterman_rescaling_and_symm _ _ 1).1]
    rw [(paper6_thm1_4_kloosterman_rescaling_and_symm ((- b₃s : ℤ) : ZMod a₃) _ uk_a3⁻¹).2]
    dsimp only [S₃]
    congr 1
    simp only [mul_inv_rev, Units.val_mul]
    ring

/-- Theorem 1.4(2e): Double-coset matrix multiplication `γ * W_r^{(D₄)}` and exact right-hand
cusp translation phase identity `(s * γ₀ * y + δ * w₀) * (r * A) ≡ 1 (mod s * c)` for any
`γ = [[α, β], [r s γ₀, δ]] ∈ Γ₀(r s)` with `c = r γ₀ + δ`, `A = α + β s`, and `r w₀ - s y = 1`. -/
theorem paper6_thm1_4_double_coset_right_phase
    (α β r s γ₀ δ y w₀ : ℤ)
    (hdet : α * δ - β * (r * s * γ₀) = 1)
    (hbez : r * w₀ - s * y = 1) :
    let c : ℤ := r * γ₀ + δ
    let A : ℤ := α + β * s
    (α * c - r * A * γ₀ = 1) ∧
    (δ * A ≡ 1 [ZMOD (s * c)]) ∧
    ((s * γ₀ * y + δ * w₀) * (r * A) ≡ 1 [ZMOD (s * c)]) ∧
    (0 < (r : ℝ) →
      mat2x2 (α : ℝ) (β : ℝ) ((r * s * γ₀ : ℤ) : ℝ) (δ : ℝ) *
          atkinLehnerMatrix (r : ℝ) (s : ℝ) (y : ℝ) (w₀ : ℝ) =
        mat2x2 (((A : ℤ) : ℝ) * Real.sqrt (r : ℝ))
          (((α * y + β * r * w₀ : ℤ) : ℝ) / Real.sqrt (r : ℝ))
          (((s * c : ℤ) : ℝ) * Real.sqrt (r : ℝ))
          (((r * s * γ₀ * y + δ * r * w₀ : ℤ) : ℝ) / Real.sqrt (r : ℝ))) := by
  intro c A
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp only [c, A]
    linear_combination hdet
  · rw [Int.modEq_iff_dvd]
    refine ⟨- β, ?_⟩
    dsimp only [c, A]
    linear_combination - hdet
  · rw [Int.modEq_iff_dvd]
    refine ⟨- (y * A + β), ?_⟩
    dsimp only [c, A]
    linear_combination - δ * (α + β * s) * hbez - hdet
  · intro hr
    have hsr : Real.sqrt (r : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hr).ne'
    have hsq : Real.sqrt (r : ℝ) * Real.sqrt (r : ℝ) = (r : ℝ) := Real.mul_self_sqrt hr.le
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
        atkinLehnerMatrix, mat2x2, Matrix.of_apply, ↓reduceIte, Fin.one_eq_zero_iff,
        OfNat.one_ne_ofNat, A, c]
    · push_cast; ring
    · push_cast
      field_simp [hsr]
      linear_combination ((β : ℝ) * (w₀ : ℝ)) * hsq
    · push_cast; ring
    · push_cast
      field_simp [hsr]
      linear_combination ((δ : ℝ) * (w₀ : ℝ)) * hsq

/-- Theorem 1.4(2f): Universal Bessel argument scale equilibrium across 100 percent of the
Harman square: `((1 + 2 α₁) + (1 + 4 α₁ - 2 α₂)) / 2 - (1 + 3 α₁ - α₂) = 0`, so
`√(X^{1+2α₁} * X^{1+4α₁-2α₂}) / X^{1+3α₁-α₂} = 1` for every `X > 0`. -/
theorem paper6_thm1_4_bessel_exponent_equilibrium
    (α₁ α₂ X : ℝ) (hX : 0 < X) :
    ((1 : ℝ) / 2) * ((1 + 2 * α₁) + (1 + 4 * α₁ - 2 * α₂)) - (1 + 3 * α₁ - α₂) = 0 ∧
    Real.sqrt (X ^ (1 + 2 * α₁) * X ^ (1 + 4 * α₁ - 2 * α₂)) / X ^ (1 + 3 * α₁ - α₂) = 1 := by
  constructor
  · ring
  · have hpos : 0 < X ^ (1 + 3 * α₁ - α₂) := Real.rpow_pos_of_pos hX _
    have hprod :
        X ^ (1 + 2 * α₁) * X ^ (1 + 4 * α₁ - 2 * α₂) =
          X ^ (1 + 3 * α₁ - α₂) * X ^ (1 + 3 * α₁ - α₂) := by
      rw [← Real.rpow_add hX, ← Real.rpow_add hX]
      congr 1
      ring
    rw [hprod, Real.sqrt_mul_self hpos.le, div_self hpos.ne']

/-
================================================================================
Section 2.3: Theorem 1.4(3) -- 16-Dimensional Oldspace Gram-Schmidt Reproducing
Kernel and Unconditional ZFC Oldform Clearance Across H
================================================================================
-/

/-- Local `2 × 2` oldform inner-product Gram matrix `G_p = [[1, α_p], [α_p, 1]]` on
`(f(z), f(p z))`. -/
def localOldGram (α : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  mat2x2 1 α α 1

/-- Local `2 × 2` oldform inverse Gram matrix
`G_p⁻¹ = (1 - α_p²)⁻¹ [[1, -α_p], [-α_p, 1]]`. -/
noncomputable def localOldGramInv (α : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  mat2x2 ((1 - α ^ 2)⁻¹) (- α / (1 - α ^ 2)) (- α / (1 - α ^ 2)) ((1 - α ^ 2)⁻¹)

/-- Theorem 1.4(3a): Exact `2 × 2` local oldform Gram matrix inversion and reproducing entries
`(G_p⁻¹)_{0,0} = (1 - α_p²)⁻¹` (`p ∣ s/d_s`) and `(G_p⁻¹)_{0,1} = -α_p / (1 - α_p²)`
(`p ∣ r/d_r`) whenever `|α_p| < 1`. -/
theorem paper6_thm1_4_local_old_gram_inverse
    {α : ℝ} (hα : |α| < 1) :
    0 < 1 - α ^ 2 ∧
    localOldGram α * localOldGramInv α = 1 ∧
    localOldGramInv α * localOldGram α = 1 ∧
    localOldGramInv α 0 0 = (1 - α ^ 2)⁻¹ ∧
    localOldGramInv α 0 1 = - α / (1 - α ^ 2) := by
  have hsq : α ^ 2 < 1 := by
    rw [sq_lt_one_iff_abs_lt_one]
    exact hα
  have hpos : 0 < 1 - α ^ 2 := sub_pos.mpr hsq
  have hne : 1 - α ^ 2 ≠ 0 := hpos.ne'
  refine ⟨hpos, ?_, ?_, rfl, rfl⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
        localOldGram, localOldGramInv, mat2x2, Matrix.of_apply, Matrix.one_apply, ↓reduceIte,
        Fin.one_eq_zero_iff, OfNat.one_ne_ofNat] <;>
      field_simp [hne] <;>
      ring
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue,
        localOldGram, localOldGramInv, mat2x2, Matrix.of_apply, Matrix.one_apply, ↓reduceIte,
        Fin.one_eq_zero_iff, OfNat.one_ne_ofNat] <;>
      field_simp [hne] <;>
      ring

/-- Theorem 1.4(3b): Exact Atkin-Lehner oldform cusp intertwining matrix identity
`(W_{d_r}^{(d)})⁻¹ * [[r̃, 0], [0, 1]] * W_r^{(D₄)} = [[√r̃, 0], [0, √r̃]]`
for `r = d_r * r̃`, `s = d_s * s̃`, `r w₀ - s y = 1`. -/
theorem paper6_thm1_4_atkin_lehner_oldform_intertwining
    {dr rt ds st y w₀ : ℝ} (hdr : 0 < dr) (hrt : 0 < rt)
    (hbez : (dr * rt) * w₀ - (ds * st) * y = 1) :
    let Wdr : Matrix (Fin 2) (Fin 2) ℝ :=
      mat2x2 (Real.sqrt dr * rt) (y / Real.sqrt dr)
        (Real.sqrt dr * ds * st) (Real.sqrt dr * w₀)
    let WdrInv : Matrix (Fin 2) (Fin 2) ℝ :=
      mat2x2 (Real.sqrt dr * w₀) (- y / Real.sqrt dr)
        (- Real.sqrt dr * ds * st) (Real.sqrt dr * rt)
    let Wr : Matrix (Fin 2) (Fin 2) ℝ :=
      atkinLehnerMatrix (dr * rt) (ds * st) y w₀
    WdrInv * Wdr = 1 ∧
    WdrInv * mat2x2 rt 0 0 1 * Wr = mat2x2 (Real.sqrt rt) 0 0 (Real.sqrt rt) := by
  intro Wdr WdrInv Wr
  have hsdr : Real.sqrt dr ≠ 0 := (Real.sqrt_pos.mpr hdr).ne'
  have hsrt : Real.sqrt rt ≠ 0 := (Real.sqrt_pos.mpr hrt).ne'
  have hsq_dr : Real.sqrt dr * Real.sqrt dr = dr := Real.mul_self_sqrt hdr.le
  have hsq_rt : Real.sqrt rt * Real.sqrt rt = rt := Real.mul_self_sqrt hrt.le
  have hsqrt_mul : Real.sqrt (dr * rt) = Real.sqrt dr * Real.sqrt rt :=
    Real.sqrt_mul hdr.le rt
  have hWdrInv_Wdr : WdrInv * Wdr = 1 := by
    dsimp only [Wdr, WdrInv]
    rw [mat2x2_mul, ← mat2x2_one]
    have h00 :
        Real.sqrt dr * w₀ * (Real.sqrt dr * rt) + (-y / Real.sqrt dr) * (Real.sqrt dr * ds * st) =
          1 := by
      calc
        Real.sqrt dr * w₀ * (Real.sqrt dr * rt) + (-y / Real.sqrt dr) * (Real.sqrt dr * ds * st)
          = (Real.sqrt dr * Real.sqrt dr) * rt * w₀ -
              ds * st * y * (Real.sqrt dr / Real.sqrt dr) := by ring
        _ = dr * rt * w₀ - ds * st * y * 1 := by rw [hsq_dr, div_self hsdr]
        _ = 1 := by linarith
    have h01 :
        Real.sqrt dr * w₀ * (y / Real.sqrt dr) + (-y / Real.sqrt dr) * (Real.sqrt dr * w₀) = 0 := by
      ring
    have h10 :
        (-Real.sqrt dr * ds * st) * (Real.sqrt dr * rt) +
          Real.sqrt dr * rt * (Real.sqrt dr * ds * st) = 0 := by
      ring
    have h11 :
        (-Real.sqrt dr * ds * st) * (y / Real.sqrt dr) + Real.sqrt dr * rt * (Real.sqrt dr * w₀) =
          1 := by
      calc
        (-Real.sqrt dr * ds * st) * (y / Real.sqrt dr) + Real.sqrt dr * rt * (Real.sqrt dr * w₀)
          = (Real.sqrt dr * Real.sqrt dr) * rt * w₀ -
              ds * st * y * (Real.sqrt dr / Real.sqrt dr) := by ring
        _ = dr * rt * w₀ - ds * st * y * 1 := by rw [hsq_dr, div_self hsdr]
        _ = 1 := by linarith
    rw [h00, h01, h10, h11]
  refine ⟨hWdrInv_Wdr, ?_⟩
  have hscale : mat2x2 rt 0 0 1 * Wr = Real.sqrt rt • Wdr := by
    dsimp only [Wdr, Wr, atkinLehnerMatrix]
    rw [mat2x2_mul, smul_mat2x2, hsqrt_mul]
    have hs00 : rt * (Real.sqrt dr * Real.sqrt rt) + 0 * (ds * st * (Real.sqrt dr * Real.sqrt rt)) =
        Real.sqrt rt * (Real.sqrt dr * rt) := by ring
    have hs01 : rt * (y / (Real.sqrt dr * Real.sqrt rt)) +
        0 * (w₀ * (Real.sqrt dr * Real.sqrt rt)) =
        Real.sqrt rt * (y / Real.sqrt dr) := by
      field_simp [hsdr, hsrt]
      linear_combination (y * Real.sqrt dr) * hsq_rt.symm
    have hs10 : 0 * (Real.sqrt dr * Real.sqrt rt) + 1 * (ds * st * (Real.sqrt dr * Real.sqrt rt)) =
        Real.sqrt rt * (Real.sqrt dr * ds * st) := by ring
    have hs11 : 0 * (y / (Real.sqrt dr * Real.sqrt rt)) +
        1 * (w₀ * (Real.sqrt dr * Real.sqrt rt)) =
        Real.sqrt rt * (Real.sqrt dr * w₀) := by ring
    rw [hs00, hs01, hs10, hs11]
  rw [Matrix.mul_assoc, hscale, Matrix.mul_smul, hWdrInv_Wdr, ← mat2x2_one, smul_mat2x2,
    mul_one, mul_zero]

/-- Tensor-product `2^k × 2^k` oldspace Gram matrix `G = ⨂_{i=1}^k [[1, α_i], [α_i, 1]]` on
divisor bitmasks `Fin k → Fin 2` (16-dimensional at `k = 4 - ω(1) = 4`). -/
def hypercubeOldGram (k : ℕ) (α : Fin k → ℝ) :
    Matrix (Fin k → Fin 2) (Fin k → Fin 2) ℝ :=
  fun u v => ∏ i : Fin k, localOldGram (α i) (u i) (v i)

/-- Tensor-product `2^k × 2^k` oldspace inverse Gram matrix `G⁻¹ = ⨂_{i=1}^k G_{p_i}⁻¹`. -/
noncomputable def hypercubeOldGramInv (k : ℕ) (α : Fin k → ℝ) :
    Matrix (Fin k → Fin 2) (Fin k → Fin 2) ℝ :=
  fun u v => ∏ i : Fin k, localOldGramInv (α i) (u i) (v i)

/-- Theorem 1.4(3c), equation `(1.14)`: Exact `2^k`-dimensional (and 16-dimensional at `k = 4`)
hypercube oldspace Gram-Schmidt reproducing kernel identity:
1. `card (Fin 4 → Fin 2) = 16`;
2. `hypercubeOldGram k α * hypercubeOldGramInv k α = 1`;
3. For any orthonormalization matrix `C` with `(C * G) * Cᵀ = 1`, `Cᵀ * C = G⁻¹`, and summing
   across all `2^k` orthonormal basis vectors reproduces the exact factored product
   `∑_ν C_{ν, 0} C_{ν, rMask} = (∏_{i : rMask i = 0} (1 - α_i²)⁻¹) * (∏_{i : rMask i = 1} (-α_i / (1 - α_i²)))`. -/
theorem paper6_thm1_4_hypercube_oldspace_gram_inverse
    (k : ℕ) (α : Fin k → ℝ) (hα : ∀ i : Fin k, |α i| < 1) :
    Fintype.card (Fin 4 → Fin 2) = 16 ∧
    hypercubeOldGram k α * hypercubeOldGramInv k α = 1 ∧
    hypercubeOldGramInv k α * hypercubeOldGram k α = 1 ∧
    (∀ (C : Matrix (Fin k → Fin 2) (Fin k → Fin 2) ℝ) (rMask : Fin k → Fin 2),
      (C * hypercubeOldGram k α) * C.transpose = 1 →
      C.transpose * C = hypercubeOldGramInv k α ∧
      (∑ ν : Fin k → Fin 2, C ν (fun _ => 0) * C ν rMask) =
        ∏ i : Fin k,
          (if rMask i = 0 then (1 - (α i) ^ 2)⁻¹ else - (α i) / (1 - (α i) ^ 2))) := by
  have hG_inv : hypercubeOldGram k α * hypercubeOldGramInv k α = 1 := by
    ext u w
    rw [Matrix.mul_apply]
    dsimp only [hypercubeOldGram, hypercubeOldGramInv]
    have hprod_eq :
        (∑ v : Fin k → Fin 2,
          (∏ i : Fin k, localOldGram (α i) (u i) (v i)) *
            (∏ i : Fin k, localOldGramInv (α i) (v i) (w i))) =
        ∏ i : Fin k,
          (∑ b : Fin 2, localOldGram (α i) (u i) b * localOldGramInv (α i) b (w i)) := by
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl (fun v _ => ?_)
      rw [← Finset.prod_mul_distrib]
    rw [hprod_eq]
    have hfac : ∀ i : Fin k,
        (∑ b : Fin 2, localOldGram (α i) (u i) b * localOldGramInv (α i) b (w i)) =
          (1 : Matrix (Fin 2) (Fin 2) ℝ) (u i) (w i) := by
      intro i
      rw [← Matrix.mul_apply, (paper6_thm1_4_local_old_gram_inverse (hα i)).2.1]
    simp_rw [hfac]
    by_cases huw : u = w
    · subst huw
      simp only [Matrix.one_apply_eq, Finset.prod_const_one]
    · have hex : ∃ i : Fin k, u i ≠ w i := Function.ne_iff.mp huw
      rcases hex with ⟨i₀, hi₀⟩
      rw [Matrix.one_apply_ne huw]
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (Matrix.one_apply_ne hi₀)
  have hinv_G : hypercubeOldGramInv k α * hypercubeOldGram k α = 1 :=
    Matrix.mul_eq_one_comm.mp hG_inv
  refine ⟨by decide, hG_inv, hinv_G, ?_⟩
  intro C rMask horth
  have hCt_CG : C.transpose * (C * hypercubeOldGram k α) = 1 :=
    Matrix.mul_eq_one_comm.mp horth
  have hCtC : C.transpose * C = hypercubeOldGramInv k α := by
    calc
      C.transpose * C
        = (C.transpose * C) * (hypercubeOldGram k α * hypercubeOldGramInv k α) := by
            rw [hG_inv, Matrix.mul_one]
      _ = (C.transpose * (C * hypercubeOldGram k α)) * hypercubeOldGramInv k α := by
            simp only [Matrix.mul_assoc]
      _ = hypercubeOldGramInv k α := by
            rw [hCt_CG, Matrix.one_mul]
  refine ⟨hCtC, ?_⟩
  have hentry :
      (∑ ν : Fin k → Fin 2, C ν (fun _ => 0) * C ν rMask) =
        hypercubeOldGramInv k α (fun _ => 0) rMask := by
    have hmul := congrFun (congrFun hCtC (fun _ => 0)) rMask
    simpa only [Matrix.mul_apply, Matrix.transpose_apply] using hmul
  rw [hentry]
  dsimp only [hypercubeOldGramInv]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  have hr : rMask i = 0 ∨ rMask i = 1 := by
    generalize rMask i = x
    fin_cases x <;> simp [Fin.zero_eta, Fin.mk_one]
  rcases hr with hr0 | hr1
  · rw [hr0]
    simp only [Fin.isValue, ↓reduceIte]
    exact (paper6_thm1_4_local_old_gram_inverse (hα i)).2.2.2.1
  · rw [hr1]
    simp only [Fin.isValue, Fin.one_eq_zero_iff, OfNat.one_ne_ofNat, ↓reduceIte]
    exact (paper6_thm1_4_local_old_gram_inverse (hα i)).2.2.2.2

/-- Theorem 1.4(3d), equation `(1.15)`: Unconditional ZFC oldform clearance exponent algebra on
the Harman square `(1/3, 0.451]²`:
`(1 + 2 α₁ - α₂) - (2 α₁ + 2 α₂) = 1 - 3 α₂ < 0` whenever `1/3 < α₂`, and on the `N_{Kuz} = 0`
Ramanujan zero-mode branch `α₂ - 1 ≤ -549 / 1000 < 0` whenever `α₂ ≤ 451 / 1000`. -/
theorem paper6_thm1_4_harman_oldform_exponent_clearance
    {α₁ α₂ : ℝ} (h1 : (1 : ℝ) / 3 < α₁) (h12 : α₁ ≤ α₂) (h2 : α₂ ≤ (451 : ℝ) / 1000) :
    (1 + 2 * α₁ - α₂) - (2 * α₁ + 2 * α₂) = 1 - 3 * α₂ ∧
    1 - 3 * α₂ < 0 ∧
    α₂ - 1 ≤ - ((549 : ℝ) / 1000) := by
  refine ⟨by ring, by linarith, by linarith⟩

end GoldbachZfcReduction
