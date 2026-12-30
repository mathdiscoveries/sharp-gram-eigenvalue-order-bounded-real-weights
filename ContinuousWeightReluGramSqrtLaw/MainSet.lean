/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Analysis.Real.Pi.Bounds
public import ContinuousWeightReluGramSqrtLaw.Near
public import ContinuousWeightReluGramSqrtLaw.Occupation

/-!
# The double integral over the main set

The main set consists of the `t > 1 / 4` at which `|ψ(2 t)| ≤ 8 √(ℓ / n)`, with `ℓ = log n`. This
module bounds `energy` over the part of the main set with `t ≤ ℓ²` and over the rest of it.
In this double integral the exponential `exp (-n D(t - s) / 4)` replaces the absolute kernel of
Section 5.2. The first bound uses the real cutoff `v₀` supplied by `exists_recurrence`.
-/

@[expose] public section

namespace ContinuousWeightReluGramSqrtLaw

open MeasureTheory
open scoped BigOperators Real

variable {n : ℕ}

/-! ## Side conditions on `ℓ` -/

theorem pow_five_le_exp {ℓ : ℝ} (hℓ : 100 ≤ ℓ) : 512 * ℓ ^ 5 ≤ Real.exp (ℓ / 3) := by
  have hℓ0 : 0 < ℓ := by linarith
  have h1 := Real.pow_div_factorial_le_exp (ℓ / 3) (by positivity) 30
  have h2 : (100 : ℝ) ^ 25 ≤ ℓ ^ 25 := pow_le_pow_left₀ (by norm_num) hℓ 25
  refine le_trans ?_ h1
  rw [le_div_iff₀ (by positivity), div_pow, le_div_iff₀ (by positivity)]
  have h3 : (512 : ℝ) * (Nat.factorial 30 : ℕ) * 3 ^ 30 ≤ 100 ^ 25 := by
    norm_num [Nat.factorial]
  calc 512 * ℓ ^ 5 * ((Nat.factorial 30 : ℕ) : ℝ) * 3 ^ 30
      = ℓ ^ 5 * (512 * (Nat.factorial 30 : ℕ) * 3 ^ 30) := by ring
    _ ≤ ℓ ^ 5 * ℓ ^ 25 := mul_le_mul_of_nonneg_left (h3.trans h2) (by positivity)
    _ = ℓ ^ 30 := by ring

/-- The side condition behind the shift property. -/
theorem shift_side {ℓ : ℝ} (hℓ : 100 ≤ ℓ) (hnℓ : (n : ℝ) = Real.exp ℓ) :
    (ℓ ^ 2) ^ 2 * (2 * (4 * (16 * ℓ / n))) ≤ (Real.exp (-(ℓ / 3)) / 2) ^ 2 := by
  have h1 := pow_five_le_exp hℓ
  have hX := Real.exp_pos (ℓ / 3)
  have h2 : Real.exp ℓ = Real.exp (ℓ / 3) ^ 3 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [hnℓ, h2, Real.exp_neg]
  generalize Real.exp (ℓ / 3) = X at *
  have h3 : (ℓ ^ 2) ^ 2 * (2 * (4 * (16 * ℓ / X ^ 3))) = (512 * ℓ ^ 5) / (4 * X ^ 3) := by
    field_simp; ring
  have h4 : (X⁻¹ / 2) ^ 2 = X / (4 * X ^ 3) := by field_simp; norm_num
  rw [h3, h4]
  exact div_le_div_of_nonneg_right h1 (by positivity)

theorem threshold_le {ℓ : ℝ} (hℓ : 100 ≤ ℓ) (hnℓ : (n : ℝ) = Real.exp ℓ) :
    8 * √(ℓ / n) ≤ Real.exp (-(ℓ / 3)) / 2 := by
  have h1 := shift_side hℓ hnℓ
  have h0 : (0 : ℝ) < n := by rw [hnℓ]; exact Real.exp_pos _
  have hℓ0 : 0 < ℓ := by linarith
  refine le_of_sq_le_sq (le_trans ?_ h1) (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  have h2 : (1 : ℝ) ≤ (ℓ ^ 2) ^ 2 := by
    rw [← pow_mul]; exact one_le_pow₀ (by linarith)
  have h3 : 0 ≤ ℓ / n := by positivity
  calc 8 ^ 2 * (ℓ / n) ≤ 1 * (128 * (ℓ / n)) := by nlinarith
    _ ≤ (ℓ ^ 2) ^ 2 * (128 * (ℓ / n)) := mul_le_mul_of_nonneg_right h2 (by positivity)
    _ = _ := by ring

theorem exp_neg_third_le {ℓ : ℝ} (hℓ : 100 ≤ ℓ) : Real.exp (-(ℓ / 3)) ≤ 1 / 2 := by
  rw [Real.exp_neg, one_div]
  exact inv_anti₀ (by norm_num) (by linarith [Real.add_one_le_exp (ℓ / 3)])

/-! ## The main set -/

/-- The set of the `t > 1 / 4` with `|ψ(2 t)| ≤ 8 √(log n / n)`. It plays the part of the set `G` of
Section 5 of the written proof. -/
noncomputable def mainSet (w : Fin n → ℝ) : Set ℝ :=
  {t | 1 / 4 < t ∧ |psi w (2 * t)| ≤ 8 * √(Real.log n / n)}

theorem measurableSet_mainSet (w : Fin n → ℝ) : MeasurableSet (mainSet w) := by
  have h1 : Continuous fun t => |psi w (2 * t)| := by
    have := continuous_psi w
    fun_prop
  exact measurableSet_Ioi.inter (measurableSet_le h1.measurable measurable_const)

/-- Inclusion (5.2): where `|ψ(2 t)| ≤ 1 / 2`, the frequency is at least `1 / (2 σ)`. -/
theorem inv_le_of_psi_le (hn : 0 < n) {w : Fin n → ℝ} {σ : ℝ} (hσ : 0 < σ)
    (hσw : σ ^ 2 = meanSq w) {t : ℝ} (ht : 0 ≤ t) (h : |psi w (2 * t)| ≤ 1 / 2) :
    (2 * σ)⁻¹ ≤ t := by
  have h1 := dev_le_meanSq w t
  rw [dev_eq hn, ← hσw] at h1
  have h2 : (1 / 2) ^ 2 ≤ (σ * t) ^ 2 := by nlinarith [le_of_abs_le h]
  have h3 := le_of_sq_le_sq h2 (by positivity)
  rw [inv_le_iff_one_le_mul₀ (by positivity)]
  linarith

/-- The bound (5.6) with the shift property (5.7). -/
theorem exists_energy_near_le (hn : 0 < n) (w : Fin n → ℝ) {ℓ : ℝ} (hℓ : 100 ≤ ℓ)
    (hnℓ : (n : ℝ) = Real.exp ℓ) {G : Set ℝ} (hG : MeasurableSet G)
    (hG1 : G ⊆ mainSet w ∩ Set.Iic (ℓ ^ 2)) {J : ENNReal} (hJt : J ≠ ⊤)
    (hJ : ∀ a, ∫⁻ v in Set.Icc a (a + 1), decay w v ≤ J) :
    ∃ v₀ : ℝ, 1 ≤ v₀ ∧
      (∀ t ∈ G, v₀ ≤ t → |psi w (2 * (t - ⌊t / v₀⌋₊ * v₀))| ≤ Real.exp (-(ℓ / 3))) ∧
      energy w G ≤ 2 * (J * ∫⁻ t in G, wt t * ENNReal.ofReal ((t ^ 2)⁻¹ + t⁻¹ * v₀⁻¹))
        + ENNReal.ofReal (32 * Real.exp (-(4 * ℓ))) := by
  have h0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog : Real.log n = ℓ := by rw [hnℓ, Real.log_exp]
  have hℓ0 : 0 < ℓ := by linarith
  set e : ℝ := 16 * ℓ / n with he
  have he0 : 0 < e := by positivity
  obtain ⟨v₀, hv1, hv2, hv3⟩ := exists_recurrence w (ℓ ^ 2) (4 * e)
  have hv0 : 0 < v₀ := by linarith
  refine ⟨v₀, hv1, fun t ht htv => ?_, ?_⟩
  · have htM : t ≤ ℓ ^ 2 := (hG1 ht).2
    have h1 := hv2 (htv.trans htM)
    set j := ⌊t / v₀⌋₊ with hj
    have hjM : (j : ℝ) ≤ ℓ ^ 2 := by
      have ht0 : 0 ≤ t := hv0.le.trans htv
      calc (j : ℝ) ≤ t / v₀ := Nat.floor_le (div_nonneg ht0 hv0.le)
        _ ≤ t := div_le_self ht0 hv1
        _ ≤ _ := htM
    have h2 := sq_psi_sub_le w t (t - j * v₀)
    rw [sub_sub_cancel] at h2
    have h3 := dev_nat_mul_le w j v₀
    have h4 : (j : ℝ) ^ 2 * dev w v₀ ≤ (ℓ ^ 2) ^ 2 * (4 * e) :=
      mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg j) hjM 2) h1 (dev_nonneg _ _) (by positivity)
    have h5 : (psi w (2 * t) - psi w (2 * (t - j * v₀))) ^ 2 ≤ (Real.exp (-(ℓ / 3)) / 2) ^ 2 := by
      refine le_trans ?_ (shift_side hℓ hnℓ)
      calc _ ≤ 2 * ((ℓ ^ 2) ^ 2 * (4 * e)) := by linarith
        _ = _ := by rw [he]; ring
    have h6 := abs_le_of_sq_le_sq h5 (by positivity)
    have h7 : |psi w (2 * t)| ≤ Real.exp (-(ℓ / 3)) / 2 := by
      have := (hG1 ht).1.2
      rw [hlog] at this
      exact this.trans (threshold_le hℓ hnℓ)
    have h8 := abs_sub_abs_le_abs_sub (psi w (2 * (t - j * v₀))) (psi w (2 * t))
    rw [abs_sub_comm] at h8
    linarith
  · have hsub : G ⊆ Set.Ioi (1 / 4) := fun t ht => (hG1 ht).1.1
    have h1 := energy_le_of_cluster w hG (fun t ht => by
        have := Set.mem_Ioi.1 (hsub ht); linarith) (δ := ENNReal.ofReal (Real.exp (-(4 * ℓ))))
      hJt hJ hv0 (N := {v | v ∈ Set.Icc 0 (ℓ ^ 2) ∧ dev w v ≤ e})
      (fun j => cluster_subset w hv3 j) (fun t ht s hs hts hN => by
        refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
        have h2 : e < dev w (s - t) := by
          by_contra h
          refine hN ⟨⟨by linarith, ?_⟩, not_lt.1 h⟩
          have := Set.mem_Iic.1 (hG1 hs).2
          have := Set.mem_Ioi.1 (hsub ht)
          linarith
        have h3 := mul_le_mul_of_nonneg_left h2.le h0.le
        have h4 : n * e = 16 * ℓ := by rw [he]; field_simp
        linarith)
    refine h1.trans (add_le_add_right ?_ _)
    have h2 : ∫⁻ t in G, wt t ≤ ENNReal.ofReal 4 := by
      refine (lintegral_mono_set hsub).trans ?_
      have := lintegral_inv_pow_Ioi (a := 1 / 4) (by norm_num) 0
      simp only [zero_add] at this
      unfold wt
      rw [this]
      norm_num
    calc 2 * ((∫⁻ t in G, wt t) * ((∫⁻ s in G, wt s) * ENNReal.ofReal (Real.exp (-(4 * ℓ)))))
        ≤ ENNReal.ofReal 2 * (ENNReal.ofReal 4
            * (ENNReal.ofReal 4 * ENNReal.ofReal (Real.exp (-(4 * ℓ))))) := by
          rw [show (2 : ENNReal) = ENNReal.ofReal 2 by simp]; gcongr
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
            ← ENNReal.ofReal_mul (by norm_num)]
          congr 1; ring

/-- The split of the last integral of (5.6) that gives `Q`. -/
theorem lintegral_split_le {G : Set ℝ} (hG : MeasurableSet G) (hG0 : ∀ t ∈ G, 0 < t) {v₀ : ℝ}
    (hv : 0 < v₀) :
    ∫⁻ t in G, wt t * ENNReal.ofReal ((t ^ 2)⁻¹ + t⁻¹ * v₀⁻¹)
      ≤ 2 * (∫⁻ t in G, ENNReal.ofReal ((t ^ 4)⁻¹))
        + ENNReal.ofReal v₀⁻¹ * ∫⁻ t in G ∩ Set.Ici v₀, ENNReal.ofReal ((t ^ 3)⁻¹) := by
  have hm : Measurable fun t : ℝ => 2 * ENNReal.ofReal ((t ^ 4)⁻¹) :=
    (((measurable_id.pow_const 4).inv).ennreal_ofReal).const_mul 2
  have h1 : ∀ t ∈ G, wt t * ENNReal.ofReal ((t ^ 2)⁻¹ + t⁻¹ * v₀⁻¹)
      ≤ 2 * ENNReal.ofReal ((t ^ 4)⁻¹)
        + (Set.Ici v₀).indicator (fun t => ENNReal.ofReal v₀⁻¹ * ENNReal.ofReal ((t ^ 3)⁻¹)) t :=
    fun t ht => by
      have ht0 := hG0 t ht
      rw [wt, ← ENNReal.ofReal_mul (by positivity), show (2 : ENNReal) = ENNReal.ofReal 2 by simp,
        ← ENNReal.ofReal_mul (by norm_num)]
      have h2 : (t ^ 2)⁻¹ * ((t ^ 2)⁻¹ + t⁻¹ * v₀⁻¹) = (t ^ 4)⁻¹ + v₀⁻¹ * (t ^ 3)⁻¹ := by
        field_simp
      rw [h2]
      by_cases h : v₀ ≤ t
      · rw [Set.indicator_of_mem (Set.mem_Ici.2 h), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have : 0 ≤ (t ^ 4)⁻¹ := by positivity
        linarith
      · rw [Set.indicator_of_notMem (by simpa using h), add_zero]
        refine ENNReal.ofReal_le_ofReal ?_
        have h3 : v₀⁻¹ * (t ^ 3)⁻¹ ≤ t⁻¹ * (t ^ 3)⁻¹ :=
          mul_le_mul_of_nonneg_right (inv_anti₀ ht0 (not_le.1 h).le) (by positivity)
        have h4 : t⁻¹ * (t ^ 3)⁻¹ = (t ^ 4)⁻¹ := by field_simp
        linarith
  refine (setLIntegral_mono' hG h1).trans_eq ?_
  rw [lintegral_add_left hm, lintegral_const_mul' _ _ (by simp),
    setLIntegral_indicator measurableSet_Ici, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    Set.inter_comm]

/-- Two bounds for `Q` of Section 5.4. The first one is used for small `σ`. -/
theorem split_le (hn : 0 < n) {w : Fin n → ℝ} (hw : ∀ i, |w i| ≤ 1) {σ : ℝ} (hσ : 0 < σ)
    (hσ1 : σ ≤ 1) (hσw : σ ^ 2 = meanSq w) {ℓ : ℝ} (hℓ : 100 ≤ ℓ) (hnℓ : (n : ℝ) = Real.exp ℓ)
    {G : Set ℝ} (hG : MeasurableSet G) (hG1 : G ⊆ mainSet w) {v₀ : ℝ} (hv : 1 ≤ v₀)
    (hshift : ∀ t ∈ G, v₀ ≤ t → |psi w (2 * (t - ⌊t / v₀⌋₊ * v₀))| ≤ Real.exp (-(ℓ / 3))) :
    2 * (∫⁻ t in G, ENNReal.ofReal ((t ^ 4)⁻¹))
        + ENNReal.ofReal v₀⁻¹ * ∫⁻ t in G ∩ Set.Ici v₀, ENNReal.ofReal ((t ^ 3)⁻¹)
      ≤ ENNReal.ofReal (28 / 3 * σ ^ 3) ∧
    2 * (∫⁻ t in G, ENNReal.ofReal ((t ^ 4)⁻¹))
        + ENNReal.ofReal v₀⁻¹ * ∫⁻ t in G ∩ Set.Ici v₀, ENNReal.ofReal ((t ^ 3)⁻¹)
      ≤ ENNReal.ofReal (14521248 / ℓ ^ 3) := by
  have hlog : Real.log n = ℓ := by rw [hnℓ, Real.log_exp]
  have hℓ0 : 0 < ℓ := by linarith
  have hv0 : 0 < v₀ := by linarith
  have h2o : (2 : ENNReal) = ENNReal.ofReal 2 := by simp
  have hη := exp_neg_third_le hℓ
  have hη0 := Real.exp_pos (-(ℓ / 3))
  have hG2 : ∀ t ∈ G, 0 < t ∧ |psi w (2 * t)| ≤ Real.exp (-(ℓ / 3)) := fun t ht => by
    have h1 := hG1 ht
    refine ⟨by linarith [h1.1], ?_⟩
    have h2 := h1.2
    rw [hlog] at h2
    linarith [threshold_le hℓ hnℓ]
  have hfloor : ∀ t ∈ G, v₀ ≤ t → 0 ≤ t - ⌊t / v₀⌋₊ * v₀ ∧ t - ⌊t / v₀⌋₊ * v₀ < v₀ :=
    fun t ht htv => by
      have h1 := (le_div_iff₀ hv0).1 (Nat.floor_le (div_nonneg (hG2 t ht).1.le hv0.le))
      have h2 := (div_lt_iff₀ hv0).1 (Nat.lt_floor_add_one (t / v₀))
      constructor <;> linarith
  have hσG : G ⊆ Set.Ici (2 * σ)⁻¹ := fun t ht =>
    inv_le_of_psi_le hn hσ hσw (hG2 t ht).1.le ((hG2 t ht).2.trans hη)
  constructor
  · have hs0 : 0 < (2 * σ)⁻¹ := by positivity
    have h1 : ∫⁻ t in G, ENNReal.ofReal ((t ^ 4)⁻¹) ≤ ENNReal.ofReal (8 / 3 * σ ^ 3) := by
      refine (lintegral_mono_set hσG).trans ?_
      rw [← restrict_Ioi_eq_restrict_Ici]
      refine (lintegral_inv_pow_Ioi hs0 2).trans_le (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
      norm_num
      field_simp
      norm_num
    have h2 : ENNReal.ofReal v₀⁻¹ * ∫⁻ t in G ∩ Set.Ici v₀, ENNReal.ofReal ((t ^ 3)⁻¹)
        ≤ ENNReal.ofReal (4 * σ ^ 3) := by
      rcases (G ∩ Set.Ici v₀).eq_empty_or_nonempty with h | ⟨t, ht, htv⟩
      · rw [h]; simp
      · have h3 := hfloor t ht htv
        have h4 := inv_le_of_psi_le hn hσ hσw h3.1 ((hshift t ht htv).trans hη)
        have h5 : (2 * σ)⁻¹ ≤ v₀ := by linarith
        have h6 : ∫⁻ t in G ∩ Set.Ici v₀, ENNReal.ofReal ((t ^ 3)⁻¹)
            ≤ ENNReal.ofReal ((2 * v₀ ^ 2)⁻¹) := by
          refine (lintegral_mono_set Set.inter_subset_right).trans ?_
          rw [← restrict_Ioi_eq_restrict_Ici]
          refine (lintegral_inv_pow_Ioi hv0 1).trans_le (ENNReal.ofReal_le_ofReal (le_of_eq ?_))
          norm_num
        refine (mul_le_mul_right h6 _).trans ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have h7 : v₀⁻¹ ≤ 2 * σ := by
          rw [inv_le_comm₀ hv0 (by positivity)]; exact h5
        calc v₀⁻¹ * (2 * v₀ ^ 2)⁻¹ = v₀⁻¹ ^ 3 / 2 := by field_simp
          _ ≤ (2 * σ) ^ 3 / 2 := by gcongr
          _ = 4 * σ ^ 3 := by ring
    calc _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal (8 / 3 * σ ^ 3) + ENNReal.ofReal (4 * σ ^ 3) := by
          rw [h2o]; gcongr
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity)
            (by positivity)]
          congr 1; ring
  · set c := ℓ / 42 with hc
    have hc0 : 0 < c := by positivity
    have hvol : ∀ r, 1 / 2 ≤ r →
        volume {t | t ∈ Set.Icc 0 r ∧ |psi w (2 * t)| ≤ Real.exp (-(ℓ / 3))}
          ≤ ENNReal.ofReal (7 * r * Real.exp (-(c / r))) := fun r hr =>
      volume_small_psi_two_le hn hw hr (by linarith)
    have h1 : ∫⁻ t in G, ENNReal.ofReal ((t ^ 4)⁻¹) ≤ ENNReal.ofReal (56 * (c ^ 3)⁻¹) := by
      refine lintegral_inv_pow_four_le hG (hσG.trans fun t ht => ?_) hc0 fun r hr =>
        (measure_mono fun t ht => ?_).trans (hvol r hr)
      · have h2 : (2 : ℝ)⁻¹ ≤ (2 * σ)⁻¹ := inv_anti₀ (by positivity) (by linarith)
        rw [Set.mem_Ici, one_div]
        exact h2.trans ht
      · exact ⟨ht.2, (hG2 t ht.1).2⟩
    have h2 : ENNReal.ofReal v₀⁻¹ * ∫⁻ t in G ∩ Set.Ici v₀, ENNReal.ofReal ((t ^ 3)⁻¹)
        ≤ ENNReal.ofReal (84 * (c ^ 3)⁻¹) := by
      have h3 := lintegral_inv_pow_three_le hv0 (G := G)
        (H := {t | t ∈ Set.Icc 0 v₀ ∧ |psi w (2 * t)| ≤ Real.exp (-(ℓ / 3))})
        fun t ht htv => ⟨⟨(hfloor t ht htv).1, (hfloor t ht htv).2.le⟩, hshift t ht htv⟩
      have h4 := h3.trans (mul_le_mul_right (hvol v₀ (by linarith)) _)
      refine (mul_le_mul_right h4 _).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      calc v₀⁻¹ * (2 * (v₀ ^ 3)⁻¹ * (7 * v₀ * Real.exp (-(c / v₀))))
          = 14 * ((v₀ ^ 3)⁻¹ * Real.exp (-(c / v₀))) := by
            generalize Real.exp (-(c / v₀)) = X
            field_simp
            ring
        _ ≤ 14 * (6 * (c ^ 3)⁻¹) :=
            mul_le_mul_of_nonneg_left (inv_cube_mul_exp_le hc0 hv0) (by norm_num)
        _ = _ := by ring
    calc _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal (56 * (c ^ 3)⁻¹) + ENNReal.ofReal (84 * (c ^ 3)⁻¹) := by
          rw [h2o]; gcongr
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity)
            (by positivity)]
          congr 1
          rw [hc]
          field_simp
          norm_num

/-! ## The two parts of the main set -/

/-- The part with `t ≤ ℓ²`. -/
theorem energy_main_near_le (hn : 0 < n) {w : Fin n → ℝ} (hw : ∀ i, |w i| ≤ 1) {σ : ℝ}
    (hσ : 0 < σ) (hσ1 : σ ≤ 1) (hσw : σ ^ 2 = meanSq w) {ℓ : ℝ} (hℓ : 100 ≤ ℓ)
    (hnℓ : (n : ℝ) = Real.exp ℓ) :
    energy w (mainSet w ∩ Set.Iic (ℓ ^ 2))
      ≤ ENNReal.ofReal (207000000 / (√n * ℓ ^ 2) + 32 * Real.exp (-(4 * ℓ))) := by
  have h0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hs0 : 0 < √(n : ℝ) := Real.sqrt_pos.2 h0
  have hℓ0 : 0 < ℓ := by linarith
  have hπ : √π ≤ 1.7726 := by
    rw [Real.sqrt_le_left (by norm_num)]
    linarith [Real.pi_lt_d4]
  have hπ0 : 0 < √π := Real.sqrt_pos.2 Real.pi_pos
  have hGm : MeasurableSet (mainSet w ∩ Set.Iic (ℓ ^ 2)) :=
    (measurableSet_mainSet w).inter measurableSet_Iic
  obtain ⟨v₀, hv1, hshift, hE⟩ := exists_energy_near_le hn w hℓ hnℓ hGm subset_rfl
    (J := ENNReal.ofReal (4 * √π / (σ * √n))) ENNReal.ofReal_ne_top
    fun a => lintegral_exp_dev_le hn hw hσ hσw a
  have hsp := lintegral_split_le hGm (fun t ht => by linarith [ht.1.1]) (v₀ := v₀) (by linarith)
  have hQ := split_le hn hw hσ hσ1 hσw hℓ hnℓ hGm Set.inter_subset_left hv1 hshift
  have hfin : ∀ q : ℝ, 0 ≤ q →
      ∫⁻ t in mainSet w ∩ Set.Iic (ℓ ^ 2), wt t * ENNReal.ofReal ((t ^ 2)⁻¹ + t⁻¹ * v₀⁻¹)
        ≤ ENNReal.ofReal q → 2 * (4 * √π / (σ * √n) * q) ≤ 207000000 / (√n * ℓ ^ 2) →
      energy w (mainSet w ∩ Set.Iic (ℓ ^ 2))
        ≤ ENNReal.ofReal (207000000 / (√n * ℓ ^ 2) + 32 * Real.exp (-(4 * ℓ))) :=
    fun q hq hq1 hq2 => by
      refine hE.trans ?_
      rw [ENNReal.ofReal_add (by positivity) (by positivity)]
      refine add_le_add_left ?_ _
      calc _ ≤ ENNReal.ofReal 2 * (ENNReal.ofReal (4 * √π / (σ * √n)) * ENNReal.ofReal q) := by
            rw [show (2 : ENNReal) = ENNReal.ofReal 2 by simp]; gcongr
        _ = ENNReal.ofReal (2 * (4 * √π / (σ * √n) * q)) := by
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num)]
        _ ≤ _ := ENNReal.ofReal_le_ofReal hq2
  rcases le_total σ ℓ⁻¹ with h | h
  · refine hfin _ (by positivity) (hsp.trans hQ.1) ?_
    have h1 : 2 * (4 * √π / (σ * √n) * (28 / 3 * σ ^ 3)) = 224 / 3 * √π * σ ^ 2 / √n := by
      field_simp
      norm_num
    have h2 : σ ^ 2 ≤ (ℓ ^ 2)⁻¹ := by
      rw [← inv_pow]; exact pow_le_pow_left₀ hσ.le h 2
    rw [h1, mul_comm √(n : ℝ), ← div_div]
    refine div_le_div_of_nonneg_right ?_ hs0.le
    rw [div_eq_mul_inv]
    exact mul_le_mul (by linarith) h2 (sq_nonneg _) (by norm_num)
  · refine hfin _ (by positivity) (hsp.trans hQ.2) ?_
    have h1 : 4 * √π / (σ * √n) ≤ 4 * √π * ℓ / √n := by
      rw [div_le_div_iff₀ (by positivity) hs0]
      have h2 : 1 ≤ ℓ * σ := by
        have := mul_le_mul_of_nonneg_left h hℓ0.le
        rwa [mul_inv_cancel₀ hℓ0.ne'] at this
      have h3 : 0 ≤ 4 * √π * √n := by positivity
      nlinarith
    calc 2 * (4 * √π / (σ * √n) * (14521248 / ℓ ^ 3))
        ≤ 2 * (4 * √π * ℓ / √n * (14521248 / ℓ ^ 3)) := by gcongr
      _ = 116169984 * √π / (√n * ℓ ^ 2) := by field_simp; norm_num
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- The part with `t > ℓ²`, from the crude bound. -/
theorem energy_main_far_le (hn : 0 < n) {w : Fin n → ℝ} (hw : ∀ i, |w i| ≤ 1) {σ : ℝ}
    (hσ : 0 < σ) (hσw : σ ^ 2 = meanSq w) {ℓ : ℝ} (hℓ : 100 ≤ ℓ)
    (hnℓ : (n : ℝ) = Real.exp ℓ) :
    energy w (mainSet w ∩ Set.Ioi (ℓ ^ 2)) ≤ ENNReal.ofReal (43 / (√n * ℓ ^ 2)) := by
  have h0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hs0 : 0 < √(n : ℝ) := Real.sqrt_pos.2 h0
  have hℓ0 : 0 < ℓ := by linarith
  have hπ : √π ≤ 1.7726 := by
    rw [Real.sqrt_le_left (by norm_num)]
    linarith [Real.pi_lt_d4]
  have hlog : Real.log n = ℓ := by rw [hnℓ, Real.log_exp]
  set M := max (ℓ ^ 2) (2 * σ)⁻¹ with hM
  have hM1 : ℓ ^ 2 ≤ M := le_max_left _ _
  have hM2 : (2 * σ)⁻¹ ≤ M := le_max_right _ _
  have hℓ2 : 1 ≤ ℓ ^ 2 := one_le_pow₀ (by linarith)
  refine (energy_crude_le w ((measurableSet_mainSet w).inter measurableSet_Ioi) (M := M)
    (by linarith) (fun t ht => ?_) ENNReal.ofReal_ne_top
    fun a => lintegral_exp_dev_le hn hw hσ hσw a).trans ?_
  · refine max_le ht.2.le (inv_le_of_psi_le hn hσ hσw (by linarith [ht.1.1]) ?_)
    have h1 := ht.1.2
    rw [hlog] at h1
    linarith [threshold_le hℓ hnℓ, exp_neg_third_le hℓ]
  · rw [← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : (M ^ 2)⁻¹ ≤ 2 * σ / ℓ ^ 2 := by
      have h2 : ℓ ^ 2 * (2 * σ)⁻¹ ≤ M ^ 2 := by
        rw [sq M]; exact mul_le_mul hM1 hM2 (by positivity) (by linarith)
      calc (M ^ 2)⁻¹ ≤ (ℓ ^ 2 * (2 * σ)⁻¹)⁻¹ := inv_anti₀ (by positivity) h2
        _ = _ := by rw [mul_inv, inv_inv]; ring
    calc 4 * √π / (σ * √n) * (3 * (M ^ 2)⁻¹) ≤ 4 * √π / (σ * √n) * (3 * (2 * σ / ℓ ^ 2)) := by
          gcongr
      _ = 24 * √π / (√n * ℓ ^ 2) := by field_simp; norm_num
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (by positivity)

end ContinuousWeightReluGramSqrtLaw
