/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ContinuousWeightReluGramSqrtLaw.Window

/-!
# Near-recurrences

Section 5.3 of the written proof. The double integral `energy w G` is at most twice the part with `s ≥ t`.
The differences `v = s - t` with `D(v) ≤ ε` that lie between two consecutive multiples of the first
near-recurrence `v₀ ≥ 1` fit into an interval of length `1`, and `lintegral_exp_dev_le` bounds the
integral of the kernel over such an interval.
-/

@[expose] public section

namespace ContinuousWeightReluGramSqrtLaw

open MeasureTheory
open scoped BigOperators Real

variable {n : ℕ}

/-- The kernel bound `exp (-n D(v) / 4)` as an extended nonnegative number. -/
noncomputable def decay (w : Fin n → ℝ) (v : ℝ) : ENNReal :=
  ENNReal.ofReal (Real.exp (-(n * dev w v / 4)))

/-- The weight `t⁻²` as an extended nonnegative number. -/
noncomputable def wt (t : ℝ) : ENNReal := ENNReal.ofReal ((t ^ 2)⁻¹)

theorem measurable_wt : Measurable wt := ((measurable_id.pow_const 2).inv).ennreal_ofReal

theorem continuous_decay (w : Fin n → ℝ) : Continuous (decay w) := by
  have := continuous_dev w
  unfold decay
  exact ENNReal.continuous_ofReal.comp (by fun_prop)

theorem decay_neg (w : Fin n → ℝ) (v : ℝ) : decay w (-v) = decay w v := by
  rw [decay, dev_neg, decay]

theorem energy_eq (w : Fin n → ℝ) (G : Set ℝ) :
    energy w G = ∫⁻ t in G, ∫⁻ s in G, wt t * (wt s * decay w (t - s)) := rfl

/-! ## Symmetry -/

theorem energy_le_two_mul (w : Fin n → ℝ) (G : Set ℝ) :
    energy w G ≤ 2 * ∫⁻ t in G, ∫⁻ s in G ∩ Set.Ici t, wt t * (wt s * decay w (s - t)) := by
  have hd := (continuous_decay w).measurable
  have hw := measurable_wt
  set f : ℝ → ℝ → ENNReal := fun t s => wt t * (wt s * decay w (s - t)) with hf
  have hsym : ∀ t s, wt t * (wt s * decay w (t - s)) = f t s := fun t s => by
    simp only [hf]; rw [← decay_neg w (s - t), neg_sub]
  have hsym' : ∀ t s, f t s = f s t := fun t s => by
    simp only [hf]; rw [← decay_neg w (s - t), neg_sub]; ring
  have hfm : Measurable (Function.uncurry f) := by
    simp only [hf, Function.uncurry_def]
    fun_prop
  have h1 : energy w G ≤ (∫⁻ t in G, ∫⁻ s in G ∩ Set.Ici t, f t s)
      + ∫⁻ t in G, ∫⁻ s in G ∩ Set.Iic t, f t s := by
    rw [energy_eq]
    simp_rw [hsym]
    have hm : Measurable fun t => ∫⁻ s in G ∩ Set.Ici t, f t s := by
      have h2 : ∀ t, ∫⁻ s in G ∩ Set.Ici t, f t s
          = ∫⁻ s in G, {p : ℝ × ℝ | p.1 ≤ p.2}.indicator (Function.uncurry f) (t, s) := fun t => by
        rw [Set.inter_comm, ← setLIntegral_indicator measurableSet_Ici]
        rfl
      simp_rw [h2]
      exact (hfm.indicator (measurableSet_le measurable_fst measurable_snd)).lintegral_prod_right'
    rw [← lintegral_add_left hm]
    refine lintegral_mono fun t => ?_
    refine (lintegral_mono_set (t := (G ∩ Set.Ici t) ∪ (G ∩ Set.Iic t)) fun s hs => ?_).trans
      (lintegral_union_le _ _ _)
    rcases le_total t s with h | h
    · exact Or.inl ⟨hs, h⟩
    · exact Or.inr ⟨hs, h⟩
  have h3 : ∫⁻ t in G, ∫⁻ s in G ∩ Set.Iic t, f t s = ∫⁻ t in G, ∫⁻ s in G ∩ Set.Ici t, f t s := by
    have h2 : ∀ t, ∫⁻ s in G ∩ Set.Iic t, f t s
        = ∫⁻ s in G, {p : ℝ × ℝ | p.2 ≤ p.1}.indicator (Function.uncurry f) (t, s) := fun t => by
      rw [Set.inter_comm, ← setLIntegral_indicator measurableSet_Iic]
      rfl
    simp_rw [h2]
    rw [lintegral_lintegral_swap (f := fun t s =>
      {p : ℝ × ℝ | p.2 ≤ p.1}.indicator (Function.uncurry f) (t, s))
      (hfm.indicator (measurableSet_le measurable_snd measurable_fst)).aemeasurable]
    refine lintegral_congr fun s => ?_
    rw [Set.inter_comm, ← setLIntegral_indicator measurableSet_Ici]
    refine lintegral_congr fun t => ?_
    by_cases h : s ≤ t
    · rw [Set.indicator_of_mem (show (t, s) ∈ {p : ℝ × ℝ | p.2 ≤ p.1} from h),
        Set.indicator_of_mem (Set.mem_Ici.2 h)]
      exact hsym' t s
    · rw [Set.indicator_of_notMem (show (t, s) ∉ {p : ℝ × ℝ | p.2 ≤ p.1} from h),
        Set.indicator_of_notMem (by simpa using h)]
  rw [two_mul]
  exact h1.trans_eq (by rw [h3])

/-! ## Clusters of differences -/

theorem sum_inv_sq_le {t v : ℝ} (ht : 0 < t) (hv : 0 < v) (N : ℕ) :
    ∑ j ∈ Finset.range N, ((t + j * v) ^ 2)⁻¹ ≤ (t ^ 2)⁻¹ + t⁻¹ * v⁻¹ := by
  have h1 : ∀ N : ℕ, ∑ j ∈ Finset.range (N + 1), ((t + j * v) ^ 2)⁻¹
      ≤ (t ^ 2)⁻¹ + t⁻¹ * v⁻¹ - (t + N * v)⁻¹ * v⁻¹ := fun N => by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have ha : 0 < t + N * v := by positivity
      have hb : 0 < t + (N + 1 : ℕ) * v := by positivity
      have hab : t + (N + 1 : ℕ) * v = t + N * v + v := by push_cast; ring
      have h2 : ((t + (N + 1 : ℕ) * v) ^ 2)⁻¹
          ≤ (t + N * v)⁻¹ * v⁻¹ - (t + (N + 1 : ℕ) * v)⁻¹ * v⁻¹ := by
        have h3 : (t + N * v)⁻¹ * v⁻¹ - (t + (N + 1 : ℕ) * v)⁻¹ * v⁻¹
            = ((t + N * v) * (t + (N + 1 : ℕ) * v))⁻¹ := by
          rw [hab] at hb ⊢; field_simp; ring
        rw [h3]
        refine inv_anti₀ (by positivity) ?_
        rw [sq]
        exact mul_le_mul_of_nonneg_right (by rw [hab]; linarith) hb.le
      linarith
  rcases N with - | N
  · simp; positivity
  · have h2 : 0 ≤ (t + N * v)⁻¹ * v⁻¹ := by positivity
    linarith [h1 N]

/-- The step to (5.6) for one value of `t`. -/
theorem lintegral_cluster_le (w : Fin n → ℝ) {J : ENNReal}
    (hJ : ∀ a, ∫⁻ v in Set.Icc a (a + 1), decay w v ≤ J) {v₀ : ℝ} (hv : 0 < v₀) {N : Set ℝ}
    (hN : ∀ j : ℕ, ∃ a, N ∩ Set.Ico (j * v₀) ((j + 1) * v₀) ⊆ Set.Icc a (a + 1)) {t : ℝ}
    (ht : 0 < t) :
    ∫⁻ s in {s | t ≤ s ∧ s - t ∈ N}, wt s * decay w (s - t)
      ≤ J * ENNReal.ofReal ((t ^ 2)⁻¹ + t⁻¹ * v₀⁻¹) := by
  have h1 : {s | t ≤ s ∧ s - t ∈ N}
      ⊆ ⋃ j : ℕ, (fun s => s - t) ⁻¹' (N ∩ Set.Ico (j * v₀) ((j + 1) * v₀)) := by
    rintro s ⟨hs, hsN⟩
    have h2 : 0 ≤ (s - t) / v₀ := div_nonneg (by linarith) hv.le
    refine Set.mem_iUnion.2 ⟨⌊(s - t) / v₀⌋₊, hsN, ?_, ?_⟩
    · exact (le_div_iff₀ hv).1 (Nat.floor_le h2)
    · exact (div_lt_iff₀ hv).1 (Nat.lt_floor_add_one _)
  have h3 : ∀ j : ℕ, ∫⁻ s in (fun s => s - t) ⁻¹' (N ∩ Set.Ico (j * v₀) ((j + 1) * v₀)),
      wt s * decay w (s - t) ≤ J * ENNReal.ofReal (((t + j * v₀) ^ 2)⁻¹) := fun j => by
    obtain ⟨a, ha⟩ := hN j
    have hj : 0 < t + j * v₀ := by positivity
    have h4 : (fun s => s - t) ⁻¹' (N ∩ Set.Ico (j * v₀) ((j + 1) * v₀))
        ⊆ Set.Icc (a + t) (a + 1 + t) ∩ Set.Ici (t + j * v₀) := fun s hs => by
      have h5 := ha hs
      have h6 := hs.2.1
      exact ⟨⟨by linarith [h5.1], by linarith [h5.2]⟩, by simp only [Set.mem_Ici]; linarith⟩
    calc _ ≤ ∫⁻ s in Set.Icc (a + t) (a + 1 + t) ∩ Set.Ici (t + j * v₀),
            wt s * decay w (s - t) := lintegral_mono_set h4
      _ ≤ ∫⁻ s in Set.Icc (a + t) (a + 1 + t) ∩ Set.Ici (t + j * v₀),
            ENNReal.ofReal (((t + j * v₀) ^ 2)⁻¹) * decay w (s - t) := by
          refine setLIntegral_mono' (measurableSet_Icc.inter measurableSet_Ici) fun s hs => ?_
          refine mul_le_mul_left (ENNReal.ofReal_le_ofReal (inv_anti₀ (by positivity) ?_)) _
          exact pow_le_pow_left₀ hj.le hs.2 2
      _ ≤ ∫⁻ s in Set.Icc (a + t) (a + 1 + t),
            ENNReal.ofReal (((t + j * v₀) ^ 2)⁻¹) * decay w (s - t) :=
          lintegral_mono_set Set.inter_subset_left
      _ = ENNReal.ofReal (((t + j * v₀) ^ 2)⁻¹) * ∫⁻ v in Set.Icc a (a + 1), decay w v := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          congr 1
          rw [← lintegral_indicator measurableSet_Icc, ← lintegral_indicator measurableSet_Icc,
            ← lintegral_sub_right_eq_self ((Set.Icc a (a + 1)).indicator (decay w)) t]
          refine lintegral_congr fun s => ?_
          by_cases h : s ∈ Set.Icc (a + t) (a + 1 + t)
          · have h' : s - t ∈ Set.Icc a (a + 1) := ⟨by linarith [h.1], by linarith [h.2]⟩
            rw [Set.indicator_of_mem h, Set.indicator_of_mem h']
          · have h' : s - t ∉ Set.Icc a (a + 1) := fun h' =>
              h ⟨by linarith [h'.1], by linarith [h'.2]⟩
            rw [Set.indicator_of_notMem h, Set.indicator_of_notMem h']
      _ ≤ _ := by rw [mul_comm]; exact mul_le_mul_left (hJ a) _
  calc _ ≤ ∫⁻ s in ⋃ j : ℕ, (fun s => s - t) ⁻¹' (N ∩ Set.Ico (j * v₀) ((j + 1) * v₀)),
          wt s * decay w (s - t) := lintegral_mono_set h1
    _ ≤ ∑' j : ℕ, ∫⁻ s in (fun s => s - t) ⁻¹' (N ∩ Set.Ico (j * v₀) ((j + 1) * v₀)),
          wt s * decay w (s - t) := lintegral_iUnion_le _ _
    _ ≤ ∑' j : ℕ, J * ENNReal.ofReal (((t + j * v₀) ^ 2)⁻¹) := ENNReal.tsum_le_tsum h3
    _ = J * ∑' j : ℕ, ENNReal.ofReal (((t + j * v₀) ^ 2)⁻¹) := ENNReal.tsum_mul_left
    _ ≤ _ := by
        refine mul_le_mul_right (ENNReal.tsum_le_of_sum_range_le fun m => ?_) _
        rw [← ENNReal.ofReal_sum_of_nonneg fun j _ => by positivity]
        exact ENNReal.ofReal_le_ofReal (sum_inv_sq_le ht hv m)

/-- The shape of (5.5) and (5.6): clusters of near differences, and a uniform bound `δ` for the
kernel at the other differences. -/
theorem energy_le_of_cluster (w : Fin n → ℝ) {G : Set ℝ} (hG : MeasurableSet G)
    (hG0 : ∀ t ∈ G, 0 < t) {J δ : ENNReal} (hJt : J ≠ ⊤)
    (hJ : ∀ a, ∫⁻ v in Set.Icc a (a + 1), decay w v ≤ J) {v₀ : ℝ} (hv : 0 < v₀) {N : Set ℝ}
    (hN : ∀ j : ℕ, ∃ a, N ∩ Set.Ico (j * v₀) ((j + 1) * v₀) ⊆ Set.Icc a (a + 1))
    (hδ : ∀ t ∈ G, ∀ s ∈ G, t ≤ s → s - t ∉ N → decay w (s - t) ≤ δ) :
    energy w G ≤ 2 * (J * ∫⁻ t in G, wt t * ENNReal.ofReal ((t ^ 2)⁻¹ + t⁻¹ * v₀⁻¹))
      + 2 * ((∫⁻ t in G, wt t) * ((∫⁻ s in G, wt s) * δ)) := by
  refine (energy_le_two_mul w G).trans ?_
  rw [← mul_add]
  refine mul_le_mul_right ?_ _
  have hwt : ∀ t, wt t ≠ ⊤ := fun t => ENNReal.ofReal_ne_top
  have h1 : ∀ t ∈ G, ∫⁻ s in G ∩ Set.Ici t, wt t * (wt s * decay w (s - t))
      ≤ J * (wt t * ENNReal.ofReal ((t ^ 2)⁻¹ + t⁻¹ * v₀⁻¹))
        + wt t * ((∫⁻ s in G, wt s) * δ) := fun t ht => by
    rw [lintegral_const_mul' _ _ (hwt t), mul_left_comm, ← mul_add]
    refine mul_le_mul_right ?_ _
    have hwm := measurable_wt
    have hdm := (continuous_decay w).measurable
    calc ∫⁻ s in G ∩ Set.Ici t, wt s * decay w (s - t)
        ≤ ∫⁻ s in {s | t ≤ s ∧ s - t ∈ N} ∪ (G ∩ (Set.Ici t ∩ {s | s - t ∉ N})),
            wt s * decay w (s - t) := by
          refine lintegral_mono_set fun s hs => ?_
          by_cases h : s - t ∈ N
          · exact Or.inl ⟨hs.2, h⟩
          · exact Or.inr ⟨hs.1, hs.2, h⟩
      _ ≤ (∫⁻ s in {s | t ≤ s ∧ s - t ∈ N}, wt s * decay w (s - t))
            + ∫⁻ s in G ∩ (Set.Ici t ∩ {s | s - t ∉ N}), wt s * decay w (s - t) :=
          lintegral_union_le _ _ _
      _ ≤ _ := by
          refine add_le_add (lintegral_cluster_le w hJ hv hN (hG0 t ht)) ?_
          refine (setLIntegral_mono (g := fun s => wt s * δ) (hwm.mul_const _)
            fun s hs => ?_).trans ?_
          · exact mul_le_mul_right (hδ t ht s hs.1 hs.2.1 hs.2.2) _
          · refine (lintegral_mono_set Set.inter_subset_left).trans_eq ?_
            exact lintegral_mul_const _ hwm
  have h2 : Measurable fun t : ℝ => J * (wt t * ENNReal.ofReal ((t ^ 2)⁻¹ + t⁻¹ * v₀⁻¹)) := by
    have := measurable_wt
    fun_prop
  refine (setLIntegral_mono' hG h1).trans_eq ?_
  rw [lintegral_add_left h2, lintegral_const_mul' _ _ hJt, lintegral_mul_const _ measurable_wt]

/-- The crude bound (5.5). -/
theorem energy_crude_le (w : Fin n → ℝ) {G : Set ℝ} (hG : MeasurableSet G) {M : ℝ}
    (hM : 1 / 2 ≤ M) (hGM : G ⊆ Set.Ici M) {J : ENNReal} (hJt : J ≠ ⊤)
    (hJ : ∀ a, ∫⁻ v in Set.Icc a (a + 1), decay w v ≤ J) :
    energy w G ≤ J * ENNReal.ofReal (3 * (M ^ 2)⁻¹) := by
  have hM0 : 0 < M := by linarith
  have h1 := energy_le_of_cluster w hG (fun t ht => hM0.trans_le (hGM ht)) (δ := 0) hJt hJ
    (v₀ := 1) one_pos (N := Set.univ)
    (fun j => ⟨j, fun v hv => ⟨by linarith [hv.2.1], by linarith [hv.2.2]⟩⟩)
    (fun t _ s _ _ h => absurd (Set.mem_univ _) h)
  simp only [mul_zero, add_zero] at h1
  refine h1.trans ?_
  rw [mul_left_comm]
  refine mul_le_mul_right ?_ _
  calc 2 * ∫⁻ t in G, wt t * ENNReal.ofReal ((t ^ 2)⁻¹ + t⁻¹ * 1⁻¹)
      ≤ 2 * ∫⁻ t in Set.Ioi M, ENNReal.ofReal 3 * ENNReal.ofReal ((t ^ (1 + 2))⁻¹) := by
        refine mul_le_mul_right ?_ _
        rw [restrict_Ioi_eq_restrict_Ici]
        refine (lintegral_mono_set hGM).trans (setLIntegral_mono' measurableSet_Ici fun t ht => ?_)
        have ht0 : 0 < t := hM0.trans_le ht
        have ht1 : 1 / 2 ≤ t := hM.trans ht
        rw [wt, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by norm_num)]
        refine ENNReal.ofReal_le_ofReal ?_
        rw [inv_one, mul_one]
        have h2 : (t ^ 2)⁻¹ ≤ 2 * t⁻¹ := by
          rw [inv_le_iff_one_le_mul₀ (by positivity)]
          field_simp
          linarith
        calc (t ^ 2)⁻¹ * ((t ^ 2)⁻¹ + t⁻¹) ≤ (t ^ 2)⁻¹ * (3 * t⁻¹) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
          _ = 3 * (t ^ (1 + 2))⁻¹ := by field_simp
    _ = _ := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_inv_pow_Ioi hM0 1,
          show (2 : ENNReal) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
          ← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        norm_num
        ring

/-! ## The first near-recurrence -/

theorem exists_recurrence (w : Fin n → ℝ) (M e : ℝ) :
    ∃ v₀ : ℝ, 1 ≤ v₀ ∧ (v₀ ≤ M → dev w v₀ ≤ e) ∧
      ∀ v ∈ Set.Icc 0 M, dev w v ≤ e → v < v₀ → v < 1 := by
  set R := Set.Icc 1 M ∩ {v | dev w v ≤ e} with hR
  have hc : IsCompact R := isCompact_Icc.inter_right (isClosed_le (continuous_dev w)
    continuous_const)
  rcases R.eq_empty_or_nonempty with h | h
  · refine ⟨max 1 M + 1, by linarith [le_max_left 1 M],
      fun h' => by linarith [le_max_right 1 M], fun v hv hve _ => ?_⟩
    by_contra h'
    have : v ∈ R := ⟨⟨not_lt.1 h', hv.2⟩, hve⟩
    rw [h] at this
    exact this
  · have hm := hc.sInf_mem h
    refine ⟨sInf R, hm.1.1, fun _ => hm.2, fun v hv hve hvR => ?_⟩
    by_contra h'
    exact absurd (csInf_le hc.bddBelow (⟨⟨not_lt.1 h', hv.2⟩, hve⟩ : v ∈ R)) (not_le.2 hvR)

/-- The classes of near-recurrent differences in Section 5.3. -/
theorem cluster_subset (w : Fin n → ℝ) {M e v₀ : ℝ} (hv : ∀ v ∈ Set.Icc 0 M, dev w v ≤ 4 * e →
    v < v₀ → v < 1) (j : ℕ) :
    ∃ a, {v | v ∈ Set.Icc 0 M ∧ dev w v ≤ e} ∩ Set.Ico (j * v₀) ((j + 1) * v₀)
      ⊆ Set.Icc a (a + 1) := by
  set C := {v | v ∈ Set.Icc 0 M ∧ dev w v ≤ e} ∩ Set.Ico (j * v₀) ((j + 1) * v₀) with hC
  have hb : BddBelow C := ⟨0, fun v hv => hv.1.1.1⟩
  refine ⟨sInf C, fun y hy => ⟨csInf_le hb hy, ?_⟩⟩
  have h1 : y - 1 ≤ sInf C := by
    refine le_csInf ⟨y, hy⟩ fun x hx => ?_
    by_contra h
    have h2 : 1 < y - x := by linarith [not_le.1 h]
    have h3 := dev_sub_le w y x
    have h4 := hv (y - x) ⟨by linarith, by linarith [hy.1.1.2, hx.1.1.1]⟩
      (by linarith [hy.1.2, hx.1.2]) (by nlinarith [hy.2.2, hx.2.1])
    linarith
  linarith

end ContinuousWeightReluGramSqrtLaw
