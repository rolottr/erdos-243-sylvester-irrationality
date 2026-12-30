import Mathlib

/-! Rational tails are indexed *before* removing the digit at the same index. -/
namespace E243
open Filter Topology
noncomputable section

def tail (a : ℕ → ℕ) (n : ℕ) : ℚ := ∑' i : ℕ, (1 : ℚ) / a (i+n)
def num (a : ℕ → ℕ) (n : ℕ) := (tail a n).num.natAbs
def den (a : ℕ → ℕ) (n : ℕ) := (tail a n).den
def raw (a : ℕ → ℕ) (n : ℕ) := num a n * a n - den a n
def cancel (a : ℕ → ℕ) (n : ℕ) := Nat.gcd (raw a n) (den a n * a n)
def jump (a : ℕ → ℕ) (n : ℕ) : ℤ := (raw a n : ℤ) - num a n
def mag (a : ℕ → ℕ) (n : ℕ) := (jump a n).natAbs
def Sylvester (a : ℕ → ℕ) := ∀ᶠ n in atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1

structure Hyp (a : ℕ → ℕ) : Prop where
  mono : StrictMono a
  ratio : Tendsto (fun n ↦ (a n : ℝ) / a (n - 1) ^ 2) atTop (𝓝 1)
  summable : Summable ((1 : ℚ) / a ·)

variable {a : ℕ → ℕ} {n : ℕ}

theorem den_pos (a : ℕ → ℕ) (n : ℕ) : 0 < den a n := (tail a n).den_pos

theorem reduced (a : ℕ → ℕ) (n : ℕ) : (num a n).Coprime (den a n) :=
  (tail a n).reduced

namespace Hyp

theorem pos (h : Hyp a) (hn : 0 < n) : 0 < a n := hn.trans_le (h.mono.id_le n)

theorem tail_pos (h : Hyp a) (n : ℕ) : 0 < tail a n := by
  have hs := (summable_nat_add_iff n).mpr h.summable
  apply hs.tsum_pos (fun i => by positivity) 1
  have := h.pos (show 0 < 1 + n by omega)
  positivity

theorem num_pos (h : Hyp a) (n : ℕ) : 0 < num a n := by
  have := Rat.num_pos.mpr (h.tail_pos n)
  unfold num
  omega

theorem fraction (h : Hyp a) (n : ℕ) : (num a n : ℚ) / den a n = tail a n := by
  have hi : ((num a n : ℕ) : ℤ) = (tail a n).num :=
    Int.natAbs_of_nonneg (Rat.num_pos.mpr (h.tail_pos n)).le
  have := Rat.num_div_den (tail a n)
  rw [← hi, Int.cast_natCast] at this
  exact this

theorem split (h : Hyp a) (n : ℕ) : tail a n = 1 / (a n : ℚ) + tail a (n+1) := by
  have hs := ((summable_nat_add_iff n).mpr h.summable).tsum_eq_zero_add
  simpa only [tail, zero_add, add_assoc, add_comm 1 n] using hs

theorem raw_eq (h : Hyp a) (hn : 0 < n) : raw a n + den a n = num a n * a n := by
  have ha := h.pos hn
  have hv := den_pos a n
  have hp := h.tail_pos (n+1)
  have he := h.split n
  rw [← h.fraction n] at he
  have hl : 1 / (a n : ℚ) < num a n / (den a n : ℚ) := by linarith
  rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul] at hl
  have hl' : den a n < num a n * a n := by exact_mod_cast hl
  exact Nat.sub_add_cancel hl'.le

theorem raw_pos (h : Hyp a) (hn : 0 < n) : 0 < raw a n := by
  have he := h.split n
  rw [← h.fraction n] at he
  have hp := h.tail_pos (n+1)
  have ha := h.pos hn
  have hv := den_pos a n
  have hl : 1 / (a n : ℚ) < num a n / (den a n : ℚ) := by linarith
  rw [div_lt_div_iff₀ (by positivity) (by positivity), one_mul] at hl
  exact Nat.sub_pos_of_lt (by exact_mod_cast hl)

theorem cancel_pos (h : Hyp a) (hn : 0 < n) : 0 < cancel a n :=
  Nat.gcd_pos_of_pos_left _ (h.raw_pos hn)

/-- The reduced update, including the exact common factor. -/
theorem update (h : Hyp a) (hn : 0 < n) :
    cancel a n * num a (n+1) = raw a n ∧ cancel a n * den a (n+1) = den a n * a n := by
  have hv := den_pos a n
  have hw := den_pos a (n+1)
  have ha := h.pos hn
  have he := h.split n
  rw [← h.fraction n, ← h.fraction (n+1)] at he
  field_simp at he
  have hn' : num a n * (a n * den a (n+1)) =
      den a n * den a (n+1) + den a n * (a n * num a (n+1)) := by
    exact_mod_cast (show (num a n : ℚ) * (a n * (den a (n+1) : ℚ)) =
      den a n * (den a (n+1) : ℚ) + den a n * (a n * (num a (n+1) : ℚ)) by
      linarith)
  have eq : raw a n * den a (n+1) = den a n * a n * num a (n+1) := by
    have := congrArg (· * den a (n+1)) (h.raw_eq hn)
    nlinarith only [hn', this]
  have dvd : den a (n+1) ∣ den a n * a n := by
    apply (reduced a (n+1)).symm.dvd_of_dvd_mul_right
    rw [← eq]
    exact dvd_mul_left _ _
  obtain ⟨g,hg⟩ := dvd
  have hnum : raw a n = g * num a (n+1) := by
    apply Nat.eq_of_mul_eq_mul_right hw
    rw [eq, hg]
    ring
  have hc : cancel a n = g := by
    unfold cancel
    rw [hnum, hg, mul_comm (den a (n+1)), Nat.gcd_mul_left,
      (reduced a (n+1)).gcd_eq_one, mul_one]
  rw [hc, hnum, hg, mul_comm g (den a (n+1))]
  exact ⟨rfl,rfl⟩

theorem next_ratio (h : Hyp a) :
    Tendsto (fun n ↦ (a (n+1) : ℝ) / (a n : ℝ)^2) atTop (𝓝 1) := by
  simpa [Function.comp_def] using h.ratio.comp (tendsto_add_atTop_nat 1)

theorem bound (h : Hyp a) : ∀ᶠ n in atTop, (a n : ℝ)^2 ≤ 2 * a (n+1) ∧
    2 * (a n : ℝ) ≤ a (n+1) := by
  filter_upwards [h.next_ratio.eventually_const_lt (show (1:ℝ)/2 < 1 by norm_num),
    h.mono.tendsto_atTop.eventually (eventually_ge_atTop 4)] with n hr hn
  have ha : (4 : ℝ) ≤ a n := by exact_mod_cast hn
  rw [lt_div_iff₀ (by positivity)] at hr
  constructor <;> nlinarith

theorem tail_upper (h : Hyp a) : ∀ᶠ n in atTop, (tail a n : ℝ) ≤ 2 / a n := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 h.bound
  have iso : Isometry (fun q : ℚ => (q : ℝ)) := isometry_iff_dist_eq.mpr Rat.dist_cast
  have hlim : Tendsto (fun n => (tail a n : ℝ)) atTop (𝓝 0) := by
    simpa [Function.comp_def, tail] using (iso.continuous.tendsto (0 : ℚ)).comp
      (tendsto_sum_nat_add (fun i => (1 : ℚ) / a i))
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop 0] with n hn hn'
  have aux : ∀ j ≥ n, (tail a n : ℝ) ≤ 2 / a n + ((tail a j : ℝ) - 2 / a j) := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => linarith
    | succ j hj ih =>
      have hj' := h.pos (show 0 < j by omega)
      have hj'' := h.pos (show 0 < j+1 by omega)
      have hs := congrArg (fun q : ℚ => (q : ℝ)) (h.split j)
      simp only [Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_natCast] at hs
      have hb : (2 : ℝ) / a (j+1) ≤ 1 / a j := by
        rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
        exact (hN j (by omega)).2
      have htwo : (2:ℝ) / a j = 1 / (a j : ℝ) + 1 / (a j : ℝ) := by
        rw [← add_div]; norm_num
      rw [htwo] at ih
      linarith
  have ha : Tendsto (fun n => (a n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp h.mono.tendsto_atTop
  have lim := (hlim.sub (ha.const_div_atTop 2)).const_add ((2:ℝ) / a n)
  simpa using ge_of_tendsto lim (eventually_atTop.2 ⟨n,aux⟩)

theorem tail_limit (h : Hyp a) :
    Tendsto (fun n => (tail a n : ℝ) * a n) atTop (𝓝 1) := by
  have ha : Tendsto (fun n => (a n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp h.mono.tendsto_atTop
  have hu : Tendsto (fun n => 1 + 4 / (a n : ℝ)) atTop (𝓝 1) := by
    simpa using (ha.const_div_atTop 4).const_add 1
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have ha' := h.pos hn
    have hp := Rat.cast_pos (K := ℝ) |>.mpr (h.tail_pos (n+1))
    rw [h.split, Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_natCast, add_mul,
      div_mul_cancel₀ _ (by positivity : (a n : ℝ) ≠ 0)]
    exact le_add_of_nonneg_right (by positivity)
  · filter_upwards [h.bound, (tendsto_add_atTop_nat 1).eventually h.tail_upper,
      eventually_gt_atTop 0] with n hb ht hn
    have ha' := h.pos hn
    have ha'' := h.pos (show 0 < n+1 by omega)
    rw [h.split, Rat.cast_add, Rat.cast_div, Rat.cast_one, Rat.cast_natCast, add_mul,
      div_mul_cancel₀ _ (by positivity : (a n : ℝ) ≠ 0)]
    apply add_le_add_right
    refine le_trans (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _)) ?_
    field_simp
    nlinarith [hb.1]

theorem raw_limit (h : Hyp a) :
    Tendsto (fun n => (raw a n : ℝ) / num a n) atTop (𝓝 1) := by
  have lim := ((h.tail_limit.comp (tendsto_add_atTop_nat 1)).div h.next_ratio
    (by norm_num)).div h.tail_limit (by norm_num)
  rw [div_one, div_one] at lim
  apply lim.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have ha := h.pos hn
  have ha' := h.pos (show 0 < n+1 by omega)
  have hu := h.num_pos n
  have hv := den_pos a n
  have hw := h.raw_eq hn
  have he : (raw a n : ℝ) + den a n = num a n * (a n : ℝ) := by exact_mod_cast hw
  have hs : (tail a (n+1) : ℝ) = (num a n : ℝ) / den a n - 1 / a n := by
    have e := (sub_eq_iff_eq_add'.mpr (h.split n))
    rw [← e, ← h.fraction n]
    push_cast
    rfl
  change (tail a (n+1) : ℝ) * a (n+1) / ((a (n+1) : ℝ) / (a n : ℝ)^2) /
      ((tail a n : ℝ) * a n) = (raw a n : ℝ) / num a n
  rw [hs, ← h.fraction n]
  push_cast
  field_simp
  nlinarith

end Hyp
end
end E243
