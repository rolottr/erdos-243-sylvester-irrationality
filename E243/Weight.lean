import E243.Record

/-! Digit weights for a localized least-common-multiple criterion. -/
namespace E243
open Filter Topology
noncomputable section

def prior (a : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => Nat.lcm (prior a n) (max 1 (a n))

def weight (a : ℕ → ℕ) (n : ℕ) : ℝ := (prior a n : ℝ) / a n

def level (a : ℕ → ℕ) (n : ℕ) : ℝ :=
  weight a n * (max 0 (invRatio a n - 1))^2

def inner (a : ℕ → ℕ) (n : ℕ) : ℝ :=
  weight a n * ((rise a n : ℝ) / num a n)^2

theorem prior_pos (a : ℕ → ℕ) (n : ℕ) : 0 < prior a n := by
  induction n with
  | zero => simp [prior]
  | succ n ih => exact Nat.lcm_pos ih (by omega)

theorem weight_nonneg (a : ℕ → ℕ) (n : ℕ) : 0 ≤ weight a n := by
  unfold weight
  positivity

namespace Hyp
variable {a : ℕ → ℕ} {n : ℕ}

theorem weight_step (h : Hyp a) (hn : 0 < n) :
    weight a (n+1) ≤ weight a n * invRatio a n := by
  have ha := h.pos hn
  have hp := h.pos (show 0 < n+1 by omega)
  have he : prior a (n+1) ≤ prior a n * a n := by
    rw [prior,max_eq_right ha]
    exact Nat.le_of_dvd (Nat.mul_pos (prior_pos _ _) ha) (Nat.lcm_dvd_mul _ _)
  have hr : (prior a (n+1) : ℝ) ≤ prior a n * (a n : ℝ) := by exact_mod_cast he
  unfold weight invRatio
  field_simp
  exact hr

theorem common_multiple (h : Hyp a) {M : ℕ} (hn : 0 < n)
    (hd : den a n ∣ M) (ha : a n ∣ M) : den a (n+1) ∣ M := by
  obtain ⟨i,hi⟩ := hd
  obtain ⟨j,hj⟩ := ha
  have hv := den_pos a n
  have hw := den_pos a (n+1)
  have hp := h.pos hn
  have e := congrArg (fun x : ℚ => (M:ℚ)*x) (h.split n)
  rw [← h.fraction n, ← h.fraction (n+1)] at e
  have h1 : (M:ℚ) = den a n * (i:ℚ) := by exact_mod_cast hi
  have h2 : (M:ℚ) = a n * (j:ℚ) := by exact_mod_cast hj
  change (M:ℚ) * _ = (M:ℚ) * (_ + _) at e
  rw [mul_add] at e
  have e1 : (M:ℚ) * (num a n / (den a n : ℚ)) = i * (num a n : ℚ) := by
    rw [h1]; field_simp
  have e2 : (M:ℚ) * (1 / (a n : ℚ)) = j := by rw [h2]; field_simp
  rw [e1,e2] at e
  have he : i * num a n * den a (n+1) = j * den a (n+1) + M * num a (n+1) := by
    field_simp at e
    exact_mod_cast e
  apply (reduced a (n+1)).symm.dvd_of_dvd_mul_right
  exact (Nat.dvd_add_right (dvd_mul_left _ _)).mp (he ▸ dvd_mul_left _ _)

theorem den_prior (h : Hyp a) (hn : 0 < n) :
    den a n ∣ den a 1 * prior a n := by
  induction n, hn using Nat.le_induction with
  | base => exact dvd_mul_right _ _
  | succ n hn ih =>
    rw [prior,max_eq_right (h.pos hn)]
    apply h.common_multiple hn
    · exact ih.trans (mul_dvd_mul_left _ (Nat.dvd_lcm_left _ _))
    · exact dvd_mul_of_dvd_right (Nat.dvd_lcm_right _ _) _

theorem weight_bound (h : Hyp a) :
    ∀ᶠ n in atTop, (num a n : ℝ) ≤ 2 * den a 1 * weight a n := by
  have hv := den_pos a 1
  filter_upwards [eventually_gt_atTop 0,h.small 1,h.mono.tendsto_atTop.eventually
    (eventually_ge_atTop 4)] with n hn hm ha
  have he := Nat.le_of_dvd (Nat.mul_pos hv (prior_pos a n)) (h.den_prior hn)
  have ht : raw a n ≤ 2*num a n := by unfold mag jump at hm; omega
  have hu : num a n * a n ≤ 2 * den a 1 * prior a n := by
    nlinarith [h.raw_eq hn]
  unfold weight
  rw [← mul_div_assoc,le_div_iff₀ (show (0:ℝ) < a n by exact_mod_cast h.pos hn)]
  exact_mod_cast hu


theorem compare (h : Hyp a) (hns : ¬ Sylvester a) :
    ∀ᶠ n in atTop, inner a n ≤ level a n ∧ level a n ≤ 4 * inner a n ∧
      (0 < rise a n → invRatio a n ≤ slope a n ^ 2) := by
  filter_upwards [h.nonzero hns,h.ratio_close,h.small_num_sq,eventually_gt_atTop 0]
    with n hne hclose hs hn
  have hp := h.pos hn
  have hu := h.num_pos n
  have hw := weight_nonneg a n
  have he : 4 / (a n : ℝ) ≤ 1 / (num a n : ℝ) := by
    field_simp
    exact_mod_cast (show 4 * num a n ≤ a n by nlinarith)
  have hlo := hclose.1
  have hhi := hclose.2.trans (add_le_add_right he _)
  unfold inner level
  by_cases hr : 0 < rise a n
  · have ht : num a n < raw a n := by unfold rise at hr; omega
    have hr' : 1 / (num a n : ℝ) ≤ rise a n / (num a n : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hr) (by positivity)
    have hm : slope a n = 1 + rise a n / (num a n : ℝ) := by
      unfold slope rise
      rw [Nat.cast_sub ht.le]
      field_simp
      ring
    let x := (rise a n : ℝ) / num a n
    have heq : slope a n = 1 + x := hm
    have hx : 0 ≤ x := by unfold x; positivity
    have hx1 : x ≤ max 0 (invRatio a n - 1) := le_max_of_le_right (by linarith)
    have hx2 : max 0 (invRatio a n - 1) ≤ 2*x := by
      change 1 / (num a n : ℝ) ≤ x at hr'
      exact max_le (by positivity) (by linarith)
    refine ⟨mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx hx1 2) hw,?_,?_⟩
    · have h2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx2 2) hw
      change weight a n * _ ≤ 4 * (weight a n * x^2)
      nlinarith only [h2]
    · intro _
      change 1 / (num a n : ℝ) ≤ x at hr'
      nlinarith only [hhi,hr',heq,sq_nonneg x]
  · have ht : raw a n + 1 ≤ num a n := by unfold mag jump at hne; unfold rise at hr; omega
    have hh : slope a n + 1 / (num a n : ℝ) ≤ 1 := by
      rw [slope,← add_div,div_le_iff₀ (by positivity),one_mul]
      exact_mod_cast ht
    have hzero : max 0 (invRatio a n - 1) = 0 := max_eq_left (by linarith)
    simp [hzero, Nat.eq_zero_of_not_pos hr]

theorem inner_step (h : Hyp a) (hn : 0 < n)
    (ht : 0 < rise a n → invRatio a n ≤ slope a n ^ 2)
    (he : cancel a n * rise a (n+1) ≤ rise a n) :
    inner a (n+1) ≤ inner a n := by
  have hg := h.cancel_pos hn
  have hw := weight_nonneg a n
  have hu := h.num_pos n
  have hp := h.num_pos (n+1)
  have hraw := h.raw_pos hn
  unfold inner
  by_cases hr : 0 < rise a n
  · have hr' : (rise a (n+1) : ℝ) / num a (n+1) ≤ (rise a n : ℝ) / raw a n := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      exact_mod_cast (show rise a (n+1) * raw a n ≤ rise a n * num a (n+1) by
        rw [← (h.update hn).1]; nlinarith only [Nat.mul_le_mul_right (num a (n+1)) he])
    have hv := (h.weight_step hn).trans (mul_le_mul_of_nonneg_left (ht hr) hw)
    refine (mul_le_mul hv (pow_le_pow_left₀ (by positivity) hr' 2) (by positivity)
      (by positivity)).trans ?_
    unfold slope
    exact le_of_eq (by field_simp)
  · have h0 := Nat.le_mul_of_pos_left (rise a (n+1)) hg
    have h1 : rise a (n+1) = 0 := by omega
    simp [h1,Nat.eq_zero_of_not_pos hr]

end Hyp
end
end E243
