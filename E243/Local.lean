import E243.Weight

/-! Local upward increments where the weighted square of the positive defect is small. -/
namespace E243
open Filter Topology
noncomputable section

namespace Hyp
variable {a : ℕ → ℕ} {n : ℕ}

theorem localized (h : Hyp a) (hns : ¬ Sylvester a) {η : ℝ}
    (hr : ∀ᶠ n in atTop, level a n < η →
      weight a n * (invRatio a (n+1) - invRatio a n) ≤ 1 / (16 * den a 1)) :
    ∀ᶠ n in atTop, min (η/4) (1 / (4 * (den a 1 : ℝ))) ≤ level a n := by
  let q := (den a 1 : ℝ)
  let c := min (η/4) (1 / (4*q))
  have hq : 0 < q := by unfold q; exact_mod_cast den_pos a 1
  have hstep : ∀ᶠ n in atTop, inner a n < c →
      inner a (n+1) < c ∧ rise a (n+1) ≤ rise a n := by
    filter_upwards [hr,h.weight_bound,h.compare hns,eventually_gt_atTop 0,
      h.small_num_sq,h.small 1,(h.num_escape hns).eventually (eventually_ge_atTop 4),
      h.ratio_close,(tendsto_add_atTop_nat 1).eventually h.ratio_close]
      with n hrl hw hc hn hsq hm hu h0 h1
    intro hi
    have hh := lt_min_iff.mp hi
    have hv : level a n < η := by linarith [hc.2.1,hh.1]
    have hk := hrl hv
    have hp := h.pos hn
    have hnum := h.num_pos n
    have ht : raw a n ≤ 2 * num a n := by unfold mag jump at hm; omega
    have ha : 16 * (raw a n : ℝ) ≤ a n := by
      exact_mod_cast (show 16 * raw a n ≤ a n by nlinarith)
    have hsmall : (raw a n : ℝ) * (4 / (a n : ℝ)) ≤ 1/4 := by field_simp; linarith
    have htw : (raw a n : ℝ) ≤ 4*q * weight a n := by
      have htr : (raw a n : ℝ) ≤ 2 * num a n := by exact_mod_cast ht
      unfold q
      linarith
    have hinc : (raw a n : ℝ) * (invRatio a (n+1) - invRatio a n) ≤ 1/4 := by
      by_cases hle : invRatio a (n+1) - invRatio a n ≤ 0
      · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) hle) (by norm_num)
      change weight a n * _ ≤ 1 / (16*q) at hk
      rw [le_div_iff₀ (by positivity)] at hk
      nlinarith only [hk,mul_le_mul_of_nonneg_right htw (le_of_not_ge hle)]
    have hacc : (2:ℝ) * raw a n * (slope a (n+1) - slope a n) + 1 ≤ 2 := by
      have hv' : slope a (n+1) - slope a n ≤
          (invRatio a (n+1) - invRatio a n) + 4 / (a n : ℝ) := by linarith [h0.2,h1.1]
      linarith [mul_le_mul_of_nonneg_left hv' (Nat.cast_nonneg (raw a n) : (0:ℝ) ≤ _)]
    have hs : 2 * rise a n ^ 2 < num a n := by
      have hb := hh.2
      rw [inner,lt_div_iff₀ (by positivity)] at hb
      change (num a n : ℝ) ≤ 2*q * weight a n at hw
      have hh' : 2 * (num a n : ℝ) * ((rise a n : ℝ) / num a n)^2 < 1 := by
        nlinarith only [hb,mul_le_mul_of_nonneg_right hw (sq_nonneg ((rise a n : ℝ) / num a n))]
      field_simp at hh'
      exact_mod_cast hh'
    have hscale := (h.scaled_small hn hacc hs).1
    exact ⟨(h.inner_step hn hc.2.2 hscale).trans_lt hi,
      (Nat.le_mul_of_pos_left _ (h.cancel_pos hn)).trans hscale⟩
  have hno : ∀ᶠ n in atTop, ¬ inner a n < c := by
    apply h.no_invariant (s := 0) hns
    simpa using hstep
  filter_upwards [hno,h.compare hns] with n hn hc
  exact (le_of_not_gt hn).trans hc.1

end Hyp

/-- Only indices with small weighted positive defect need any control on rises. -/
theorem erdos_243_of_local_lcm (a : ℕ → ℕ) (ha₀ : StrictMono a)
    (ha₁ : Tendsto (fun n ↦ (a n : ℝ) / a (n - 1) ^ 2) atTop (𝓝 1))
    (ha₂ : Summable ((1 : ℚ) / a ·)) (η : ℝ) (hη : 0 < η)
    (hr : ∀ᶠ n in atTop, level a n < η →
      weight a n * (invRatio a (n+1) - invRatio a n) ≤ 1 / (16 * den a 1))
    (hp : ∀ ε : ℝ, 0 < ε → ∃ᶠ n in atTop, level a n < ε) :
    ∀ᶠ n in atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 := by
  have h : Hyp a := ⟨ha₀,ha₁,ha₂⟩
  by_contra hns
  have hq := den_pos a 1
  exact hp _ (by positivity : 0 < min (η/4) (1 / (4 * (den a 1 : ℝ))))
    ((h.localized hns hr).mono fun _ he => not_lt.mpr he)


/-- A version using the digits alone. A positive increment is allowed to be
O((r-1)₊²) plus an error negligible on the lcm scale. -/
theorem erdos_243_of_quadratic_rise (a : ℕ → ℕ) (ha₀ : StrictMono a)
    (ha₁ : Tendsto (fun n ↦ (a n : ℝ) / a (n - 1) ^ 2) atTop (𝓝 1))
    (ha₂ : Summable ((1 : ℚ) / a ·)) (K : ℝ) (hK : 0 < K)
    (hr : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
      weight a n * (invRatio a (n+1) - invRatio a n) ≤ K * level a n + ε)
    (hp : ∀ ε : ℝ, 0 < ε → ∃ᶠ n in atTop, level a n < ε) :
    ∀ᶠ n in atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 := by
  let c : ℝ := 1 / (16 * den a 1)
  have hc : 0 < c := by
    have := den_pos a 1
    unfold c
    positivity
  apply erdos_243_of_local_lcm a ha₀ ha₁ ha₂ (c/2/K) (by positivity) _ hp
  filter_upwards [hr (c/2) (by positivity)] with n hn
  intro hl
  rw [lt_div_iff₀ hK] at hl
  change _ ≤ c
  linarith

end
end E243
