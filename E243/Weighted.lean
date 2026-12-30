import E243.Smooth

/-! A condition in the digits alone allowing sparse one-sided rises. -/
namespace E243
open Filter Topology
noncomputable section

def product (a : ℕ → ℕ) (s k : ℕ) : ℝ :=
  ∏ i ∈ Finset.range k, invRatio a (s+i)

def Weighted (a : ℕ → ℕ) (s : ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
    product a s k * (invRatio a (s+k+1) - invRatio a (s+k)) ≤ ε

namespace Hyp
variable {a : ℕ → ℕ} {s : ℕ}

theorem product_pos (h : Hyp a) (hs : 0 < s) (k : ℕ) : 0 < product a s k := by
  apply Finset.prod_pos
  intro i _
  have := h.pos (show 0 < s+i by omega)
  have := h.pos (show 0 < s+i+1 by omega)
  unfold invRatio
  positivity

theorem raw_product (h : Hyp a) (hs : 0 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ k in atTop, (raw a (s+k) : ℝ) ≤ C * product a s k := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h.ratio_close.and (h.small 1))
  let C := (num a (s+N) : ℝ) / product a s N
  have hc : 0 < C := div_pos (by exact_mod_cast h.num_pos (s+N)) (h.product_pos hs N)
  have aux : ∀ k ≥ N, (num a (s+k) : ℝ) ≤ C * product a s k := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact le_of_eq (div_mul_cancel₀ _ (h.product_pos hs N).ne').symm
    | succ k hk ih =>
      have hn : 0 < s+k := by omega
      have hh := Nat.le_mul_of_pos_left (num a (s+k+1)) (h.cancel_pos hn)
      rw [(h.update hn).1] at hh
      have he : product a s (k+1) = product a s k * invRatio a (s+k) :=
        Finset.prod_range_succ _ _
      rw [← Nat.add_assoc,he,← mul_assoc]
      have hp := h.num_pos (s+k)
      calc
        _ ≤ (raw a (s+k) : ℝ) := by exact_mod_cast hh
        _ = (num a (s+k) : ℝ) * slope a (s+k) := by unfold slope; field_simp
        _ ≤ _ := mul_le_mul ih (hN (s+k) (by omega)).1.1 (by unfold slope; positivity)
          (mul_pos hc (h.product_pos hs k)).le
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop N] with k hk
  have hm := (hN (s+k) (by omega)).2
  have hu : raw a (s+k) < 2 * num a (s+k) := by unfold mag jump at hm; omega
  have hh : (raw a (s+k) : ℝ) < 2 * num a (s+k) := by exact_mod_cast hu
  linarith [aux k hk]

theorem weighted_accel (h : Hyp a) (hs : 0 < s) (hns : ¬ Sylvester a)
    (hw : Weighted a s) : Accel a 2 := by
  obtain ⟨C,hC,hb⟩ := h.raw_product hs
  have hh : ∀ᶠ k in atTop, (2:ℝ) * raw a (s+k) *
      (slope a (s+k+1) - slope a (s+k)) + 1 ≤ 2 := by
    filter_upwards [hb,hw (1/(4*C)) (by positivity),
      eventually_ge_atTop s, (tendsto_add_atTop_nat s).eventually h.small_num_sq,
      (tendsto_add_atTop_nat s).eventually (h.small 1),
      (tendsto_add_atTop_nat s).eventually ((h.num_escape hns).eventually (eventually_ge_atTop 4)),
      (tendsto_add_atTop_nat s).eventually h.ratio_close,
      (tendsto_add_atTop_nat s).eventually ((tendsto_add_atTop_nat 1).eventually h.ratio_close)]
      with k hct hw' _ hsq hm hu h0 h1
    rw [add_comm k s] at hsq hm hu h0 h1
    have hc : (raw a (s+k) : ℝ) *
        (invRatio a (s+k+1) - invRatio a (s+k)) ≤ 1/4 := by
      by_cases he : invRatio a (s+k+1) - invRatio a (s+k) ≤ 0
      · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) he) (by norm_num)
      · have hb' := mul_le_mul_of_nonneg_right hct (le_of_not_ge he)
        rw [le_div_iff₀ (by positivity)] at hw'
        nlinarith only [hb',hw']
    have hrt : raw a (s+k) < 2 * num a (s+k) := by unfold mag jump at hm; omega
    have he : 16 * raw a (s+k) ≤ a (s+k) := by nlinarith
    have he' : (16:ℝ) * raw a (s+k) ≤ a (s+k) := by exact_mod_cast he
    have ha := h.pos (show 0 < s+k by omega)
    have hle : (raw a (s+k) : ℝ) * (4 / (a (s+k) : ℝ)) ≤ 1/4 := by
      field_simp
      linarith
    have hv : slope a (s+k+1) - slope a (s+k) ≤
        (invRatio a (s+k+1) - invRatio a (s+k)) + 4 / (a (s+k) : ℝ) := by
      linarith [h0.2,h1.1]
    linarith [mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (raw a (s+k)) : (0:ℝ) ≤ _)]
  obtain ⟨N,hN⟩ := eventually_atTop.1 hh
  filter_upwards [eventually_ge_atTop (s+N)] with n hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show s ≤ n by omega)
  simpa using hN k (by omega)

end Hyp

/-- If the lower quadratic envelope vanishes, a counterexample requires
positive rises in the inverse ratio at least on the inverse-product scale. -/
theorem erdos_243_of_weighted_subquadratic (a : ℕ → ℕ) (ha₀ : StrictMono a)
    (ha₁ : Tendsto (fun n ↦ (a n : ℝ) / a (n - 1) ^ 2) atTop (𝓝 1))
    (ha₂ : Summable ((1 : ℚ) / a ·)) (s : ℕ) (hs : 0 < s)
    (hw : ∀ ε : ℝ, 0 < ε → ∀ᶠ k in atTop,
      product a s k * (invRatio a (s+k+1) - invRatio a (s+k)) ≤ ε)
    (hp : ∀ C : ℝ, 0 < C → ∃ᶠ k in atTop, C * product a s k < (k : ℝ)^2) :
    ∀ᶠ n in atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 := by
  have h : Hyp a := ⟨ha₀,ha₁,ha₂⟩
  by_contra hns
  obtain ⟨C,hC,hb⟩ := h.quadratic_product hns (by decide : 0 < 2)
    (h.weighted_accel hs hns hw) hs
  exact hp C hC (hb.mono fun _ he => not_lt.mpr he)

end
end E243
