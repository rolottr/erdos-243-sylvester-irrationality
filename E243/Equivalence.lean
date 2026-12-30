import E243.Seed

namespace E243
open Filter Topology
noncomputable section

namespace Hyp
variable {a : ℕ → ℕ}

theorem one_div (h : Hyp a) (n : ℕ) :
    1 / tail a n = (den a n : ℚ) / num a n := by
  rw [← h.fraction n]
  rw [_root_.one_div, inv_div]

theorem from_lock (h : Hyp a) (hl : SeedLock) : Sylvester a := by
  by_contra hs
  have ht : Tendsto (tail a) atTop (𝓝 0) := tendsto_sum_nat_add (fun n => (1:ℚ) / a n)
  have he : ∀ᶠ n in atTop, digit (tail a n) = a n := by
    filter_upwards [h.deterministic] with n hn
    rw [digit,h.one_div]
    exact hn.symm
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((he.and (h.nonzero hs)).and ((eventually_gt_atTop 0).and
      (ht.eventually_lt_const (show (0:ℚ) < 1/4 by norm_num))))
  have hseed : Seed (tail a N) := ⟨h.tail_pos _,(hN N le_rfl).2.2.le⟩
  have hstate : ∀ k, state (tail a N) k = tail a (k+N) := by
    intro k
    induction k with
    | zero => simp [state]
    | succ k ih =>
      rw [state, ih,(hN (k+N) (by omega)).1.1, show k+1+N = k+N+1 by omega]
      exact sub_eq_iff_eq_add'.mpr (h.split (k+N))
  have hmul : ∀ k, multiplier (tail a N) k = (raw a (k+N) : ℚ) / num a (k+N) := by
    intro k
    obtain ⟨⟨he,_⟩,hp,_⟩ := hN (k+N) (by omega)
    rw [multiplier,digits,hstate,he,h.one_div]
    have hu := h.num_pos (k+N)
    have heq : (raw a (k+N) : ℚ) + den a (k+N) = num a (k+N) * (a (k+N) : ℚ) := by
      exact_mod_cast h.raw_eq hp
    field_simp
    linarith
  have hlim : Tendsto (fun n => (multiplier (tail a N) n : ℝ)) atTop (𝓝 1) := by
    simp only [hmul,Rat.cast_div,Rat.cast_natCast]
    exact h.raw_limit.comp (tendsto_add_atTop_nat N)
  obtain ⟨k,hk⟩ := hl _ hseed hlim
  have hu := h.num_pos (k+N)
  rw [hmul,div_eq_iff (by positivity),one_mul] at hk
  have eq : raw a (k+N) = num a (k+N) := by exact_mod_cast hk
  have hne := (hN (k+N) (by omega)).1.2
  simp [mag,jump,eq] at hne

end Hyp

/-- This biconditional gives a one-rational-seed obstruction. Neither side is
assumed or proved in isolation. The left side transcribes the pinned parent. -/
theorem erdos_243_iff_seed_lock :
    (∀ a : ℕ → ℕ, StrictMono a →
      Tendsto (fun n ↦ (a n : ℝ) / a (n - 1) ^ 2) atTop (𝓝 1) →
      Summable ((1 : ℚ) / a ·) →
      ∀ᶠ n in atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1) ↔ SeedLock := by
  constructor
  · intro ht r h hl
    exact h.hit (ht _ h.mono (h.ratio hl) h.sum.summable)
  · intro hl a h0 h1 h2
    exact Hyp.from_lock ⟨h0,h1,h2⟩ hl

end
end E243
