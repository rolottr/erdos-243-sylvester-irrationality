import E243.Chain
import E243.Tail

namespace E243
open Filter Topology
noncomputable section

namespace Hyp
variable {a : ℕ → ℕ} {n : ℕ}

theorem small (h : Hyp a) (K : ℕ) :
    ∀ᶠ n in atTop, K * mag a n < num a n := by
  have lim : Tendsto (fun n => (K : ℝ) * |(raw a n : ℝ) / num a n - 1|) atTop (𝓝 0) := by
    simpa using (h.raw_limit.sub_const 1).abs.const_mul (K : ℝ)
  filter_upwards [lim.eventually_lt_const (show (0:ℝ) < 1 by norm_num)] with n hl
  have hu : (0:ℝ) < num a n := by exact_mod_cast h.num_pos n
  have hm : (mag a n : ℝ) = |(raw a n : ℝ) - num a n| := by
    simp [mag,jump]
  rw [div_sub_one hu.ne', abs_div, abs_of_pos hu, ← hm, ← mul_div_assoc,
    div_lt_iff₀ hu, one_mul] at hl
  exact_mod_cast hl

theorem deterministic (h : Hyp a) :
    ∀ᶠ n in atTop, a n = ⌊(den a n : ℚ) / num a n + 3/2⌋₊ := by
  filter_upwards [h.small 2, eventually_gt_atTop 0] with n hm hn
  have hu := h.num_pos n
  have he : (raw a n : ℚ) + den a n = num a n * (a n : ℚ) := by exact_mod_cast h.raw_eq hn
  unfold mag jump at hm
  have l : num a n < 2 * raw a n := by omega
  have r : 2 * raw a n < 3 * num a n := by omega
  have l' : (num a n : ℚ) < 2 * raw a n := by exact_mod_cast l
  have r' : 2 * (raw a n : ℚ) < 3 * num a n := by exact_mod_cast r
  symm
  apply (Nat.floor_eq_iff (by positivity : 0 ≤ (den a n : ℚ) / num a n + 3/2)).mpr
  constructor <;> field_simp <;> nlinarith

theorem absorb (h : Hyp a) (hn : 0 < n) (hz : mag a n = 0) :
    num a n = 1 ∧ a n = den a n + 1 ∧ num a (n+1) = 1 ∧
    den a (n+1) = den a n * a n := by
  unfold mag jump at hz
  have e : raw a n = num a n := by omega
  have he := h.raw_eq hn
  rw [e] at he
  have hd : num a n ∣ den a n := by
    apply (Nat.dvd_add_iff_right (dvd_refl _)).mpr
    rw [he]
    exact dvd_mul_right _ _
  have hu := (reduced a n).eq_one_of_dvd hd
  rw [hu, one_mul] at he
  have hg : cancel a n = 1 := by simp [cancel,e,hu]
  obtain ⟨hm,hv⟩ := h.update hn
  rw [hg, one_mul, e, hu] at hm
  rw [hg, one_mul] at hv
  exact ⟨hu, by omega, hm, hv⟩

theorem nonzero (h : Hyp a) (hs : ¬ Sylvester a) : ∀ᶠ n in atTop, 0 < mag a n := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h.small 1)
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop 0] with n hn hn'
  by_contra! hz
  apply hs
  have zero : ∀ i ≥ n, mag a i = 0 := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => omega
    | succ i hi ih =>
      have hnext := (h.absorb (by omega : 0 < i) ih).2.2.1
      have := hN (i+1) (by omega)
      omega
  filter_upwards [eventually_gt_atTop n] with i hi
  have hprev := h.absorb (show 0 < i-1 by omega) (zero (i-1) (by omega))
  rw [Nat.sub_add_cancel (by omega : 1 ≤ i)] at hprev
  have hnow := h.absorb (show 0 < i by omega) (zero i (by omega))
  rw [hnow.2.1, hprev.2.2.2, hprev.2.1, pow_two]
  rw [add_mul (den a (i-1)) 1, one_mul, Nat.add_sub_cancel]

theorem num_escape (h : Hyp a) (hs : ¬ Sylvester a) : Tendsto (num a) atTop atTop := by
  refine tendsto_atTop.2 fun K => ?_
  filter_upwards [h.nonzero hs, h.small K] with i hi hj
  exact (Nat.le_mul_of_pos_right _ hi).trans hj.le

theorem bounded_subsequence (h : Hyp a) {M : ℕ}
    (hb : ∃ᶠ n in atTop, num a n ≤ M) : Sylvester a := by
  by_contra hs
  exact hb ((h.num_escape hs).eventually (eventually_gt_atTop M) |>.mono
    fun _ hi => not_le.mpr hi)

theorem scale_escape (h : Hyp a) (hs : ¬ Sylvester a) :
    Tendsto (Chain.x (num a) (mag a)) atTop atTop := by
  refine tendsto_atTop.2 fun K => ?_
  filter_upwards [h.nonzero hs, h.small K] with i hi hj
  exact (Nat.le_div_iff_mul_le hi).2 hj.le

theorem raw_coprime (h : Hyp a) (hn : 0 < n) :
    (num a n).Coprime (raw a n) := by
  let m := (num a n).gcd (raw a n)
  have h1 : m ∣ num a n := Nat.gcd_dvd_left _ _
  have h2 : m ∣ raw a n := Nat.gcd_dvd_right _ _
  have h3 : m ∣ den a n := by
    apply (Nat.dvd_add_iff_right h2).mpr
    rw [h.raw_eq hn]
    exact dvd_mul_of_dvd_left h1 _
  exact (Nat.Coprime.of_dvd h1 h3 (reduced a n)).eq_one_of_dvd (dvd_refl _)

theorem jump_coprime (h : Hyp a) (hn : 0 < n) : (mag a n).Coprime (raw a n) := by
  have hc := h.raw_coprime hn
  let m := (mag a n).gcd (raw a n)
  have h1 : m ∣ mag a n := Nat.gcd_dvd_left _ _
  have h2 : m ∣ raw a n := Nat.gcd_dvd_right _ _
  have h3 : m ∣ num a n := by
    unfold mag jump at h1
    have he : raw a n = num a n + ((raw a n : ℤ) - num a n).natAbs ∨
        num a n = raw a n + ((raw a n : ℤ) - num a n).natAbs := by omega
    rcases he with e | e
    · exact (Nat.dvd_add_iff_left h1).mpr (e ▸ h2)
    · rw [e]
      exact dvd_add h2 h1
  exact (Nat.Coprime.of_dvd h3 h2 hc).eq_one_of_dvd (dvd_refl _)

/-- The nonzero ratios of absolute jumps may have a fixed common denominator B.
The unreduced magnitudes must be nondecreasing. -/
theorem sylvester_of_fractional (h : Hyp a) (B : ℕ) (hB : 0 < B)
    (hd : ∀ᶠ n in atTop, mag a n ∣ B * mag a (n+1))
    (hmagn : ∀ᶠ n in atTop, mag a n ≤ cancel a n * mag a (n+1)) :
    Sylvester a := by
  by_contra hs
  let k := fun i => (B * mag a (i+1)) / mag a i
  have lim := h.scale_escape hs
  have ev : ∀ᶠ i in atTop, Step a (num a) (den a) (cancel a) (mag a) k B i := by
    filter_upwards [hd, hmagn, h.nonzero hs, (tendsto_add_atTop_nat 1).eventually (h.nonzero hs),
      eventually_gt_atTop 0, h.mono.tendsto_atTop.eventually (eventually_gt_atTop 1)]
      with i hi hsize hm hm' hp ha
    have hf : B * mag a (i+1) = k i * mag a i := (Nat.div_mul_cancel hi).symm
    obtain ⟨htu,htv⟩ := h.update hp
    have eq : cancel a i * k i * mag a i = B * (cancel a i * mag a (i+1)) := by
      rw [mul_assoc, ← hf, mul_left_comm]
    refine ⟨ha, reduced a i, htv, ?_, h.cancel_pos hp, hm, ?_, hB,hf,?_,?_,?_⟩
    · rw [htu, h.raw_eq hp]
    · have hpos := Nat.mul_pos hB hm'
      exact Nat.pos_of_ne_zero fun e => by rw [e,zero_mul] at hf; omega
    · apply Nat.le_of_mul_le_mul_right _ hm
      rw [eq]
      exact Nat.mul_le_mul_left _ hsize
    · intro heq
      rw [heq] at eq
      have hh := Nat.eq_of_mul_eq_mul_left hB eq
      have hcop := Nat.Coprime.of_dvd_right (show cancel a i ∣ raw a i from
        Nat.gcd_dvd_left _ _) (h.jump_coprime hp)
      have hg := hcop.symm.eq_one_of_dvd (show cancel a i ∣ mag a i by rw [hh]; exact dvd_mul_right _ _)
      rw [hg, one_mul] at hh
      exact ⟨hg, hh.symm⟩
    · rw [htu]
      unfold mag jump
      omega
  obtain ⟨N,hN⟩ := eventually_atTop.1
    (ev.and (lim.eventually (eventually_ge_atTop (3*B*(B+1)))))
  exact Chain.impossible (N := N) (fun i hi => (hN i hi).1) (fun i hi => (hN i hi).2) lim

theorem sylvester_of_dvd (h : Hyp a)
    (hd : ∀ᶠ n in atTop, jump a n ∣ jump a (n+1)) : Sylvester a := by
  by_contra hs
  apply hs
  apply h.sylvester_of_fractional 1 (by decide)
  · filter_upwards [hd] with n he
    rw [one_mul]
    exact Int.natAbs_dvd_natAbs.mpr he
  · filter_upwards [hd,(tendsto_add_atTop_nat 1).eventually (h.nonzero hs),
      eventually_gt_atTop 0] with n he hp hn
    exact (Nat.le_of_dvd hp (Int.natAbs_dvd_natAbs.mpr he)).trans
      (Nat.le_mul_of_pos_left _ (h.cancel_pos hn))

end Hyp

/-- The extra assumption concerns only integer jumps in the reduced rational tails.
Neither the signs nor the sizes of these jumps are restricted. -/
theorem erdos_243_of_jump_dvd (a : ℕ → ℕ) (ha₀ : StrictMono a)
    (ha₁ : Tendsto (fun n ↦ (a n : ℝ) / a (n - 1) ^ 2) atTop (𝓝 1))
    (ha₂ : Summable ((1 : ℚ) / a ·))
    (hd : ∀ᶠ n in atTop, jump a n ∣ jump a (n+1)) :
    ∀ᶠ n in atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 :=
  Hyp.sylvester_of_dvd ⟨ha₀, ha₁, ha₂⟩ hd

end
end E243
