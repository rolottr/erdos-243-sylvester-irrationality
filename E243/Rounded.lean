import E243.Modular

namespace E243
open Filter Topology
noncomputable section

/-- An observable condition involving just two consecutive digits and p/q.
It permits either tie convention, and even errors as large as one unit. -/
def Rounded (a : ℕ → ℕ) (n p q : ℕ) : Prop :=
  0 < q ∧ q ≤ a n ∧ p.Coprime q ∧
  ((q : ℤ) * (a (n+1) + (a n : ℤ) - 1) - p * (a n : ℤ)^2).natAbs ≤ q

namespace Hyp
variable {a : ℕ → ℕ} {n : ℕ}

theorem small_num_sq (h : Hyp a) : ∀ᶠ n in atTop, 10 * num a n ^ 2 < a n := by
  have grow : ∀ᶠ n in atTop,
      raw a n < 2 * num a n ∧ num a (n+1) ≤ 2 * num a n ∧ 8 * a n ≤ a (n+1) := by
    filter_upwards [h.small 1,h.bound,h.mono.tendsto_atTop.eventually (eventually_ge_atTop 16),
      eventually_gt_atTop 0] with n hm hb ha hn
    have hu : raw a n < 2 * num a n := by unfold mag jump at hm; omega
    refine ⟨hu, ?_, ?_⟩
    · have h1 := Nat.le_mul_of_pos_left (num a (n+1)) (h.cancel_pos hn)
      rw [(h.update hn).1] at h1
      omega
    · have hs : a n ^ 2 ≤ 2 * a (n+1) := by exact_mod_cast hb.1
      nlinarith
  obtain ⟨N,hN⟩ := eventually_atTop.1 (grow.and (eventually_gt_atTop 0))
  have aux : ∀ k : ℕ, num a (N+k)^2 ≤ 4^k * num a N ^ 2 ∧ (k+1) * 4^k ≤ a (N+k) := by
    intro k
    induction k with
    | zero =>
      have := h.pos (hN N le_rfl).2
      simpa
    | succ k ih =>
      have hg := (hN (N+k) (by omega)).1
      rw [← Nat.add_assoc, pow_succ (4:ℕ) k]
      constructor
      · have hsq := Nat.pow_le_pow_left hg.2.1 2
        nlinarith [ih.1]
      · nlinarith [ih.2,hg.2.2, Nat.zero_le (k * 4^k)]
  filter_upwards [eventually_ge_atTop (N + 10 * num a N ^ 2)] with n hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show N ≤ n by omega)
  have hk : 10 * num a N ^ 2 < k+1 := by omega
  have hh := Nat.mul_lt_mul_of_pos_right hk (show 0 < 4^k by positivity)
  obtain ⟨h1,h2⟩ := aux k
  nlinarith

theorem small_raw (h : Hyp a) : ∀ᶠ n in atTop, 2 * raw a n < a n := by
  filter_upwards [h.small_num_sq,h.small 1] with n hn hm
  have ht : raw a n < 2 * num a n := by unfold mag jump at hm; omega
  nlinarith [h.num_pos n]

theorem rounded_tail (h : Hyp a) :
    ∀ᶠ n in atTop, Rounded a n (num a n) (raw a n) := by
  filter_upwards [h.small_raw, (tendsto_add_atTop_nat 1).eventually (h.small 1),
    eventually_gt_atTop 0] with n hr hs hn
  refine ⟨h.raw_pos hn, by omega, h.raw_coprime hn, ?_⟩
  have he := h.transport hn
  unfold defect jump at he
  have he' : (raw a n : ℤ) * (a (n+1) + (a n : ℤ) - 1) - num a n * (a n : ℤ)^2 =
      (cancel a n : ℤ) * jump a (n+1) := by
    unfold jump
    rw [he]
    ring
  rw [he',Int.natAbs_mul,Int.natAbs_natCast,← (h.update hn).1]
  rw [one_mul] at hs
  exact Nat.mul_le_mul_left _ hs.le

theorem rounded_unique (h : Hyp a) :
    ∀ᶠ n in atTop, ∀ p q, Rounded a n p q → p = num a n ∧ q = raw a n := by
  filter_upwards [h.rounded_tail,h.small_raw] with n ht hsmall
  intro p q hp
  obtain ⟨htp,_,hcpu,heu⟩ := ht
  obtain ⟨hqp,hqa,hcp,hep⟩ := hp
  let B := (a (n+1) : ℤ) + a n - 1
  let F := fun (p q : ℕ) => (q : ℤ) * B - (p : ℤ) * (a n : ℤ)^2
  let D := (raw a n : ℤ) * p - (q : ℤ) * num a n
  have eq : D * (a n : ℤ)^2 =
      (q : ℤ) * F (num a n) (raw a n) - (raw a n : ℤ) * F p q := by
    unfold F D
    ring
  have hb : (D * (a n : ℤ)^2).natAbs < (a n)^2 := by
    rw [eq]
    refine lt_of_le_of_lt (Int.natAbs_sub_le _ _) ?_
    rw [Int.natAbs_mul,Int.natAbs_natCast,Int.natAbs_mul,Int.natAbs_natCast]
    have h1 := Nat.mul_le_mul_left q heu
    have h2 := Nat.mul_le_mul_left (raw a n) hep
    change q * (F (num a n) (raw a n)).natAbs ≤ _ at h1
    change raw a n * (F p q).natAbs ≤ _ at h2
    have h3 := Nat.mul_lt_mul_of_pos_right hsmall hqp
    have h4 := Nat.mul_le_mul_left (a n) hqa
    nlinarith
  have hz : D = 0 := by
    rw [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at hb
    by_contra he
    have hpos : 0 < D.natAbs := by omega
    exact hb.not_ge (Nat.le_mul_of_pos_left _ hpos)
  have hcross : raw a n * p = q * num a n := by
    unfold D at hz
    exact_mod_cast sub_eq_zero.mp hz
  have hq : q = raw a n := by
    apply Nat.dvd_antisymm
    · apply hcp.symm.dvd_of_dvd_mul_right
      rw [hcross]
      exact dvd_mul_right _ _
    · apply hcpu.symm.dvd_of_dvd_mul_right
      rw [← hcross]
      exact dvd_mul_right _ _
  rw [hq] at hcross
  exact ⟨Nat.eq_of_mul_eq_mul_left htp hcross, hq⟩

end Hyp

/-- A criterion on consecutive digits alone. The p/q can vary arbitrarily
subject to the displayed approximation, reduction and gap conditions. -/
theorem erdos_243_of_rounded (a : ℕ → ℕ) (ha₀ : StrictMono a)
    (ha₁ : Tendsto (fun n ↦ (a n : ℝ) / a (n - 1) ^ 2) atTop (𝓝 1))
    (ha₂ : Summable ((1 : ℚ) / a ·)) (p q : ℕ → ℕ)
    (hr : ∀ᶠ n in atTop, Rounded a n (p n) (q n))
    (hd : ∀ᶠ n in atTop, (q n : ℤ) - p n ∣ (q (n+1) : ℤ) - p (n+1)) :
    ∀ᶠ n in atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 := by
  have h : Hyp a := ⟨ha₀,ha₁,ha₂⟩
  apply h.sylvester_of_dvd
  have he : ∀ᶠ n in atTop, (q n : ℤ) - p n = jump a n := by
    filter_upwards [h.rounded_unique,hr] with n hu hq
    obtain ⟨e,f⟩ := hu _ _ hq
    rw [e,f]
    rfl
  filter_upwards [he,(tendsto_add_atTop_nat 1).eventually he,hd] with n hn hn' hd'
  rwa [hn,hn'] at hd'

end
end E243
