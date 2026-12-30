import E243.Weighted

/-! A record low of the product divided by k² can start a permanent descent. -/
namespace E243
open Filter Topology
noncomputable section

def rise (a : ℕ → ℕ) (n : ℕ) := raw a n - num a n

def Low (a : ℕ → ℕ) (s A k : ℕ) : Prop :=
  A * num a (s+k) ≤ k^2 ∧ A * rise a (s+k) ≤ k ∧ 2 * rise a (s+k)^2 < num a (s+k)

namespace Hyp
variable {a : ℕ → ℕ} {n K k s : ℕ}

theorem scaled_small (h : Hyp a) (hn : 0 < n)
    (hh : (2:ℝ) * raw a n * (slope a (n+1) - slope a n) + 1 ≤ 2)
    (ht : 2 * rise a n ^ 2 < num a n) :
    cancel a n * rise a (n+1) ≤ rise a n ∧ 2 * rise a (n+1)^2 < num a (n+1) := by
  have hp := h.num_pos n
  have hg := h.cancel_pos hn
  by_cases hu : raw a (n+1) ≤ num a (n+1)
  · have e : rise a (n+1) = 0 := Nat.sub_eq_zero_of_le hu
    simp [e,h.num_pos]
  have hsl := h.signed_step (D := 2) hn (by simpa using hh)
  norm_num at hsl
  have he' : jump a (n+1) = (rise a (n+1) : ℤ) := by unfold jump rise; omega
  have he : 0 ≤ jump a n := by
    by_contra! hneg
    have hh1 : (1:ℤ) ≤ cancel a n * jump a (n+1) :=
      one_le_mul_of_one_le_of_one_le (by exact_mod_cast (show 1 ≤ cancel a n from hg))
        (by unfold jump; omega)
    have hh2 : (0:ℤ) < num a n + jump a n := by
      have := h.raw_pos hn
      unfold jump
      omega
    have hh3 : (0:ℤ) < num a n := by exact_mod_cast hp
    nlinarith only [hsl, hh3, mul_le_mul_of_nonneg_left hh1 hh3.le,
      mul_neg_of_pos_of_neg hh2 hneg]
  have eq : jump a n = (rise a n : ℤ) := by unfold jump at he ⊢; unfold rise; omega
  rw [eq,he'] at hsl
  have hle : cancel a n * rise a (n+1) ≤ rise a n := by
    by_contra! hl
    have h1 : (rise a n : ℤ) < cancel a n * (rise a (n+1) : ℤ) := by exact_mod_cast hl
    have h2 : (1:ℤ) ≤ cancel a n * (rise a (n+1) : ℤ) - rise a n := by omega
    have h3 : 2 * (rise a n : ℤ)^2 < num a n := by exact_mod_cast ht
    nlinarith only [hsl,h3,mul_le_mul_of_nonneg_left h2 (Int.natCast_nonneg (num a n))]
  have hmono := (Nat.le_mul_of_pos_left _ hg).trans hle
  refine ⟨hle,?_⟩
  apply Nat.lt_of_mul_lt_mul_left (a := cancel a n)
  have heq : num a n ≤ cancel a n * num a (n+1) := by
    rw [(h.update hn).1]
    unfold jump at he
    omega
  nlinarith only [heq,Nat.mul_le_mul hle hmono,ht]

theorem accel_low (h : Hyp a) (hn : 0 < n) (hk : 0 < k)
    (hu : 8*K * num a n ≤ k^2) (ht : raw a n ≤ 2*num a n)
    (ha : 16 * raw a n ≤ a n)
    (h0 : invRatio a n ≤ slope a n + 4 / (a n : ℝ))
    (h1 : slope a (n+1) ≤ invRatio a (n+1))
    (hr : (k : ℝ)^2 * (invRatio a (n+1) - invRatio a n) ≤ K) :
    (2:ℝ) * raw a n * (slope a (n+1) - slope a n) + 1 ≤ 2 := by
  have hp := h.pos hn
  have h4 : 4 * (raw a n : ℝ) * K ≤ (k:ℝ)^2 := by
    exact_mod_cast (show 4 * raw a n * K ≤ k^2 by
      nlinarith [Nat.mul_le_mul_left K ht])
  have ha' : 16 * (raw a n : ℝ) ≤ a n := by exact_mod_cast ha
  have hsmall : (raw a n : ℝ) * (4 / (a n : ℝ)) ≤ 1/4 := by field_simp; linarith
  have hdr : (raw a n : ℝ) * (invRatio a (n+1) - invRatio a n) ≤ 1/4 := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < (k:ℝ)^2 by positivity)
    nlinarith only [h4,mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg (raw a n))]
  have hle : slope a (n+1) - slope a n ≤
      (invRatio a (n+1) - invRatio a n) + 4 / (a n : ℝ) := by linarith
  linarith [mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (raw a n))]

theorem low_step (h : Hyp a) (hns : ¬ Sylvester a)
    (hr : ∀ᶠ j : ℕ in atTop, (j:ℝ)^2 * (invRatio a (s+j+1) - invRatio a (s+j)) ≤ K) :
    ∀ᶠ j in atTop, Low a s (8*K) j → Low a s (8*K) (j+1) ∧
      rise a (s+j+1) ≤ rise a (s+j) := by
  have hsh : Tendsto (fun j => s+j) atTop atTop := by
    simpa [add_comm s] using tendsto_add_atTop_nat s
  filter_upwards [hr,eventually_gt_atTop 0,hsh.eventually (h.small 1),
    hsh.eventually h.small_num_sq,hsh.eventually ((h.num_escape hns).eventually
    (eventually_ge_atTop 4)),hsh.eventually h.ratio_close,
    hsh.eventually ((tendsto_add_atTop_nat 1).eventually h.ratio_close)] with j hj hj0 hm hsq hu h0 h1
  intro hl
  have hn : 0 < s+j := by omega
  have ht : raw a (s+j) ≤ 2 * num a (s+j) := by unfold mag jump at hm; omega
  have ha : 16 * raw a (s+j) ≤ a (s+j) := by nlinarith
  have hh := h.accel_low hn hj0 hl.1 ht ha h0.2 h1.1 hj
  obtain ⟨hc, hbar⟩ := h.scaled_small hn hh hl.2.2
  have hle := (Nat.le_mul_of_pos_left _ (h.cancel_pos hn)).trans hc
  refine ⟨?_,hle⟩
  unfold Low
  rw [← Nat.add_assoc]
  have he : num a (s+j+1) ≤ num a (s+j) + rise a (s+j) := by
    have hv := Nat.le_mul_of_pos_left (num a (s+j+1)) (h.cancel_pos hn)
    rw [(h.update hn).1] at hv
    unfold rise
    omega
  have hm' := Nat.mul_le_mul_left (8*K) he
  rw [mul_add] at hm'
  have hu' := hl.1
  have hd := hl.2.1
  have hd' := Nat.mul_le_mul_left (8*K) hle
  exact ⟨by nlinarith, by omega, hbar⟩

theorem no_invariant (h : Hyp a) (hns : ¬ Sylvester a) {I : ℕ → Prop}
    (hi : ∀ᶠ j in atTop, I j → I (j+1) ∧ rise a (s+j+1) ≤ rise a (s+j)) :
    ∀ᶠ j in atTop, ¬ I j := by
  classical
  obtain ⟨N,hN⟩ := eventually_atTop.1 hi
  filter_upwards [eventually_ge_atTop N, eventually_gt_atTop 0] with j hj hj0
  intro hl
  have inv : ∀ i ≥ j, I i := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => exact hl
    | succ i hi ih => exact (hN i (by omega) ih).1
  have he : ∃ v, ∃ i ≥ j, rise a (s+i) = v := ⟨_,j,le_rfl,rfl⟩
  obtain ⟨t,ht,het⟩ := Nat.find_spec he
  have eq : ∀ i ≥ t, rise a (s+i) = Nat.find he := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => exact het
    | succ i hi ih =>
      have h1 := (hN i (by omega) (inv i (by omega))).2
      have h2 : Nat.find he ≤ rise a (s+(i+1)) := Nat.find_min' he ⟨i+1,by omega,rfl⟩
      rw [← Nat.add_assoc] at h2 ⊢
      omega
  have eq' : ∀ i ≥ s+t, rise a i = Nat.find he := by
    intro i hi
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show s ≤ i by omega)
    exact eq k (by omega)
  by_cases hz : Nat.find he = 0
  · have bound : ∀ i ≥ s+t, num a i ≤ num a (s+t) := by
      intro i hi
      induction i, hi using Nat.le_induction with
      | base => exact le_rfl
      | succ i hi ih =>
        have hb := Nat.le_mul_of_pos_left (num a (i+1)) (h.cancel_pos (show 0 < i by omega))
        rw [(h.update (by omega : 0 < i)).1] at hb
        have h0 := (eq' i hi).trans hz
        unfold rise at h0
        omega
    obtain ⟨i,hi,hu⟩ := ((eventually_ge_atTop (s+t)).and
      ((h.num_escape hns).eventually (eventually_gt_atTop (num a (s+t))))).exists
    exact hu.not_ge (bound i hi)
  · apply hns
    apply h.sylvester_of_dvd
    filter_upwards [eventually_ge_atTop (s+t)] with i hi
    have h1 := eq' i hi
    have h2 := eq' (i+1) (by omega)
    unfold rise at h1 h2
    have aux : ∀ {u v t : ℕ}, u - v = t → t ≠ 0 → (u:ℤ) - v = t := by
      intros
      omega
    have hj : jump a i = jump a (i+1) := (aux h1 hz).trans (aux h2 hz).symm
    rw [hj]


theorem no_low (h : Hyp a) (hns : ¬ Sylvester a)
    (hr : ∀ᶠ j : ℕ in atTop, (j:ℝ)^2 * (invRatio a (s+j+1) - invRatio a (s+j)) ≤ K) :
    ∀ᶠ j in atTop, ¬ Low a s (8*K) j :=
  h.no_invariant hns (h.low_step hns hr)

theorem low_of_record (h : Hyp a) (hk : 0 < k)
    (hu : (3*(8*K)+19) * num a (s+k) < k^2)
    (hr : k^2 * raw a (s+k) ≤ (k+1)^2 * num a (s+k)) : Low a s (8*K) k := by
  have hp := h.num_pos (s+k)
  have he : k * rise a (s+k) ≤ 3 * num a (s+k) := by
    by_cases h0 : raw a (s+k) ≤ num a (s+k)
    · simp [rise, Nat.sub_eq_zero_of_le h0]
    have eq : raw a (s+k) = num a (s+k) + rise a (s+k) := by unfold rise; omega
    rw [eq] at hr
    apply Nat.le_of_mul_le_mul_left _ hk
    nlinarith only [hr,Nat.le_mul_of_pos_left (num a (s+k)) hk]
  refine ⟨by nlinarith,?_,?_⟩
  · apply Nat.le_of_mul_le_mul_left _ hk
    nlinarith [Nat.mul_le_mul_left (8*K) he]
  · have hh : 18 * num a (s+k) < k^2 := by nlinarith
    apply Nat.lt_of_mul_lt_mul_left (a := k^2)
    nlinarith only [Nat.pow_le_pow_left he 2,Nat.mul_lt_mul_of_pos_right hh hp]


theorem record_descent (h : Hyp a) (hs : 0 < s) (hns : ¬ Sylvester a)
    (hr : ∀ᶠ j : ℕ in atTop, (j:ℝ)^2 * (invRatio a (s+j+1) - invRatio a (s+j)) ≤ K) :
    ∃ D : ℝ, 0 < D ∧ ∀ᶠ k : ℕ in atTop, (k:ℝ)^2 ≤ D * product a s k := by
  let L := 3 * (8*K) + 19
  have hL : 0 < L := by unfold L; omega
  have hsh : Tendsto (fun j => s+j) atTop atTop := by
    simpa [add_comm s] using tendsto_add_atTop_nat s
  obtain ⟨C,hC,hb⟩ := h.raw_product hs
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((h.no_low hns hr).and (hb.and
    ((eventually_gt_atTop 0).and ((hsh.eventually (h.small 2)).and
      (hsh.eventually h.ratio_close)))))
  let D := 16 * (L:ℝ) * C + (N:ℝ)^2 / product a s N
  have hpn := h.product_pos hs N
  have hD : 0 < D := by unfold D; positivity
  have hdc : 16 * (L:ℝ) * C ≤ D := le_add_of_nonneg_right (by positivity)
  refine ⟨D,hD,eventually_atTop.2 ⟨N,?_⟩⟩
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
    unfold D
    rw [add_mul,div_mul_cancel₀ _ hpn.ne']
    exact le_add_of_nonneg_left (by positivity)
  | succ k hk ih =>
    obtain ⟨hno,ht,hk0,hm,hlo,_⟩ := hN k hk
    have hu : (num a (s+k) : ℝ) ≤ 2 * raw a (s+k) := by
      exact_mod_cast (show num a (s+k) ≤ 2 * raw a (s+k) by unfold mag jump at hm; omega)
    have hpos : (0:ℝ) < num a (s+k) := by exact_mod_cast h.num_pos _
    have hl : (1:ℝ)/2 ≤ slope a (s+k) := by
      rw [slope,le_div_iff₀ hpos]
      linarith
    have hv := h.product_pos hs k
    have hdp := mul_pos hD hv
    have he : product a s (k+1) = product a s k * invRatio a (s+k) :=
      Finset.prod_range_succ _ _
    rw [he,← mul_assoc, Nat.cast_add, Nat.cast_one]
    by_contra! hfail
    apply hno
    apply h.low_of_record hk0
    · have hsmall := mul_le_mul_of_nonneg_left (hl.trans hlo) hdp.le
      have hk1 : (1:ℝ) ≤ k := by exact_mod_cast hk0
      have hdk : D * product a s k < 8 * (k:ℝ)^2 := by
        nlinarith only [hsmall,hfail,pow_le_pow_left₀ (by positivity : 0 ≤ (k:ℝ)+1)
          (show (k:ℝ)+1 ≤ 2*k by linarith) 2]
      have huc : (num a (s+k) : ℝ) ≤ 2 * (C * product a s k) := by linarith
      have hx : (L:ℝ) * num a (s+k) < (k:ℝ)^2 := by
        nlinarith only [hdk,mul_le_mul_of_nonneg_right hdc hv.le,
          mul_le_mul_of_nonneg_left huc (Nat.cast_nonneg L : (0:ℝ) ≤ _)]
      exact_mod_cast hx
    · have hm' := (mul_le_mul ih hlo (by unfold slope; positivity) hdp.le).trans hfail.le
      rw [slope,← mul_div_assoc,div_le_iff₀ hpos] at hm'
      exact_mod_cast hm'

end Hyp

/-- Only upward changes of the inverse ratio are constrained. A subsequence with
arbitrarily small product relative to k² suffices. -/
theorem erdos_243_of_one_sided_rate (a : ℕ → ℕ) (ha₀ : StrictMono a)
    (ha₁ : Tendsto (fun n ↦ (a n : ℝ) / a (n - 1) ^ 2) atTop (𝓝 1))
    (ha₂ : Summable ((1 : ℚ) / a ·)) (s K : ℕ) (hs : 0 < s)
    (hr : ∀ᶠ j : ℕ in atTop, (j:ℝ)^2 * (invRatio a (s+j+1) - invRatio a (s+j)) ≤ K)
    (hp : ∀ C : ℝ, 0 < C → ∃ᶠ k in atTop, C * product a s k < (k : ℝ)^2) :
    ∀ᶠ n in atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 := by
  have h : Hyp a := ⟨ha₀,ha₁,ha₂⟩
  by_contra hns
  obtain ⟨C,hC,hb⟩ := h.record_descent hs hns hr
  exact hp C hC (hb.mono fun _ he => not_lt.mpr he)

end
end E243
