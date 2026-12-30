import E243.Rounded

/-! A one-sided local condition and a quadratic lower bound on product growth. -/
namespace E243
open Filter Topology
noncomputable section

def invRatio (a : ℕ → ℕ) (n : ℕ) : ℝ := (a n : ℝ)^2 / a (n+1)
def slowRise (a : ℕ → ℕ) : Prop :=
  ∀ᶠ n in atTop, invRatio a (n+1) ≤ invRatio a n + 1 / (a n : ℝ)
def slope (a : ℕ → ℕ) (n : ℕ) : ℝ := (raw a n : ℝ) / num a n

def Accel (a : ℕ → ℕ) (D : ℕ) : Prop :=
  ∀ᶠ n in atTop, (D : ℝ) * raw a n * (slope a (n+1) - slope a n) + 1 ≤ D

namespace Hyp
variable {a : ℕ → ℕ}

theorem ratio_close (h : Hyp a) : ∀ᶠ n in atTop,
    slope a n ≤ invRatio a n ∧ invRatio a n ≤ slope a n + 4 / (a n : ℝ) := by
  filter_upwards [h.rounded_tail,h.bound,h.small 1,h.mono.tendsto_atTop.eventually
    (eventually_ge_atTop 2)] with n hr hb hm ha
  have hp := h.num_pos n
  have ha' := h.pos (show 0 < n+1 by omega)
  have he := hr.2.2.2
  have hm' : raw a n < 2 * num a n := by unfold mag jump at hm; omega
  have hlo : (raw a n : ℝ) * a (n+1) ≤ num a n * (a n : ℝ)^2 := by
    have hl : (raw a n : ℤ) * (a (n+1) + (a n : ℤ) - 1) - num a n * (a n : ℤ)^2 ≤
        (raw a n : ℤ) := by omega
    have hh : (raw a n : ℤ) * a (n+1) ≤ num a n * (a n : ℤ)^2 := by
      have h2 : (2:ℤ) ≤ a n := by exact_mod_cast ha
      nlinarith [Int.natCast_nonneg (raw a n)]
    exact_mod_cast hh
  have hhi : (num a n : ℝ) * (a n : ℝ)^2 ≤ raw a n * (a (n+1) : ℝ) +
      raw a n * (a n : ℝ) := by
    have hl : -(raw a n : ℤ) ≤ (raw a n : ℤ) * (a (n+1) + (a n : ℤ) - 1) -
        num a n * (a n : ℤ)^2 := by omega
    have hh : (num a n : ℤ) * (a n : ℤ)^2 ≤ raw a n * (a (n+1) : ℤ) +
        raw a n * (a n : ℤ) := by linarith
    exact_mod_cast hh
  have hA : (0:ℝ) < a n := by exact_mod_cast (show 0 < a n by omega)
  have hU : (raw a n : ℝ) < 2 * num a n := by exact_mod_cast hm'
  have h1 := mul_le_mul_of_nonneg_right hhi hA.le
  have h2 := mul_le_mul_of_nonneg_left hb.1 (Nat.cast_nonneg (num a n))
  have h3 := mul_le_mul_of_nonneg_right hU.le (sq_nonneg (a n : ℝ))
  unfold slope invRatio
  constructor <;> field_simp <;> nlinarith

theorem slope_down (h : Hyp a) (hr : slowRise a) :
    ∀ᶠ n in atTop, slope a (n+1) ≤ slope a n := by
  filter_upwards [h.ratio_close,(tendsto_add_atTop_nat 1).eventually h.ratio_close,
    hr,h.small_num_sq,h.small 1,eventually_gt_atTop 0] with n hn hn' hr' hsq hm hp
  have hu := h.num_pos n
  have hv := h.num_pos (n+1)
  have ha := h.pos hp
  have hm' : num a (n+1) ≤ 2 * num a n := by
    have he := Nat.le_mul_of_pos_left (num a (n+1)) (h.cancel_pos hp)
    rw [(h.update hp).1] at he
    unfold mag jump at hm
    omega
  have hsmall : (5:ℝ) * num a n * num a (n+1) < a n := by
    exact_mod_cast (show 5 * num a n * num a (n+1) < a n by nlinarith)
  have hs : slope a (n+1) ≤ slope a n + 5 / (a n : ℝ) := by
    have h5 : (5:ℝ) / a n = 4 / (a n : ℝ) + 1 / (a n : ℝ) := by ring
    rw [h5]
    linarith [hn.2,hn'.1]
  unfold slope at hs ⊢
  by_contra! hlt
  rw [div_lt_div_iff₀ (by positivity) (by positivity)] at hlt
  have hi : raw a n * num a (n+1) + 1 ≤ raw a (n+1) * num a n :=
    Nat.succ_le_of_lt (by exact_mod_cast hlt)
  have hi' : (raw a n : ℝ) * num a (n+1) + 1 ≤ raw a (n+1) * (num a n : ℝ) := by
    exact_mod_cast hi
  field_simp at hs
  nlinarith [mul_le_mul_of_nonneg_right hi' (Nat.cast_nonneg (a n))]

theorem signed_step (h : Hyp a) {D n : ℕ} (hn : 0 < n)
    (hh : (D : ℝ) * raw a n * (slope a (n+1) - slope a n) + 1 ≤ D) :
    (D : ℤ) * num a n * (cancel a n * jump a (n+1) - jump a n) ≤
      D * jump a n ^ 2 + ((D : ℤ) - 1) * num a n := by
  have hp : (0:ℝ) < num a n := by exact_mod_cast h.num_pos n
  have hg : (0:ℝ) < cancel a n := by exact_mod_cast h.cancel_pos hn
  have hv : (0:ℝ) < num a (n+1) := by exact_mod_cast h.num_pos (n+1)
  have he : (cancel a n : ℝ) * num a (n+1) = raw a n := by exact_mod_cast (h.update hn).1
  have hs : (raw a n : ℝ) * (slope a (n+1) - slope a n) =
      cancel a n * (jump a (n+1) : ℝ) - jump a n - (jump a n : ℝ)^2 / num a n := by
    unfold slope jump
    push_cast
    rw [mul_sub, show (raw a n : ℝ) * ((raw a (n+1) : ℝ) / num a (n+1)) =
      (cancel a n : ℝ) * raw a (n+1) by rw [← he]; field_simp]
    field_simp
    nlinarith only [congrArg (· * (num a n : ℝ)) he]
  rw [mul_assoc,hs] at hh
  field_simp at hh
  have hh' : (D : ℝ) * num a n * (cancel a n * (jump a (n+1) : ℝ) - jump a n) ≤
      (D : ℝ) * (jump a n : ℝ) ^ 2 + ((D : ℝ) - 1) * num a n := by linarith
  exact_mod_cast hh'

theorem signed_acceleration (h : Hyp a) {D : ℕ}
    (hr : Accel a D) : ∀ᶠ n in atTop,
    (D : ℤ) * num a n * (cancel a n * jump a (n+1) - jump a n) ≤
      D * jump a n ^ 2 + ((D : ℤ) - 1) * num a n := by
  filter_upwards [hr,eventually_gt_atTop 0] with n hh hn
  exact h.signed_step hn hh

theorem positive_jump (h : Hyp a) (hs : ¬ Sylvester a) {D : ℕ} (hD : 0 < D)
    (hr : Accel a D) : ∀ᶠ n in atTop, raw a n = num a n + mag a n := by
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((h.signed_acceleration hr).and ((h.nonzero hs).and (eventually_gt_atTop 0)))
  have down : ∀ i ≥ N, jump a i < 0 → jump a (i+1) < 0 := by
    intro i hi hneg
    by_contra! hle
    have hne := (hN (i+1) (by omega)).2.1
    unfold mag at hne
    have hh := (hN i hi).1
    have hp := (hN i hi).2.2
    have hg : (1:ℤ) ≤ cancel a i := by exact_mod_cast (show 1 ≤ cancel a i from h.cancel_pos hp)
    have hpos : (1:ℤ) ≤ cancel a i * jump a (i+1) :=
      one_le_mul_of_one_le_of_one_le hg (by omega)
    have ht : (0:ℤ) < (num a i : ℤ) + jump a i := by
      unfold jump
      have := h.raw_pos hp
      omega
    have hu : (0:ℤ) < num a i := by exact_mod_cast h.num_pos i
    have hd : (0:ℤ) < D := by exact_mod_cast hD
    have hl := mul_le_mul_of_nonneg_left hpos (mul_pos hd hu).le
    have hr' := mul_neg_of_pos_of_neg (mul_pos hd ht) hneg
    nlinarith only [hh,hl,hr',hu]
  filter_upwards [eventually_ge_atTop N] with n hn
  suffices hz : 0 ≤ jump a n by unfold mag; unfold jump at hz ⊢; omega
  by_contra! hneg
  have H : ∀ i ≥ n, jump a i < 0 ∧ num a i ≤ num a n := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => exact ⟨hneg,le_rfl⟩
    | succ i hi ih =>
      have he := Nat.le_mul_of_pos_left (num a (i+1)) (h.cancel_pos (hN i (by omega)).2.2)
      rw [(h.update (hN i (by omega)).2.2).1] at he
      refine ⟨down i (by omega) ih.1, ?_⟩
      unfold jump at ih
      omega
  obtain ⟨i,hi,hu⟩ := ((eventually_ge_atTop n).and
    ((h.num_escape hs).eventually (eventually_gt_atTop (num a n)))).exists
  exact hu.not_ge (H i hi).2

theorem descent (h : Hyp a) (hs : ¬ Sylvester a) {D : ℕ} (hD : 0 < D)
    (hr : Accel a D) :
    ∀ᶠ n in atTop, D * mag a n ^ 2 < num a n →
      mag a (n+1) ≤ mag a n ∧ D * mag a (n+1)^2 < num a (n+1) := by
  filter_upwards [h.positive_jump hs hD hr,
    (tendsto_add_atTop_nat 1).eventually (h.positive_jump hs hD hr),
    h.signed_acceleration hr,eventually_gt_atTop 0] with n he he' hsl hn
  intro hd
  have hu := h.num_pos n
  have hg := h.cancel_pos hn
  have eq := (h.update hn).1.trans he
  have hle : cancel a n * mag a (n+1) ≤ mag a n := by
    have e : jump a n = (mag a n : ℤ) := by unfold jump; omega
    have e' : jump a (n+1) = (mag a (n+1) : ℤ) := by unfold jump; omega
    rw [e,e'] at hsl
    by_contra! hlt
    have hh : (1:ℤ) ≤ cancel a n * (mag a (n+1) : ℤ) - mag a n := by
      have hk : (mag a n : ℤ) < cancel a n * (mag a (n+1) : ℤ) := by exact_mod_cast hlt
      omega
    have hi : (D:ℤ) * (mag a n : ℤ)^2 < num a n := by exact_mod_cast hd
    nlinarith only [hi,hsl,mul_le_mul_of_nonneg_left hh
      (by positivity : 0 ≤ (D:ℤ) * num a n)]
  have hmono := (Nat.le_mul_of_pos_left _ hg).trans hle
  refine ⟨hmono,?_⟩
  apply Nat.lt_of_mul_lt_mul_left (a := cancel a n)
  have hb := Nat.mul_le_mul_left D (Nat.mul_le_mul hle hmono)
  nlinarith only [hb,eq,hd]


/-- On a counterexample under one-sided smoothness, the square-root barrier
holds at every sufficiently late step, even with cancellations. -/
theorem square_barrier {D : ℕ} (h : Hyp a) (hs : ¬ Sylvester a) (hD : 0 < D) (hr : Accel a D) :
    ∀ᶠ n in atTop, num a n ≤ D * mag a n ^ 2 := by
  classical
  obtain ⟨N,hN⟩ := eventually_atTop.1 (h.descent hs hD hr)
  filter_upwards [eventually_ge_atTop N] with n hn
  by_contra! hlt
  have inv : ∀ i ≥ n, D * mag a i ^ 2 < num a i := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => exact hlt
    | succ i hi ih => exact (hN i (by omega) ih).2
  have he : ∃ v, ∃ i ≥ n, mag a i = v := ⟨_,n,le_rfl,rfl⟩
  obtain ⟨t,ht,het⟩ := Nat.find_spec he
  have eq : ∀ j ≥ t, mag a j = Nat.find he := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact het
    | succ j hj ih =>
      have h1 := (hN j (by omega) (inv j (by omega))).1
      have h2 : Nat.find he ≤ mag a (j+1) := Nat.find_min' he ⟨j+1,by omega,rfl⟩
      omega
  apply hs
  apply h.sylvester_of_dvd
  filter_upwards [eventually_ge_atTop t] with i hi
  apply Int.natAbs_dvd_natAbs.mp
  change mag a i ∣ mag a (i+1)
  rw [eq i hi,eq (i+1) (by omega)]

/-- A scaled product dominates the reduced numerator. Its increment is at
least the square root of its current value on the large-jump side. -/
theorem grow_step (h : Hyp a) {D : ℕ} (hD : 0 < D) {n : ℕ} (hn : 0 < n)
    (he : raw a n = num a n + mag a n) (hb : num a n ≤ D * mag a n ^ 2)
    (hc : slope a n ≤ invRatio a n) {Y z : ℝ} (hz : 1 ≤ z)
    (hu : (num a n : ℝ) ≤ Y) (hy : z^2 ≤ 9 * D * Y) :
    (num a (n+1) : ℝ) ≤ Y * invRatio a n ∧ (z+1)^2 ≤ 9 * D * (Y * invRatio a n) := by
  have hp : (0:ℝ) < num a n := by exact_mod_cast h.num_pos n
  have hpY := hp.trans_le hu
  have hr : (0:ℝ) ≤ slope a n := by unfold slope; positivity
  have hstep := mul_le_mul_of_nonneg_left hc hpY.le
  constructor
  · have hh := Nat.le_mul_of_pos_left (num a (n+1)) (h.cancel_pos hn)
    rw [(h.update hn).1] at hh
    refine le_trans ?_ hstep
    calc
      _ ≤ (raw a n : ℝ) := by exact_mod_cast hh
      _ = (num a n : ℝ) * slope a n := by unfold slope; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right hu hr
  · let gain : ℝ := Y * mag a n / num a n
    have hg : 0 ≤ gain := by unfold gain; positivity
    have hg2 : Y ≤ (D:ℝ) * gain ^ 2 := by
      have hb' : (num a n : ℝ) ≤ (D:ℝ) * (mag a n : ℝ)^2 := by exact_mod_cast hb
      have haux := mul_le_mul hu hb' hp.le hpY.le
      unfold gain
      rw [div_pow,← mul_div_assoc,le_div_iff₀ (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_left haux hpY.le]
    have heq : Y * slope a n = Y + gain := by
      unfold slope gain
      rw [he,Nat.cast_add]
      field_simp
    have hd : (1:ℝ) ≤ D := by exact_mod_cast (show 1 ≤ D from hD)
    have hgz : z ≤ 3 * D * gain := by
      have h1 := mul_le_mul_of_nonneg_left hg2 (Nat.cast_nonneg D : (0:ℝ) ≤ D)
      nlinarith [mul_nonneg (Nat.cast_nonneg D : (0:ℝ) ≤ D) hg]
    nlinarith

theorem quadratic_product {D : ℕ} (h : Hyp a) (hs : ¬ Sylvester a) (hD : 0 < D) (hr : Accel a D)
    {s : ℕ} (hs0 : 0 < s) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      (n : ℝ)^2 ≤ C * ∏ i ∈ Finset.range n, invRatio a (s+i) := by
  let P := fun n => ∏ i ∈ Finset.range n, invRatio a (s+i)
  have PP : ∀ n, 0 < P n := by
    intro n
    apply Finset.prod_pos
    intro i _
    have := h.pos (show 0 < s+i by omega)
    have := h.pos (show 0 < s+i+1 by omega)
    unfold invRatio
    positivity
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((h.positive_jump hs hD hr).and ((h.square_barrier hs hD hr).and h.ratio_close))
  let A := (num a (s+N) : ℝ) / P N
  have hA : 0 < A := div_pos (by exact_mod_cast h.num_pos (s+N)) (PP N)
  have aux : ∀ k : ℕ, (num a (s+(N+k)) : ℝ) ≤ A * P (N+k) ∧
      ((k:ℝ)+1)^2 ≤ 9 * D * (A * P (N+k)) := by
    intro k
    induction k with
    | zero =>
      have he : A * P N = num a (s+N) := div_mul_cancel₀ _ (PP N).ne'
      rw [Nat.add_zero,he]
      have h1 : (1:ℝ) ≤ num a (s+N) :=
        by exact_mod_cast (show 1 ≤ num a (s+N) from h.num_pos _)
      have hd : (1:ℝ) ≤ D := by exact_mod_cast (show 1 ≤ D from hD)
      norm_num
      nlinarith
    | succ k ih =>
      have hh := hN (s+(N+k)) (by omega)
      have hp : P (N+(k+1)) = P (N+k) * invRatio a (s+(N+k)) := by
        rw [← Nat.add_assoc]
        exact Finset.prod_range_succ _ _
      rw [hp,← mul_assoc,← Nat.add_assoc N k 1, ← Nat.add_assoc s (N+k) 1, Nat.cast_succ]
      exact h.grow_step hD (by omega) hh.1 hh.2.1 hh.2.2.1
        (by simp) ih.1 ih.2
  refine ⟨36 * D * A, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2*N)] with n hn
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (show N ≤ n by omega)
  have hnk : ((N+k : ℕ) : ℝ) ≤ 2 * ((k:ℝ)+1) := by
    exact_mod_cast (show N+k ≤ 2*(k+1) by omega)
  change ((N+k : ℕ) : ℝ)^2 ≤ 36 * D * A * P (N+k)
  nlinarith [(aux k).2, sq_le_sq₀ (by positivity : 0 ≤ ((N+k : ℕ) : ℝ))
    (by positivity : 0 ≤ 2 * ((k:ℝ)+1)) |>.mpr hnk]

end Hyp

/-- Only observations on a are required. The inverse square ratios may
decrease freely and may rise by 1/a n. The scaled product has liminf zero. -/
theorem erdos_243_of_smooth_subquadratic (a : ℕ → ℕ) (ha₀ : StrictMono a)
    (ha₁ : Tendsto (fun n ↦ (a n : ℝ) / a (n - 1) ^ 2) atTop (𝓝 1))
    (ha₂ : Summable ((1 : ℚ) / a ·)) (s : ℕ) (hs : 0 < s)
    (hr : ∀ᶠ n in atTop, invRatio a (n+1) ≤ invRatio a n + 1 / (a n : ℝ))
    (hp : ∀ C : ℝ, 0 < C → ∃ᶠ n in atTop,
      C * (∏ i ∈ Finset.range n, invRatio a (s+i)) < (n : ℝ)^2) :
    ∀ᶠ n in atTop, a n = a (n - 1) ^ 2 - a (n - 1) + 1 := by
  have h : Hyp a := ⟨ha₀,ha₁,ha₂⟩
  by_contra hns
  have hh : Accel a 1 := by
    filter_upwards [h.slope_down hr] with n hn
    simp only [Nat.cast_one, one_mul, add_le_iff_nonpos_left]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hn)
  obtain ⟨C,hC,hb⟩ := h.quadratic_product hns (by decide : 0 < 1) hh hs
  exact hp C hC (hb.mono fun _ he => not_lt.mpr he)

end
end E243
