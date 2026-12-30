import E243.Reduction

/-! A single rational seed suffices to formulate the remaining obstruction. -/
namespace E243
open Filter Topology
noncomputable section

def digit (r : ℚ) : ℕ := ⌊1/r + 3/2⌋₊

def state (r : ℚ) : ℕ → ℚ
  | 0 => r
  | n+1 => state r n - 1 / digit (state r n)

def digits (r : ℚ) (n : ℕ) := digit (state r n)

def multiplier (r : ℚ) (n : ℕ) : ℚ := digits r n - 1 / state r n

def Seed (r : ℚ) := 0 < r ∧ r ≤ 1/4

def SeedLock : Prop := ∀ r : ℚ, Seed r →
  Tendsto (fun n => (multiplier r n : ℝ)) atTop (𝓝 1) → ∃ n, multiplier r n = 1

namespace Seed
variable {r : ℚ}

theorem bounds (h : Seed r) :
    5 ≤ digit r ∧ 1 / r + 1/2 < (digit r : ℚ) ∧ (digit r : ℚ) ≤ 1 / r + 3/2 := by
  have hp := h.1
  have hr : 4 ≤ 1 / r := (le_div_iff₀ hp).mpr (by linarith [h.2])
  have he := (Nat.floor_eq_iff (by positivity : 0 ≤ 1/r + (3:ℚ)/2)).mp
    (rfl : ⌊1/r + (3:ℚ)/2⌋₊ = digit r)
  change (digit r : ℚ) ≤ 1/r + 3/2 ∧ 1/r + 3/2 < (digit r : ℚ) + 1 at he
  have hl : 4 < (digit r : ℚ) := by linarith
  exact ⟨show 4 < digit r by exact_mod_cast hl, by linarith, he.1⟩

theorem shrink (h : Seed r) : 0 < r - 1 / digit r ∧ r - 1 / digit r < r/2 := by
  obtain ⟨ha,hl,hu⟩ := h.bounds
  have hp := h.1
  have hd : (0:ℚ) < digit r := by positivity
  have H := (div_lt_iff₀ hp).mp (show 1 / r < (digit r : ℚ) by linarith)
  have K := (le_div_iff₀ hp).mp (show (digit r : ℚ) - 3/2 ≤ 1 / r by linarith)
  constructor
  · rw [sub_pos, div_lt_iff₀ hd]
    linarith
  · have : r/2 < 1 / (digit r : ℚ) := (lt_div_iff₀ hd).mpr (by linarith [h.2])
    linarith

theorem valid (h : Seed r) (n : ℕ) : Seed (state r n) := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [state]
    exact ⟨ih.shrink.1, by linarith [ih.shrink.2,ih.2]⟩

theorem mono (h : Seed r) : StrictMono (digits r) := by
  apply strictMono_nat_of_lt_succ
  intro n
  have hn := h.valid n
  have hn' := h.valid (n+1)
  have he : 2 / state r n < 1 / state r (n+1) := by
    rw [div_lt_div_iff₀ hn.1 hn'.1, state]
    linarith [hn.shrink.2]
  have hw : 4 ≤ 1 / state r n := (le_div_iff₀ hn.1).mpr (by linarith [hn.2])
  have : (digit (state r n) : ℚ) < digit (state r (n+1)) := by
    rw [show 2 / state r n = 1 / state r n + 1 / state r n by ring] at he
    linarith [hn.bounds.2.2, hn'.bounds.2.1]
  unfold digits
  exact_mod_cast this

theorem tends_zero (h : Seed r) : Tendsto (fun n => (state r n : ℝ)) atTop (𝓝 0) := by
  have lim : Tendsto (fun n : ℕ => (r : ℝ) * (1/2:ℝ)^n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 1/2 by norm_num)
      (by norm_num)).const_mul (r : ℝ)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds lim
  · exact fun i => Rat.cast_nonneg.mpr (h.valid i).1.le
  · intro i
    induction i with
    | zero => simp [state]
    | succ i ih =>
      have he : state r (i+1) < state r i / 2 := (h.valid i).shrink.2
      have he' : (state r (i+1) : ℝ) < (state r i : ℝ) / 2 := by exact_mod_cast he
      dsimp only at ih ⊢
      rw [pow_succ]
      nlinarith

theorem sum (h : Seed r) : HasSum (fun n => (1:ℚ) / digits r n) r := by
  have hs : HasSum (fun n => (1:ℝ) / digits r n) (r : ℝ) := by
    apply (hasSum_iff_tendsto_nat_of_nonneg (fun _ => by positivity) _).mpr
    have lim : Tendsto (fun n => (state r 0 : ℝ) - (state r n : ℝ))
        atTop (𝓝 (r : ℝ)) := by simpa [state] using h.tends_zero.const_sub (r : ℝ)
    apply lim.congr'
    filter_upwards with n
    rw [← Finset.sum_range_sub' (fun i => (state r i : ℝ))]
    apply Finset.sum_congr rfl
    intro i _
    rw [state,digits]
    push_cast
    ring
  have iso : Isometry (fun q : ℚ => (q : ℝ)) := isometry_iff_dist_eq.mpr Rat.dist_cast
  unfold HasSum at hs ⊢
  apply iso.tendsto_nhds_iff.mpr
  simpa [Function.comp_def] using hs

theorem ratio (h : Seed r)
    (hl : Tendsto (fun n => (multiplier r n : ℝ)) atTop (𝓝 1)) :
    Tendsto (fun n => (digits r n : ℝ) / (digits r (n-1) : ℝ)^2) atTop (𝓝 1) := by
  have hn : ∀ i, (0:ℝ) < state r i := fun i => Rat.cast_pos.mpr (h.valid i).1
  have hd : ∀ i, (0:ℝ) < digits r i := fun i =>
    Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 5) (h.valid i).bounds.1)
  have ht : Tendsto (fun n => (state r n : ℝ) * digits r n) atTop (𝓝 1) := by
    have lim : Tendsto (fun n => 1 + (multiplier r n : ℝ) * state r n) atTop (𝓝 1) := by
      simpa using (hl.mul h.tends_zero).const_add 1
    apply lim.congr'
    filter_upwards with n
    have := hn n
    unfold multiplier
    push_cast
    field_simp
    ring
  have hx : Tendsto (fun n => (state r (n+1) : ℝ) * (digits r n : ℝ)^2)
      atTop (𝓝 1) := by
    have lim := hl.mul ht
    rw [one_mul] at lim
    apply lim.congr'
    filter_upwards with n
    have := hn n
    have := hd n
    rw [state,multiplier]
    unfold digits
    unfold digits at *
    push_cast
    field_simp
  apply (tendsto_add_atTop_iff_nat 1).mp
  have lim := (ht.comp (tendsto_add_atTop_nat 1)).div hx (by norm_num)
  rw [div_one] at lim
  apply lim.congr'
  filter_upwards with n
  simp only [Pi.div_apply,Function.comp_apply,Nat.add_sub_cancel]
  rw [mul_div_mul_left _ _ (hn (n+1)).ne']

theorem hit (h : Seed r) (hs : Sylvester (digits r)) : ∃ n, multiplier r n = 1 := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 hs
  have big : ∀ n, 5 ≤ digits r n := fun i => (h.valid i).bounds.1
  let f := fun n => 1 / ((digits r n : ℝ) - 1)
  have diff : ∀ n ≥ N, (state r n : ℝ) - f n = (state r N : ℝ) - f N := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      have e := hN (n+1) (by omega)
      rw [Nat.add_sub_cancel] at e
      have bn : (5:ℝ) ≤ digits r n := by exact_mod_cast big n
      have bn' : (5:ℝ) ≤ digits r (n+1) := by exact_mod_cast big (n+1)
      have hd : (digits r (n+1) : ℝ) = (digits r n : ℝ)^2 - digits r n + 1 := by
        rw [e,Nat.cast_add,Nat.cast_one,Nat.cast_sub (by nlinarith [big n]),Nat.cast_pow]
      have htel : f n - f (n+1) = 1 / (digits r n : ℝ) := by
        unfold f
        have h1 : (0:ℝ) < digits r n - 1 := by linarith
        have h2 : (0:ℝ) < digits r (n+1) - 1 := by linarith
        field_simp
        rw [hd]
        ring
      have hh : (state r (n+1) : ℝ) = (state r n : ℝ) - 1 / digits r n := by
        rw [state,digits]
        push_cast
        rfl
      linarith
  have ht : Tendsto (fun n => (digits r n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp h.mono.tendsto_atTop
  have lim : Tendsto f atTop (𝓝 0) := by
    unfold f
    simp only [sub_eq_add_neg]
    exact (tendsto_atTop_add_const_right atTop (-1) ht).const_div_atTop 1
  have eq := tendsto_nhds_unique_of_eventuallyEq (h.tends_zero.sub lim)
    (tendsto_const_nhds (x := (state r N : ℝ) - f N)) (eventually_atTop.2 ⟨N,diff⟩)
  have he : (state r N : ℝ) = 1 / ((digits r N : ℝ) - 1) := by
    unfold f at eq
    linarith
  have he' : state r N = 1 / ((digits r N : ℚ) - 1) := by exact_mod_cast he
  refine ⟨N,?_⟩
  rw [multiplier,he',one_div,one_div,inv_inv]
  ring

end Seed
end
end E243
