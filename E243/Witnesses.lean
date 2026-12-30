import E243.Rounded

/-! A joint witness for the three hypotheses, with a telescoping rational sum. -/
namespace E243
open Filter Topology
noncomputable section

def base : ℕ → ℕ
  | 0 => 1
  | n+1 => base n * (base n + 1)

def model (n : ℕ) := base n + 1

theorem base_pos (n : ℕ) : 0 < base n := by
  induction n with
  | zero => decide
  | succ n ih => rw [base]; positivity

theorem base_mono : StrictMono base := by
  apply strictMono_nat_of_lt_succ
  intro n
  have := base_pos n
  rw [base]
  nlinarith

theorem model_mono : StrictMono model := fun _ _ h => Nat.add_lt_add_right (base_mono h) 1

theorem model_ratio :
    Tendsto (fun n ↦ (model n : ℝ) / model (n-1)^2) atTop (𝓝 1) := by
  apply (tendsto_add_atTop_iff_nat 1).mp
  have ht : Tendsto (fun n => (model n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp model_mono.tendsto_atTop
  have h := ht.const_div_atTop 1
  have lim : Tendsto (fun n => 1 - 1 / (model n : ℝ) + (1 / (model n : ℝ))^2)
      atTop (𝓝 1) := by
    simpa using (h.const_sub 1).add (h.pow 2)
  apply lim.congr'
  filter_upwards with n
  simp only [Nat.add_sub_cancel,model,base]
  push_cast
  field_simp
  ring

theorem model_sum : HasSum (fun n => (1:ℚ) / model n) 1 := by
  have hs : HasSum (fun n => (1:ℝ) / model n) 1 := by
    apply (hasSum_iff_tendsto_nat_of_nonneg (fun _ => by positivity) _).mpr
    have ht : Tendsto (fun n => (base n : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp base_mono.tendsto_atTop
    have lim : Tendsto (fun n => 1 / (base 0 : ℝ) - 1 / (base n : ℝ))
        atTop (𝓝 1) := by simpa [base] using (ht.const_div_atTop 1).const_sub 1
    apply lim.congr'
    filter_upwards with n
    rw [← Finset.sum_range_sub' (fun i => 1 / (base i : ℝ))]
    apply Finset.sum_congr rfl
    intro i _
    have := base_pos i
    rw [base,model]
    push_cast
    field_simp
    ring
  have iso : Isometry (fun q : ℚ => (q : ℝ)) := isometry_iff_dist_eq.mpr Rat.dist_cast
  unfold HasSum at hs ⊢
  apply iso.tendsto_nhds_iff.mpr
  simpa [Function.comp_def] using hs

theorem witness : ∃ a : ℕ → ℕ, StrictMono a ∧
    Tendsto (fun n ↦ (a n : ℝ) / a (n - 1) ^ 2) atTop (𝓝 1) ∧
    Summable ((1 : ℚ) / a ·) ∧ (∀ n, Rounded a n 1 1) := by
  refine ⟨model,model_mono,model_ratio,model_sum.summable,?_⟩
  intro n
  refine ⟨by decide, by unfold model; omega, by decide, ?_⟩
  simp only [model,base]
  push_cast
  ring_nf
  decide

example : model 0 = 2 ∧ model 1 = 3 ∧ model 2 = 7 ∧ model 3 = 43 := by decide

end
end E243
