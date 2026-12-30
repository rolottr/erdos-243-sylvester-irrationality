import E243.Modular

namespace E243
open Filter Topology
noncomputable section

def drift (a : ℕ → ℕ) (s k : ℕ) : ℝ :=
  (∏ i ∈ Finset.range k, (raw a (s+i) : ℝ) / num a (s+i)) /
    ∏ i ∈ Finset.range k, (cancel a (s+i) : ℝ)

namespace Hyp
variable {a : ℕ → ℕ} {s : ℕ}

theorem drift_eq (h : Hyp a) (hs : 0 < s) (k : ℕ) :
    drift a s k = (num a (s+k) : ℝ) / num a s := by
  induction k with
  | zero =>
    have := h.num_pos s
    simp [drift, ne_of_gt this]
  | succ k ih =>
    unfold drift at ih ⊢
    rw [Finset.prod_range_succ, Finset.prod_range_succ, mul_div_mul_comm, ih]
    have hn : 0 < s+k := by omega
    have hu := h.num_pos (s+k)
    have hg := h.cancel_pos hn
    rw [← (h.update hn).1, Nat.cast_mul, ← Nat.add_assoc]
    field_simp

theorem drift_escape (h : Hyp a) (hs : 0 < s) (hns : ¬ Sylvester a) :
    Tendsto (drift a s) atTop atTop := by
  have ht : Tendsto (fun k => (num a (s+k) : ℝ)) atTop atTop := by
    simpa [Function.comp_def, add_comm s] using
      (tendsto_natCast_atTop_atTop (R := ℝ)).comp
        ((h.num_escape hns).comp (tendsto_add_atTop_nat s))
  have hp := h.num_pos s
  exact (ht.atTop_div_const (show (0:ℝ) < num a s by positivity)).congr'
    (Eventually.of_forall fun k => (h.drift_eq hs k).symm)

theorem product_escape (h : Hyp a) (hs : 0 < s) (hns : ¬ Sylvester a) :
    Tendsto (fun k => ∏ i ∈ Finset.range k, (raw a (s+i) : ℝ) / num a (s+i))
      atTop atTop := by
  apply tendsto_atTop_mono _ (h.drift_escape hs hns)
  intro k
  unfold drift
  apply div_le_self (by positivity)
  clear hns
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ]
    have hc : (1:ℝ) ≤ cancel a (s+k) := by
      exact_mod_cast (show 1 ≤ cancel a (s+k) from h.cancel_pos (by omega))
    exact one_le_mul_of_one_le_of_one_le ih hc

theorem frequent_obstruction (h : Hyp a) (hs : ¬ Sylvester a) :
    ∃ᶠ n in atTop, ¬jump a n ∣ jump a (n+1) ∧
      ∀ c : ℤ, (a n : ℤ)^2 ≡ c [ZMOD raw a n] →
        raw a n ≤ mag a n * c.natAbs + cancel a n * mag a (n+1) := by
  have hf : ∃ᶠ n in atTop, ¬jump a n ∣ jump a (n+1) := by
    exact not_eventually.mp fun e => hs (h.sylvester_of_dvd e)
  exact (hf.and_eventually (eventually_gt_atTop 0)).mono fun n hn =>
    ⟨hn.1,fun c hc => le_of_not_gt fun hlt => hn.1 (h.lift_jump hn.2 hc hlt)⟩

end Hyp
end
end E243
