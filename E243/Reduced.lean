import E243.Modular

/-! Cancellation changes the multiplier in the congruence modulo the reduced numerator. -/
namespace E243
open Filter
noncomputable section

def factor (a : ℕ → ℕ) (n : ℕ) := a n ^ 2 / cancel a n

namespace Hyp
variable {a : ℕ → ℕ} {n : ℕ}

theorem cancel_square (h : Hyp a) (hn : 0 < n) :
    cancel a n = Nat.gcd (raw a n) (a n ^ 2) := by
  have he : raw a n * a n + den a n * a n = num a n * a n ^ 2 := by
    rw [← add_mul,h.raw_eq hn]
    ring
  apply Nat.dvd_antisymm
  · have ht : cancel a n ∣ raw a n := Nat.gcd_dvd_left _ _
    apply Nat.dvd_gcd ht
    apply (Nat.Coprime.of_dvd_right ht (h.raw_coprime hn)).symm.dvd_of_dvd_mul_left
    rw [← he]
    exact dvd_add (dvd_mul_of_dvd_left ht _) (Nat.gcd_dvd_right _ _)
  · have ht := Nat.gcd_dvd_left (raw a n) (a n ^ 2)
    apply Nat.dvd_gcd ht
    apply (Nat.dvd_add_right (dvd_mul_of_dvd_left ht (a n))).mp
    rw [he]
    exact dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _

theorem factor_exact (h : Hyp a) (hn : 0 < n) :
    cancel a n * factor a n = a n ^ 2 := by
  apply Nat.mul_div_cancel'
  rw [h.cancel_square hn]
  exact Nat.gcd_dvd_right _ _

theorem factor_coprime (h : Hyp a) (hn : 0 < n) :
    (num a (n+1)).Coprime (factor a n) := by
  have he := h.cancel_square hn
  rw [← (h.update hn).1,← h.factor_exact hn,Nat.gcd_mul_left] at he
  apply Nat.eq_of_mul_eq_mul_left (h.cancel_pos hn)
  rw [mul_one]
  exact he.symm

theorem reduced_transport (h : Hyp a) (hn : 0 < n) :
    jump a (n+1) = jump a n * factor a n + (num a (n+1) : ℤ) * defect a n := by
  have hg : (cancel a n : ℤ) ≠ 0 := by exact_mod_cast (h.cancel_pos hn).ne'
  apply mul_left_cancel₀ hg
  have he : (cancel a n : ℤ) * factor a n = (a n : ℤ)^2 := by
    exact_mod_cast h.factor_exact hn
  have ht : (cancel a n : ℤ) * num a (n+1) = raw a n := by
    exact_mod_cast (h.update hn).1
  rw [h.transport hn,← he,← ht]
  ring

theorem reduced_modular (h : Hyp a) (hn : 0 < n) :
    jump a (n+1) ≡ jump a n * factor a n [ZMOD num a (n+1)] ∧
    (den a (n+1) : ℤ) ≡ -jump a n * factor a n [ZMOD num a (n+1)] := by
  have he : jump a (n+1) + den a (n+1) =
      (num a (n+1):ℤ) * ((a (n+1):ℤ)-1) := by
    have hh : (raw a (n+1) : ℤ) + den a (n+1) =
        num a (n+1) * (a (n+1) : ℤ) := by exact_mod_cast h.raw_eq (show 0 < n+1 by omega)
    unfold jump
    rw [mul_sub,mul_one]
    omega
  rw [h.reduced_transport hn] at he ⊢
  constructor
  · exact Int.ModEq.add_left _ (Int.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)) |>.trans
      (by rw [add_zero])
  · rw [Int.modEq_iff_dvd]
    refine ⟨defect a n - ((a (n+1) : ℤ)-1),?_⟩
    linear_combination -he


/-- Small representatives for a fixed multiple of the reduced factor give
an exact rational jump ratio. The lower bound excludes downward rescalings. -/
theorem sylvester_of_scaled_residue (h : Hyp a) {B K : ℕ} (hB : 0 < B) (hK : 0 < K)
    (hc : ∀ᶠ n in atTop, ∃ c : ℤ,
      (B:ℤ) * factor a n ≡ c [ZMOD num a (n+1)] ∧ B ≤ cancel a n * c.natAbs ∧
        K * (mag a n * c.natAbs) ≤ (K - 1) * num a (n+1)) :
    Sylvester a := by
  have he : ∀ᶠ n in atTop, mag a n ∣ B * mag a (n+1) ∧
      mag a n ≤ cancel a n * mag a (n+1) := by
    filter_upwards [hc,(tendsto_add_atTop_nat 1).eventually (h.small (K*B)),
      eventually_gt_atTop 0] with n hh hs hn
    obtain ⟨c,hc',hl,hu⟩ := hh
    have hlt : mag a n * c.natAbs + B * mag a (n+1) < num a (n+1) := by
      apply Nat.lt_of_mul_lt_mul_left (a := K)
      rw [mul_add,← mul_assoc K B]
      have hv : K * num a (n+1) = (K-1) * num a (n+1) + num a (n+1) := by
        rw [← Nat.succ_mul,Nat.succ_eq_add_one,Nat.sub_add_cancel hK]
      omega
    have hm := (h.reduced_modular hn).1.mul_left (B:ℤ)
    rw [mul_left_comm (B:ℤ) (jump a n)] at hm
    have hd := Int.modEq_iff_dvd.mp (hm.trans (hc'.mul_left (jump a n)))
    have hab := Int.natAbs_dvd_natAbs.mpr hd
    rw [Int.natAbs_natCast] at hab
    have hb := Int.natAbs_sub_le (jump a n * c) ((B:ℤ) * jump a (n+1))
    rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast] at hb
    have hz : (jump a n * c - (B:ℤ) * jump a (n+1)).natAbs = 0 := by
      by_contra! hne
      exact (hb.trans_lt hlt).not_ge (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hab)
    have h1 := congrArg Int.natAbs (show jump a n * c = (B:ℤ) * jump a (n+1) by omega)
    rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast] at h1
    change mag a n * c.natAbs = B * mag a (n+1) at h1
    refine ⟨⟨c.natAbs,h1.symm⟩,?_⟩
    apply Nat.le_of_mul_le_mul_left _ hB
    rw [mul_left_comm B,← h1, mul_left_comm (cancel a n),mul_comm B]
    exact Nat.mul_le_mul_left _ hl
  exact h.sylvester_of_fractional B hB (he.mono fun _ hh => hh.1) (he.mono fun _ hh => hh.2)

end Hyp
end
end E243
