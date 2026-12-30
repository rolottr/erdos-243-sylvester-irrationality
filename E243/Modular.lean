import E243.Reduction

namespace E243
open Filter Topology
noncomputable section

def defect (a : ℕ → ℕ) (n : ℕ) : ℤ :=
  (a (n+1) : ℤ) - ((a n : ℤ)^2 - a n + 1)

namespace Hyp
variable {a : ℕ → ℕ} {n : ℕ}

theorem transport (h : Hyp a) (hn : 0 < n) :
    (cancel a n : ℤ) * jump a (n+1) =
    jump a n * (a n : ℤ)^2 + (raw a n : ℤ) * defect a n := by
  obtain ⟨hu,hv⟩ := h.update hn
  have eq1 : (cancel a n : ℤ) * num a (n+1) = raw a n := by exact_mod_cast hu
  have eq2 : (cancel a n : ℤ) * den a (n+1) = (den a n : ℤ) * a n := by exact_mod_cast hv
  have eq3 : (den a n : ℤ) = num a n * (a n : ℤ) - raw a n := by
    have e : (raw a n : ℤ) + den a n = num a n * (a n : ℤ) := by exact_mod_cast h.raw_eq hn
    omega
  have eq4 : (raw a (n+1) : ℤ) = num a (n+1) * (a (n+1) : ℤ) - den a (n+1) := by
    have e : (raw a (n+1) : ℤ) + den a (n+1) = num a (n+1) * (a (n+1) : ℤ) := by
      exact_mod_cast h.raw_eq (show 0 < n+1 by omega)
    omega
  unfold jump defect
  rw [eq4, mul_sub, mul_sub, ← mul_assoc, eq1, eq2, eq3]
  ring

theorem modular (h : Hyp a) (hn : 0 < n) :
    (cancel a n : ℤ) * jump a (n+1) ≡ jump a n * (a n : ℤ)^2 [ZMOD raw a n] := by
  rw [h.transport hn]
  exact Int.ModEq.add_left _ (Int.modEq_zero_iff_dvd.mpr (dvd_mul_right _ _)) |>.trans
    (by rw [add_zero])

theorem den_modular (h : Hyp a) (hn : 0 < n) :
    (cancel a n : ℤ) * den a (n+1) ≡ -jump a n * (a n : ℤ)^2 [ZMOD raw a n] := by
  have e : (cancel a n : ℤ) * den a (n+1) = (den a n : ℤ) * a n := by
    exact_mod_cast (h.update hn).2
  have he : (raw a n : ℤ) + den a n = num a n * (a n : ℤ) := by exact_mod_cast h.raw_eq hn
  rw [e, Int.modEq_iff_dvd]
  refine ⟨(a n : ℤ) - (a n : ℤ)^2, ?_⟩
  unfold jump
  linear_combination (a n : ℤ) * -he

/-- No wraparound in the modular update implies a divisibility step. -/
theorem lift_jump (h : Hyp a) (hn : 0 < n) {c : ℤ}
    (hc : (a n : ℤ)^2 ≡ c [ZMOD raw a n])
    (hs : mag a n * c.natAbs + cancel a n * mag a (n+1) < raw a n) :
    jump a n ∣ jump a (n+1) := by
  have he := (h.modular hn).trans (hc.mul_left (jump a n))
  have hd := Int.modEq_iff_dvd.mp he
  have hn' := Int.natAbs_dvd_natAbs.mpr hd
  rw [Int.natAbs_natCast] at hn'
  have hu := Int.natAbs_sub_le (jump a n * c) ((cancel a n : ℤ) * jump a (n+1))
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast] at hu
  have hzero : (jump a n * c - (cancel a n : ℤ) * jump a (n+1)).natAbs = 0 := by
    by_contra! hne
    exact (not_le_of_gt (lt_of_le_of_lt hu hs)) (Nat.le_of_dvd (Nat.pos_of_ne_zero hne) hn')
  have e : jump a n * c = (cancel a n : ℤ) * jump a (n+1) := by omega
  have hcop := Nat.Coprime.of_dvd_right (show cancel a n ∣ raw a n from
    Nat.gcd_dvd_left _ _) (h.jump_coprime hn)
  apply Int.natAbs_dvd_natAbs.mp
  apply hcop.dvd_of_dvd_mul_left
  have ha := congrArg Int.natAbs e
  rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast] at ha
  rw [← ha]
  exact dvd_mul_right _ _

theorem sylvester_of_residue (h : Hyp a) {K : ℕ} (hK : 0 < K)
    (hc : ∀ᶠ n in atTop, ∃ c : ℤ, (a n : ℤ)^2 ≡ c [ZMOD raw a n] ∧
      K * (mag a n * c.natAbs) ≤ (K - 1) * raw a n) : Sylvester a := by
  apply h.sylvester_of_dvd
  filter_upwards [hc, (tendsto_add_atTop_nat 1).eventually (h.small K),
    eventually_gt_atTop 0] with n hh hs hn
  obtain ⟨c,hc',hsize⟩ := hh
  apply h.lift_jump hn hc'
  have hsm := Nat.mul_lt_mul_of_pos_left hs (h.cancel_pos hn)
  rw [(h.update hn).1, mul_left_comm] at hsm
  apply Nat.lt_of_mul_lt_mul_left (a := K)
  rw [mul_add]
  have eq : K * raw a n = (K-1) * raw a n + raw a n := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hK]
  omega

theorem sylvester_of_bounded_residue (h : Hyp a) {B : ℕ}
    (hc : ∀ᶠ n in atTop, ∃ c : ℤ, (a n : ℤ)^2 ≡ c [ZMOD raw a n] ∧ c.natAbs ≤ B) :
    Sylvester a := by
  apply h.sylvester_of_residue (K := 2) (by decide)
  filter_upwards [hc,h.small (2*B+1)] with n hh hs
  obtain ⟨c,hc',hle⟩ := hh
  refine ⟨c,hc',?_⟩
  have := Nat.mul_le_mul_left (mag a n) hle
  have hm : num a n ≤ raw a n + mag a n := by unfold mag jump; omega
  simp only [Nat.reduceSub,one_mul]
  nlinarith
end Hyp
end
end E243
