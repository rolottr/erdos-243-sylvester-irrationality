import Mathlib

/-!
A bounded denominator for successive jump ratios rules out escape when
the jumps before reduction do not decrease in magnitude. Write d for the
absolute jump, B for a common denominator and k for B d'/d. At the first
passage of (B+1)L by x = ⌊u/d⌋, the last ascent from BL consists entirely
of unit steps. A large prime acquired on this ascent blocks a second rise.
-/

namespace E243
open Filter

structure Step (a u v g d k : ℕ → ℕ) (B i : ℕ) : Prop where
  digit : 1 < a i
  red : (u i).Coprime (v i)
  den : g i * v (i+1) = v i * a i
  num : g i * u (i+1) + v i = u i * a i
  gp : 0 < g i
  dp : 0 < d i
  kp : 0 < k i
  bp : 0 < B
  factor : B * d (i+1) = k i * d i
  steady : B ≤ g i * k i
  rigid : g i * k i = B → g i = 1 ∧ d (i+1) = d i
  move : g i * u (i+1) = u i + d i ∨ u i = g i * u (i+1) + d i

namespace Chain

variable {a u v g d k : ℕ → ℕ} {N i j s n p L B : ℕ}

def x (u d : ℕ → ℕ) (i : ℕ) := u i / d i

theorem contract (h : Step a u v g d k B i) :
    g i * k i * x u d (i+1) < B * (x u d i + 2) := by
  have ha : g i * u (i+1) < (x u d i + 2) * d i := by
    have hu : u i < (x u d i + 1) * d i :=
      (Nat.div_lt_iff_lt_mul h.dp).mp (Nat.lt_succ_self _)
    rw [show x u d i + 2 = x u d i + 1 + 1 by omega, add_mul,one_mul]
    rcases h.move with he | he <;> omega
  apply Nat.lt_of_mul_lt_mul_right (a := d i)
  calc
    _ = B * (g i * (x u d (i+1) * d (i+1))) := by
      rw [show g i * k i * x u d (i+1) * d i =
        g i * x u d (i+1) * (k i * d i) by ring, ← h.factor]
      ring
    _ ≤ B * (g i * u (i+1)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.div_mul_le_self _ _))
    _ < _ := by rw [mul_assoc B (x u d i + 2)]; exact Nat.mul_lt_mul_of_pos_left ha h.bp

theorem slow (h : Step a u v g d k B i) : x u d (i+1) ≤ x u d i + 1 := by
  have hc := (Nat.mul_le_mul_right (x u d (i+1)) h.steady).trans_lt (contract h)
  exact Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_left hc)

structure Rise (u g d k : ℕ → ℕ) (B N L s n : ℕ) : Prop where
  left : N ≤ s
  right : s < n
  first : x u d s = B * L
  last : x u d n = (B+1) * L
  before : ∀ i, N ≤ i → i < n → x u d i < (B+1) * L
  units : ∀ i, s ≤ i → i < n → g i = 1 ∧ d (i+1) = d i
  length : L ≤ n - s

theorem rise (H : ∀ i ≥ N, Step a u v g d k B i)
    (diverges : Tendsto (x u d) atTop atTop) (hL : x u d N ≤ L) (hp : 0 < L) :
    ∃ s n, Rise u g d k B N L s n := by
  have bp := (H N le_rfl).bp
  have hBL := Nat.le_mul_of_pos_left L bp
  have htop : (B+1) * L = B*L + L := by ring
  have he : ∃ t, N ≤ t ∧ (B+1) * L ≤ x u d t :=
    ((eventually_ge_atTop N).and (diverges.eventually (eventually_ge_atTop _))).exists
  let n := Nat.find he
  have hn : N ≤ n ∧ (B+1) * L ≤ x u d n := Nat.find_spec he
  have hb : ∀ i, N ≤ i → i < n → x u d i < (B+1) * L := by
    intro i hi hin
    exact lt_of_not_ge (fun hx => Nat.find_min he hin ⟨hi, hx⟩)
  let s := Nat.findGreatest (fun j => x u d j ≤ B * L) n
  have hs : x u d s ≤ B * L := Nat.findGreatest_spec (P := fun j => x u d j ≤ B * L) hn.1 (hL.trans hBL)
  have upper : ∀ i, s < i → i ≤ n → B * L < x u d i := by
    intro i hi hin
    exact lt_of_not_ge (Nat.findGreatest_is_greatest (P := fun j => x u d j ≤ B * L) hi hin)
  have hNs : N ≤ s := le_of_not_gt fun h => (upper N h hn.1).not_ge (hL.trans hBL)
  have hsn : s < n := by
    have := Nat.findGreatest_le (P := fun j => x u d j ≤ B * L) n
    change s ≤ n at this
    exact lt_of_le_of_ne this (fun e => by rw [e] at hs; omega)
  have first : x u d s = B * L := by
    have := upper (s+1) (by omega) (by omega)
    have := slow (H s hNs)
    omega
  have last : x u d n = (B+1) * L := by
    have h1 := hb (n-1) (by omega) (by omega)
    have h2 := slow (H (n-1) (by omega))
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at h2
    omega
  refine ⟨s,n,hNs,hsn,first,last,hb,?_,?_⟩
  · intro i hi hin
    have h := H i (by omega)
    have ha := upper (i+1) (by omega) hin
    have hc := contract h
    have hi' := hb i (by omega) hin
    apply h.rigid
    apply le_antisymm _ h.steady
    by_contra! hbig
    have hl := Nat.mul_le_mul (show B+1 ≤ g i * k i from hbig)
      (show B*L+1 ≤ x u d (i+1) from ha)
    have hu := Nat.mul_le_mul_left B (show x u d i + 2 ≤ (B+1)*L + 1 by omega)
    have hh : B * ((B+1)*L + 1) < (B+1) * (B*L+1) := by nlinarith
    omega
  · have aux : ∀ t, s ≤ t → x u d t + s ≤ B * L + t := by
      intro t ht
      induction t, ht using Nat.le_induction with
      | base => omega
      | succ t ht ih =>
        have := slow (H t (by omega))
        omega
    have := aux n hsn.le
    omega

theorem persist (H : ∀ i ≥ N, Step a u v g d k B i)
    (hNi : N ≤ i) (hij : i ≤ j) (hp : p.Prime)
    (hg : ∀ t, i ≤ t → t < j → g t < p) (hpi : p ∣ v i) : p ∣ v j := by
  induction j, hij using Nat.le_induction with
  | base => exact hpi
  | succ j hj ih =>
    have hv := ih fun t ht htj => hg t ht (by omega)
    have h := H j (by omega)
    have hprod : p ∣ g j * v (j+1) := by
      rw [h.den]
      exact dvd_mul_of_dvd_left hv _
    exact (hp.dvd_mul.mp hprod).resolve_left fun hpg =>
      (hg j hj (by omega)).not_ge (Nat.le_of_dvd h.gp hpg)

theorem fresh (H : ∀ i ≥ N, Step a u v g d k B i)
    (r : Rise u g d k B N L s n) :
    ∃ p, p.Prime ∧ L ≤ p ∧ p ∣ v n := by
  let f := fun t => (a t).minFac
  have hN := r.left
  have hp : ∀ i, s ≤ i → (f i).Prime :=
    fun i hi => Nat.minFac_prime (ne_of_gt (H i (by omega)).digit)
  have hdiv : ∀ i j, s ≤ i → i < j → j ≤ n → f i ∣ v j := by
    intro i j hi hij hj
    have h := H i (by omega)
    apply persist H (i := i+1) (by omega) hij (hp i hi)
    · intro t h1 h2
      rw [(r.units t (by omega) (by omega)).1]
      exact (hp i hi).one_lt
    · have he := h.den
      rw [(r.units i hi (by omega)).1, one_mul] at he
      rw [he]
      exact dvd_mul_of_dvd_right (Nat.minFac_dvd _) _
  by_contra! hsmall
  have hlt : ∀ i, s ≤ i → i < n → f i < L := by
    intro i hi hin
    exact lt_of_not_ge fun h => hsmall _ (hp i hi) h (hdiv i n hi hin le_rfl)
  have inj : Set.InjOn f ↑(Finset.Ico s n) := by
    have aux : ∀ i j, s ≤ i → i < j → j < n → f i ≠ f j := by
      intro i j hi hij hj eq
      have h := H j (by omega)
      have hd := hdiv i j hi hij hj.le
      rw [eq] at hd
      have hd' : f j ∣ u (j+1) := by
        have e := h.num
        rw [(r.units j (by omega) hj).1, one_mul] at e
        apply (Nat.dvd_add_iff_left hd).mpr
        rw [e]
        exact dvd_mul_of_dvd_right (Nat.minFac_dvd _) _
      exact (hp j (by omega)).ne_one
        ((Nat.Coprime.of_dvd hd' (hdiv j (j+1) (by omega) (by omega) hj)
          (H (j+1) (by omega)).red).eq_one_of_dvd (dvd_refl _))
    intro i hi j hj e
    simp only [Finset.mem_coe, Finset.mem_Ico] at hi hj
    exact le_antisymm (le_of_not_gt fun h => aux j i hj.1 h hi.2 e.symm)
      (le_of_not_gt fun h => aux i j hi.1 h hj.2 e)
  have card : (Finset.Ico s n).card ≤ (Finset.Ico 1 L).card := by
    apply Finset.card_le_card_of_injOn f _ inj
    intro i hi
    simp only [Finset.mem_coe, Finset.mem_Ico] at hi ⊢
    exact ⟨(hp i hi.1).one_lt.le, hlt i hi.1 hi.2⟩
  rw [Nat.card_Ico, Nat.card_Ico] at card
  have := r.length
  have := r.right
  omega


theorem walk (H : ∀ i ≥ N, Step a u v g d k B i)
    (r : Rise u g d k B N L s n) {t : ℕ} (ht : s ≤ t) (htn : t ≤ n) :
    d t = d s ∧ u t % d t = u s % d s := by
  have hN := r.left
  induction t, ht using Nat.le_induction with
  | base => exact ⟨rfl, rfl⟩
  | succ t ht ih =>
    obtain ⟨hd,hm⟩ := ih (by omega)
    have h := H t (by omega)
    obtain ⟨hg,e⟩ := r.units t ht htn
    refine ⟨e.trans hd, ?_⟩
    rw [e, ← hm]
    have hm' := h.move
    rw [hg, one_mul] at hm'
    rcases hm' with hj | hj
    · rw [hj, Nat.add_mod_right]
    · rw [hj, Nat.add_mod_right]

theorem hits (H : ∀ i ≥ N, Step a u v g d k B i)
    (r : Rise u g d k B N L s n) {y : ℕ} (hy : B*L ≤ y) (hy' : y ≤ (B+1)*L) :
    ∃ t, s ≤ t ∧ t ≤ n ∧ x u d t = y := by
  have he : ∃ t, s ≤ t ∧ y ≤ x u d t := ⟨n, r.right.le, r.last.symm ▸ hy'⟩
  let t := Nat.find he
  have ht : s ≤ t ∧ y ≤ x u d t := Nat.find_spec he
  have hn : t ≤ n := Nat.find_min' he ⟨r.right.le, r.last.symm ▸ hy'⟩
  refine ⟨t, ht.1, hn, ?_⟩
  rcases ht.1.eq_or_lt with e | e
  · rw [← e, r.first]
    rw [← e, r.first] at ht
    omega
  · have hb : x u d (t-1) < y := lt_of_not_ge fun h =>
      Nat.find_min he (show t - 1 < t by omega) ⟨by omega,h⟩
    have hN := r.left
    have hs := slow (H (t-1) (by omega))
    rw [Nat.sub_add_cancel (by omega : 1 ≤ t)] at hs
    omega

theorem blocked (H : ∀ i ≥ N, Step a u v g d k B i)
    (r : Rise u g d k B N (2*p) s n) (hp : p.Prime)
    (hv : p ∣ v s) (hd : ¬ p ∣ d s) : False := by
  let f := fun j => (u s % d s + (B*(2*p)+j)*d s) % p
  have hN := r.left
  have inj : Set.InjOn f ↑(Finset.range p) := by
    intro i hi j hj he
    simp only [Finset.mem_coe, Finset.mem_range] at hi hj
    have hm : u s % d s + (B*(2*p)+i)*d s ≡ u s % d s + (B*(2*p)+j)*d s [MOD p] := he
    have h1 := Nat.ModEq.add_left_cancel' _ hm
    have h2 := Nat.ModEq.cancel_right_of_coprime (hp.coprime_iff_not_dvd.mpr hd) h1
    exact (Nat.ModEq.add_left_cancel' _ h2).eq_of_lt_of_lt hi hj
  have card : (Finset.range p).card ≤ (Finset.Ico 1 p).card := by
    apply Finset.card_le_card_of_injOn f _ inj
    intro j hj
    simp only [Finset.mem_coe, Finset.mem_range, Finset.mem_Ico] at hj ⊢
    obtain ⟨t,hst,htn,hx⟩ := hits H r (y := B*(2*p)+j) (by omega) (by rw [add_mul,one_mul]; omega)
    obtain ⟨hdt,hmt⟩ := walk H r hst htn
    have hu := Nat.mod_add_div' (u t) (d t)
    unfold x at hx
    rw [hmt, hx, hdt] at hu
    have hvt : p ∣ v t := by
      apply persist H hN hst hp _ hv
      intro i hi hit
      rw [(r.units i hi (by omega)).1]
      exact hp.one_lt
    refine ⟨?_, Nat.mod_lt _ hp.pos⟩
    dsimp [f]
    rw [hu]
    apply Nat.pos_of_ne_zero
    intro hz
    exact hp.ne_one ((Nat.Coprime.of_dvd (Nat.dvd_iff_mod_eq_zero.mpr hz)
      hvt (H t (by omega)).red).eq_one_of_dvd (dvd_refl _))
  rw [Finset.card_range,Nat.card_Ico] at card
  have := hp.pos
  omega

/-- Two first passages suffice.  No monotonicity of the numerator or jump sign is used. -/
theorem impossible (H : ∀ i ≥ N, Step a u v g d k B i)
    (big : ∀ i ≥ N, 3*B*(B+1) ≤ x u d i) (diverges : Tendsto (x u d) atTop atTop) :
    False := by
  let L := x u d N + d N + 1
  obtain ⟨s,n,r⟩ := rise H diverges (L := L) (by unfold L; omega) (by unfold L; omega)
  obtain ⟨p,hp,hLp,hv⟩ := fresh H r
  have hL : x u d N < L ∧ d N < L := by unfold L; omega
  obtain ⟨z,m,R⟩ := rise H diverges (L := 2*p) (by omega) (by have := hp.pos; omega)
  have hz := R.left
  have hnz : n ≤ z := le_of_not_gt fun h => by
    have := r.before z hz h
    have := R.first
    have hb := (H N le_rfl).bp
    have := Nat.mul_le_mul_left B hLp
    have := Nat.le_mul_of_pos_left p hb
    nlinarith
  have small : ∀ i, N ≤ i → i < z → g i < p ∧ k i < p := by
    intro i hi hiz
    have hi' := R.before i hi (lt_trans hiz R.right)
    have h := H i hi
    have hc := contract h
    have h5 := Nat.mul_le_mul_left (g i * k i) (big (i+1) (by omega))
    have hu := Nat.mul_le_mul_left B (show x u d i + 2 ≤ (B+1)*(2*p)+1 by omega)
    have hR : B*((B+1)*(2*p)+1) ≤ p*(3*B*(B+1)) := by
      have hh := Nat.le_mul_of_pos_right B hp.pos
      nlinarith [Nat.zero_le (p*B*B)]
    have hk' : g i * k i < p := Nat.lt_of_mul_lt_mul_right
      (h5.trans_lt (hc.trans_le (hu.trans hR)))
    have hg := Nat.le_mul_of_pos_right (g i) h.kp
    have hk := Nat.le_mul_of_pos_left (k i) h.gp
    omega
  apply blocked H R hp
  · have hn := r.left.trans r.right.le
    exact persist H hn hnz hp (fun i hi hit => (small i (hn.trans hi) hit).1) hv
  · suffices ∀ t, N ≤ t → t ≤ z → ¬ p ∣ d t from this z hz le_rfl
    intro t ht
    induction t, ht using Nat.le_induction with
    | base =>
      intro _ hd
      have := Nat.le_of_dvd (H N le_rfl).dp hd
      omega
    | succ t ht ih =>
      intro htz hd
      have h := H t ht
      have hd := dvd_mul_of_dvd_right hd B
      rw [h.factor] at hd
      exact ih (by omega) ((hp.dvd_mul.mp hd).resolve_left fun e =>
        (small t ht htz).2.not_ge (Nat.le_of_dvd h.kp e))

end Chain
end E243
