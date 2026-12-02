/- GID: D5/S3/Combinatorics/Partitions/KPlancherel/ScalarLowering
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Partitions/KPlancherel/ScalarLowering
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Scalar lowering and successive transfers on constant intervals. -/

import D5.S3.Combinatorics.Partitions.KPlancherel.ScalarRoots

/-! Scalar lowering and successive transfers on constant intervals. -/

set_option autoImplicit false

open scoped BigOperators

namespace D5.S3.Combinatorics.Partitions.KPlancherelComplement

variable {k : ℕ}

theorem weightRoots_lower {n : ℕ} (v : Fin n → ℤ) (i : Fin n) (hi : v i ≤ k)
    (d : Fin n) (hd : (d.val : ℤ) = i.val + (k : ℤ) + 1 - v i) :
    (i, d) ∈ weightRoots k (v - Pi.single i 1) ∧
    (weightRoots k (v - Pi.single i 1)).erase (i, d) = weightRoots k v := by
  have hid : i < d := by rw [Fin.lt_def]; omega
  constructor
  · simp [weightRoots, hid]
    omega
  · ext ⟨a, b⟩
    simp only [weightRoots, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
      true_and, Pi.sub_apply, Pi.single_apply]
    by_cases ha : a = i
    · subst a
      by_cases hb : b = d
      · subst b
        simp
        omega
      · simp [hb]
        have hval : b.val ≠ d.val := fun h => hb (Fin.ext h)
        omega
    · simp [ha]

theorem weightRoots_lower_of_outside {n : ℕ} (v : Fin n → ℤ) (i : Fin n)
    (hd : (n : ℤ) ≤ i.val + (k : ℤ) + 1 - v i) :
    weightRoots k (v - Pi.single i 1) = weightRoots k v := by
  ext ⟨a, b⟩
  simp only [weightRoots, Finset.mem_filter, Finset.mem_univ, true_and,
    Pi.sub_apply, Pi.single_apply]
  by_cases ha : a = i
  · subst a
    simp
    have hb := b.isLt
    omega
  · simp [ha]

/-- One adjacent transfer in scalar straightening, corresponding to BMPS Lemma 7.4. -/
private theorem weightValue_straighten_adjacent {n : ℕ} (v : Fin n → ℤ)
    {a b c : Fin n} (hab : b.val = a.val + 1) (hv : v a + 1 = v b) (hb : v b ≤ k)
    (hS : weightBoundary k v a b = {(c, a)}) :
    weightValue k v = weightValue k (v + (Pi.single c 1 - Pi.single b 1)) := by
  have hc : (c, a) ∈ weightBoundary k v a b := by simp [hS]
  obtain ⟨hcroot, _, hcut⟩ := Finset.mem_filter.mp hc
  have hca : c < a := (Finset.mem_filter.mp hcroot).2.1
  have hcut' : (b.val : ℤ) + v c = c.val + (k : ℤ) + 1 := hcut
  have hab' : a < b := Fin.lt_def.mpr (by omega)
  let u : Fin n → ℤ := v + Pi.single c 1
  let w : Fin n → ℤ := u - Pi.single b 1
  have hw : v + (Pi.single c 1 - Pi.single b 1) = w := by dsimp [w, u]; abel
  have hua : u a = v a := by simp [u, hca.ne']
  have hub : u b = v b := by simp [u, (hca.trans hab').ne']
  have hE : weightRoots k u = (weightRoots k v).erase (c, a) := by
    ext ⟨i, j⟩
    by_cases hi : i = c
    · subst i
      by_cases hj : j = a
      · subst j
        simp [weightRoots, u, hca]
        omega
      · have hj' : j.val ≠ a.val := fun h => hj (Fin.ext h)
        simp [weightRoots, u, hj]
        omega
    · simp [weightRoots, u, hi]
  have ht := weightRoots_twin_sdiff v hab hv hb
  rw [hS, Finset.sdiff_singleton_eq_erase, ← hE] at ht
  rw [weightValue, weightValue, hw, weightValue_transfer_to_boundary v hab hv hb hS, ← hE, hw]
  let d : ℤ := b.val + (k : ℤ) + 1 - u b
  by_cases hd : d < n
  · have hd0 : 0 ≤ d := by dsimp [d]; omega
    let j : Fin n := ⟨d.toNat, by omega⟩
    have hj : (j.val : ℤ) = d := Int.toNat_of_nonneg hd0
    obtain ⟨hp, hr⟩ := weightRoots_lower u b (hub ▸ hb) j hj
    have hbj : b < j := (Finset.mem_filter.mp hp).2.1
    have hshift : w + (Pi.single b 1 - Pi.single j 1) = u - Pi.single j 1 := by
      dsimp [w]
      abel
    let t : Fin n → ℤ := u - Pi.single j 1
    have hvalue : t a + 1 = t b := by
      simpa [t, Pi.single_eq_of_ne (hab'.trans hbj).ne, Pi.single_eq_of_ne hbj.ne, hua, hub]
        using hv
    change evalFiniteRoots reciprocalFactorial (weightRoots k u) w =
      evalFiniteRoots reciprocalFactorial (weightRoots k w) w
    rw [show weightRoots k w = weightRoots k (u - Pi.single b 1) from rfl,
      evalFiniteRoots_erase _ hp, hr, hshift, ht.eval_zero reciprocalFactorial _ hvalue, sub_zero]
  · have he := weightRoots_lower_of_outside u b (not_lt.mp hd)
    change evalFiniteRoots reciprocalFactorial (weightRoots k u) w =
      evalFiniteRoots reciprocalFactorial (weightRoots k (u - Pi.single b 1)) w
    rw [he]

def transferInterval {n : ℕ} (v : Fin n → ℤ) (c b t : ℕ) (i : Fin n) : ℤ :=
  v i + (if c ≤ i.val ∧ i.val < c + t then 1 else 0) -
    (if b ≤ i.val ∧ i.val < b + t then 1 else 0)

private theorem transferInterval_zero {n : ℕ} (v : Fin n → ℤ) (c b : ℕ) :
    transferInterval v c b 0 = v := by
  funext i
  have h (j : ℕ) : ¬ (j ≤ i.val ∧ i.val < j) := fun h => (Nat.not_lt_of_ge h.1) h.2
  simp only [transferInterval, ite_eq_right (h c), ite_eq_right (h b),
    add_zero, sub_zero]

private theorem transferInterval_succ {n : ℕ} (v : Fin n → ℤ) (c b : Fin n) (t : ℕ)
    (hc : c.val + t < n) (hb : b.val + t < n) :
    transferInterval v c.val b.val (t + 1) = transferInterval v c.val b.val t +
      (Pi.single (⟨c.val + t, hc⟩ : Fin n) 1 - Pi.single (⟨b.val + t, hb⟩ : Fin n) 1) := by
  funext i
  have interval (j : Fin n) (hj : j.val + t < n) :
      (if j.val ≤ i.val ∧ i.val < j.val + (t + 1) then (1 : ℤ) else 0) =
        (if j.val ≤ i.val ∧ i.val < j.val + t then 1 else 0) +
          (Pi.single (⟨j.val + t, hj⟩ : Fin n) (1 : ℤ) : Fin n → ℤ) i := by
    let q : Fin n := ⟨j.val + t, hj⟩
    by_cases he : i = q
    · subst i
      have hin : j.val ≤ q.val ∧ q.val < j.val + (t + 1) := by dsimp [q]; omega
      simp [hin, q]
    · have hne : i.val ≠ j.val + t := fun h => he (Fin.ext h)
      have hiff : (j.val ≤ i.val ∧ i.val < j.val + (t + 1)) ↔
          (j.val ≤ i.val ∧ i.val < j.val + t) := by omega
      change _ = _ + (Pi.single q (1 : ℤ) : Fin n → ℤ) i
      simp only [hiff, Pi.single_eq_of_ne he, add_zero]
  unfold transferInterval
  simp only [Pi.add_apply, Pi.sub_apply, interval c hc, interval b hb]
  abel

/-- Apply adjacent straightening across two constant intervals. The strict inequalities
on the original column thresholds isolate the raising root at each intermediate step. -/
private theorem weightValue_straighten_interval {n : ℕ} (v : Fin n → ℤ) (c b a : Fin n)
    (h : ℕ) (hab : b.val = a.val + 1) (hsep : c.val + h < b.val)
    (hfit : b.val + h ≤ n)
    (hdefect : v a + 1 = v b) (hbound : v b ≤ k)
    (hleft : ∀ i : Fin n, c.val ≤ i.val → i.val < c.val + h → v i = v c)
    (hright : ∀ i : Fin n, b.val ≤ i.val → i.val < b.val + h → v i = v b)
    (hcut : (b.val : ℤ) + v c = c.val + (k : ℤ) + 1)
    (hstrict : ∀ j : Fin n, c.val ≤ j.val → j.val < c.val + h →
      ∀ i : Fin n, i.val < b.val + h →
        (i < j → (i.val : ℤ) + (k : ℤ) + 1 - v i < j.val + k + 1 - v j) ∧
        (j < i → (j.val : ℤ) + (k : ℤ) + 1 - v j < i.val + k + 1 - v i)) :
    weightValue k v = weightValue k (transferInterval v c.val b.val h) := by
  have steps (t : ℕ) (ht : t ≤ h) :
      weightValue k v = weightValue k (transferInterval v c.val b.val t) := by
    induction t with
    | zero =>
      rw [transferInterval_zero]
    | succ t ih =>
      have ht' : t < h := by omega
      let q : Fin n := ⟨b.val + t, by omega⟩
      let p : Fin n := ⟨a.val + t, by omega⟩
      let r : Fin n := ⟨c.val + t, by omega⟩
      let w := transferInterval v c.val b.val t
      have hpq : q.val = p.val + 1 := by simp [p, q, hab, Nat.add_right_comm]
      have hrv : w r = v c := by
        rw [show v c = v r from (hleft r (by dsimp [r]; omega) (by dsimp [r]; omega)).symm]
        unfold w transferInterval
        rw [ite_eq_right (show ¬ (c.val ≤ r.val ∧ r.val < c.val + t) by dsimp [r]; omega),
          ite_eq_right (show ¬ (b.val ≤ r.val ∧ r.val < b.val + t) by dsimp [r]; omega)]
        simp
      have hqv : w q = v b := by
        rw [show v b = v q from (hright q (by dsimp [q]; omega) (by dsimp [q]; omega)).symm]
        unfold w transferInterval
        rw [ite_eq_right (show ¬ (c.val ≤ q.val ∧ q.val < c.val + t) by dsimp [q]; omega),
          ite_eq_right (show ¬ (b.val ≤ q.val ∧ q.val < b.val + t) by dsimp [q]; omega)]
        simp
      have hpv : w p + 1 = w q := by
        rw [hqv]
        by_cases ht0 : t = 0
        · subst t
          simpa [w, transferInterval_zero, p] using hdefect
        · have he := hright p (by dsimp [p]; omega) (by dsimp [p]; omega)
          unfold w transferInterval
          rw [ite_eq_right (show ¬ (c.val ≤ p.val ∧ p.val < c.val + t) by dsimp [p]; omega),
            ite_eq_left (show b.val ≤ p.val ∧ p.val < b.val + t by dsimp [p]; omega), he]
          omega
      have hmem (i : Fin n) : (i, p) ∈ weightBoundary k w p q ↔
          i < p ∧ (q.val : ℤ) + w i = i.val + (k : ℤ) + 1 := by
        simp only [weightBoundary, weightRoots, Finset.mem_filter, Finset.mem_univ,
          true_and, and_assoc, true_and]
        have hq := hpq
        constructor
        · intro x
          exact ⟨x.1, x.2.2⟩
        · rintro ⟨hi, he⟩
          exact ⟨hi, by omega, he⟩
      have hcutr : (q.val : ℤ) + w r = r.val + (k : ℤ) + 1 := by
        rw [hrv]
        dsimp [q, r]
        omega
      have hboundary : weightBoundary k w p q = {(r, p)} := by
        ext ⟨i, j⟩
        by_cases hj : j = p
        · subst j
          simp only [hmem, Finset.mem_singleton, Prod.mk.injEq, eq_self, and_true]
          constructor
          · rintro ⟨hi, he⟩
            by_contra hne
            have hi' : i.val < b.val + h := by rw [Fin.lt_def] at hi; dsimp [p] at hi; omega
            have hh := hstrict r (by dsimp [r]; omega) (by dsimp [r]; omega) i hi'
            have hre : v r = v c := hleft r (by dsimp [r]; omega) (by dsimp [r]; omega)
            rcases lt_or_gt_of_ne hne with hil | hri
            · have hc' := hh.1 hil
              have hnot : ¬ (b.val ≤ i.val ∧ i.val < b.val + t) := by
                rw [Fin.lt_def] at hil
                dsimp [r] at hil
                omega
              have hle : v i ≤ w i := by
                simp only [w, transferInterval, ite_eq_right hnot, sub_zero]
                split <;> omega
              omega
            · have hc' := hh.2 hri
              have hnot : ¬ (c.val ≤ i.val ∧ i.val < c.val + t) := by
                rw [Fin.lt_def] at hri
                dsimp [r] at hri
                omega
              have hle : w i ≤ v i := by
                simp only [w, transferInterval, ite_eq_right hnot, add_zero]
                split <;> omega
              omega
          · rintro rfl
            exact ⟨Fin.lt_def.mpr (by dsimp [r, p]; omega), hcutr⟩
        · simp [weightBoundary, hj]
      have he := weightValue_straighten_adjacent w hpq hpv (hqv ▸ hbound) hboundary
      rw [transferInterval_succ v c b t r.isLt q.isLt]
      exact (ih (by omega)).trans he
  exact steps h le_rfl

theorem sum_transferInterval {n : ℕ} (v : Fin n → ℤ) (c b : Fin n) (h : ℕ)
    (hc : c.val + h ≤ n) (hb : b.val + h ≤ n) :
    ∑ i, transferInterval v c.val b.val h i = ∑ i, v i := by
  induction h with
  | zero => rw [transferInterval_zero]
  | succ h ih =>
    rw [transferInterval_succ v c b h (by omega) (by omega)]
    simpa [Pi.add_apply, Pi.sub_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib] using
      ih (by omega) (by omega)

private theorem transferInterval_cancel_middle {n : ℕ} (v : Fin n → ℤ) (a b c h : ℕ) :
    transferInterval (transferInterval v b c h) a b h = transferInterval v a c h := by
  funext i
  simp only [transferInterval]
  abel

theorem boundedWeight_add_interval {n : ℕ} {v : Fin n → ℤ}
    (hv : boundedWeight k v) (c : Fin n) (h : ℕ) (hk : v c < k)
    (hstart : ∀ i, i < c → v c < v i) :
    boundedWeight k (fun i => v i + if c.val ≤ i.val ∧ i.val < c.val + h then 1 else 0) := by
  constructor
  · intro i j hij
    have hmono := hv.1 hij
    dsimp only
    split_ifs with hj hi <;> try omega
    have hi' : i < c := Fin.lt_def.mpr (by rw [Fin.le_def] at hij; omega)
    have hj' : c ≤ j := Fin.le_def.mpr hj.1
    have he := hstart i hi'
    have hle := hv.1 hj'
    omega
  · intro i
    have hi := hv.2 i
    dsimp only
    split_ifs with h
    · have hle := hv.1 (Fin.le_def.mpr h.1)
      omega
    · omega

theorem boundedWeight_sub_interval {n : ℕ} {v : Fin n → ℤ}
    (hv : boundedWeight k v) (z : Fin n) (h : ℕ)
    (hpos : ∀ i : Fin n, z.val ≤ i.val → i.val < z.val + h → 0 < v i)
    (hend : ∀ i j : Fin n, z.val ≤ i.val → i.val < z.val + h → z.val + h ≤ j.val →
      v j < v i) :
    boundedWeight k (fun i => v i - if z.val ≤ i.val ∧ i.val < z.val + h then 1 else 0) := by
  constructor
  · intro i j hij
    have hmono := hv.1 hij
    by_cases hi : z.val ≤ i.val ∧ i.val < z.val + h
    · by_cases hj : z.val ≤ j.val ∧ j.val < z.val + h
      · simpa only [ite_eq_left hi, ite_eq_left hj, sub_le_sub_iff_right] using hmono
      have htop : z.val + h ≤ j.val := by rw [Fin.le_def] at hij; omega
      have he := hend i j hi.1 hi.2 htop
      simp only [ite_eq_left hi, ite_eq_right hj, sub_zero]
      omega
    · simp only [ite_eq_right hi, sub_zero]
      split <;> omega
  · intro i
    have hi := hv.2 i
    dsimp only
    split_ifs with h
    · have := hpos i h.1 h.2
      omega
    · omega

theorem coverWeight_values {n : ℕ} (v : Fin n → ℤ) (z b c : Fin n)
    (hb : b.val = z.val + 1) (h : ℕ) :
    transferInterval (v - Pi.single z 1) c.val b.val h =
      fun i => v i + (if c.val ≤ i.val ∧ i.val < c.val + h then 1 else 0) -
        (if z.val ≤ i.val ∧ i.val < z.val + (h + 1) then 1 else 0) := by
  funext i
  simp only [transferInterval, Pi.sub_apply]
  by_cases hi : i = z
  · subst i
    have h1 : ¬ (b.val ≤ z.val ∧ z.val < b.val + h) := by omega
    have h2 : z.val ≤ z.val ∧ z.val < z.val + (h + 1) := by omega
    simp only [Pi.single_eq_same, ite_eq_right h1, ite_eq_left h2, sub_zero]
    abel
  · have hne : i.val ≠ z.val := fun h => hi (Fin.ext h)
    have he : (b.val ≤ i.val ∧ i.val < b.val + h) ↔
        (z.val ≤ i.val ∧ i.val < z.val + (h + 1)) := by omega
    simp only [Pi.single_eq_of_ne hi, sub_zero, he]

theorem coverWeight_bounded {n : ℕ} {v : Fin n → ℤ} (hv : boundedWeight k v)
    (z b c : Fin n) (hb : b.val = z.val + 1) (h : ℕ) (hsep : c.val + h ≤ z.val)
    (hc : v c < k) (hstart : ∀ i, i < c → v c < v i)
    (hpos : ∀ i : Fin n, z.val ≤ i.val → i.val < z.val + (h + 1) → 0 < v i)
    (hend : ∀ i j : Fin n, z.val ≤ i.val → i.val < z.val + (h + 1) →
      z.val + (h + 1) ≤ j.val → v j < v i) :
    boundedWeight k (transferInterval (v - Pi.single z 1) c.val b.val h) := by
  rw [coverWeight_values v z b c hb h]
  let u (i : Fin n) : ℤ := v i + if c.val ≤ i.val ∧ i.val < c.val + h then 1 else 0
  have hu (i : Fin n) (hi : z.val ≤ i.val) : u i = v i := by
    simp only [u, ite_eq_right (show ¬ (c.val ≤ i.val ∧ i.val < c.val + h) by omega), add_zero]
  have hub : boundedWeight k u := boundedWeight_add_interval hv c h hc hstart
  apply boundedWeight_sub_interval (v := u) hub
  · intro i hi ht
    rw [hu i hi]
    exact hpos i hi ht
  · intro i j hi ht hj
    rw [hu i hi, hu j (by omega)]
    exact hend i j hi ht hj

theorem transferInterval_self {n : ℕ} (v : Fin n → ℤ) (b h : ℕ) :
    transferInterval v b b h = v := by
  funext i
  simp [transferInterval]

/-- Transport the raised interval from a mirror pair to its preceding row block. -/
theorem weightValue_cover_step {n : ℕ} {v : Fin n → ℤ}
    (hv : boundedWeight k v) (z b a s c : Fin n) (h : ℕ)
    (hb : b.val = z.val + 1) (hs : s.val = a.val + 1) (hsep : c.val + h < s.val)
    (hsize : s.val + h ≤ n) (hlower : s = b ∨ s.val + h ≤ z.val)
    (heq : v a = v s) (hsbound : s ≠ b → v s < k)
    (hleft : ∀ i : Fin n, c.val ≤ i.val → i.val < c.val + h → v i = v c)
    (hright : ∀ i : Fin n, s.val ≤ i.val → i.val < s.val + h → v i = v s)
    (hcut : (s.val : ℤ) + v c = c.val + (k : ℤ) + 1) :
    weightValue k (transferInterval (v - Pi.single z 1) s.val b.val h) =
      weightValue k (transferInterval (v - Pi.single z 1) c.val b.val h) := by
  let w := transferInterval (v - Pi.single z 1) s.val b.val h
  have hval (i : Fin n) :
      w i = v i + (if s.val ≤ i.val ∧ i.val < s.val + h then 1 else 0) -
        (if z.val ≤ i.val ∧ i.val < z.val + (h + 1) then 1 else 0) :=
    congrFun (coverWeight_values v z b s hb h) i
  by_cases hzero : h = 0
  · simp [hzero, transferInterval_zero]
  have hpos : 0 < h := Nat.pos_of_ne_zero hzero
  have hbefore (i : Fin n) (hi : i.val < s.val) (hiz : i < z) : w i = v i := by
    rw [hval, ite_eq_right (show ¬ (s.val ≤ i.val ∧ i.val < s.val + h) by omega),
      ite_eq_right (show ¬ (z.val ≤ i.val ∧ i.val < z.val + (h + 1)) by
        rw [Fin.lt_def] at hiz; omega), add_zero, sub_zero]
  have hleft' (i : Fin n) (hi : c.val ≤ i.val) (hip : i.val < c.val + h) :
      w i = w c := by
    have hsz : c.val + h ≤ z.val := by
      rcases hlower with he | hle
      · rw [he] at hsep
        omega
      · omega
    rw [hbefore i (by omega) (Fin.lt_def.mpr (by omega)),
      hbefore c (by omega) (Fin.lt_def.mpr (by omega))]
    exact hleft i hi hip
  have hrise (i : Fin n) (hi : s.val ≤ i.val) (hip : i.val < s.val + h) :
      w i = v i + if s = b then 0 else 1 := by
    rw [hval, ite_eq_left ⟨hi, hip⟩]
    by_cases he : s = b
    · rw [ite_eq_left he]
      rw [he] at hi hip
      rw [ite_eq_left (show z.val ≤ i.val ∧ i.val < z.val + (h + 1) by omega)]
      omega
    · rw [ite_eq_right he]
      have hsz := hlower.resolve_left he
      rw [ite_eq_right (show ¬ (z.val ≤ i.val ∧ i.val < z.val + (h + 1)) by omega)]
      omega
  have hsval := hrise s le_rfl (by omega)
  have hdefect : w a + 1 = w s := by
    by_cases he : s = b
    · have haz : a = z := Fin.ext (by rw [he] at hs; omega)
      subst a
      rw [hsval, hval, ite_eq_left he,
        ite_eq_right (show ¬ (s.val ≤ z.val ∧ z.val < s.val + h) by rw [he]; omega),
        ite_eq_left (show z.val ≤ z.val ∧ z.val < z.val + (h + 1) by omega)]
      omega
    · have hsz := hlower.resolve_left he
      rw [hsval, ite_eq_right he, hbefore a (by omega) (Fin.lt_def.mpr (by omega)), heq]
  have hbound : w s ≤ k := by
    rw [hsval]
    by_cases he : s = b
    · simpa [he] using (hv.2 s).2
    · rw [ite_eq_right he]
      have he' := hsbound he
      omega
  have hcval : w c = v c := by
    apply hbefore c (by omega)
    rcases hlower with he | hle
    · rw [he] at hsep
      exact Fin.lt_def.mpr (by omega)
    · exact Fin.lt_def.mpr (by omega)
  have hstrict (j : Fin n) (hj : c.val ≤ j.val) (hjt : j.val < c.val + h)
      (i : Fin n) (_hi : i.val < s.val + h) :
      (i < j → (i.val : ℤ) + (k : ℤ) + 1 - w i < j.val + k + 1 - w j) ∧
      (j < i → (j.val : ℤ) + (k : ℤ) + 1 - w j < i.val + k + 1 - w i) := by
    have hjval := (hleft' j hj hjt).trans hcval
    have hjv := hleft j hj hjt
    constructor
    · intro hij
      have hmono := hv.1 hij.le
      rw [Fin.lt_def] at hij
      have hiz : i < z := by
        apply Fin.lt_def.mpr
        rcases hlower with he | hle
        · rw [he] at hsep
          omega
        · omega
      rw [hjval, hbefore i (by omega) hiz]
      omega
    · intro hji
      have hmono := hv.1 hji.le
      rw [Fin.lt_def] at hji
      rw [hjval, hval]
      split_ifs with hp hn hn <;> omega
  have hstep := weightValue_straighten_interval w c s a h hs hsep hsize hdefect hbound hleft'
    (fun i hi ht => by rw [hrise i hi ht, hsval, hright i hi ht]) (by rwa [hcval]) hstrict
  rw [show w = transferInterval (v - Pi.single z 1) s.val b.val h from rfl,
    transferInterval_cancel_middle] at hstep
  exact hstep

end D5.S3.Combinatorics.Partitions.KPlancherelComplement
