/- GID: D5/S1/FixedPoints/CyclicFiniteChainOrbitCounts
   generality: G
   mirror-B: D5/B/S1/FixedPoints/CyclicFiniteChainOrbitCounts
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact fixed-iterate counts for cyclic chains with ordinary and reversing rotation. -/

import D5.S1.FixedPoints.CyclicFiniteChains
import D5.S1.FixedPoints.OddCyclicFiniteChains
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Data.Nat.Periodic

/-! Fixed-iterate counts on the valid periodic restriction of synchronous cyclic chains. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S1.FixedPoints.CyclicFiniteChainOrbitCounts

open Function
open Fin.NatCast
open CyclicFiniteChains

private def Streams {α : Type*} (J : α → α) (k : ℕ) :=
  {u : ℕ → α // ∀ n, u (n + k) = J (u n)}

/-- A stream with prescribed return at the cut is freely determined by its first block. -/
private def streamEquiv {α : Type*} (J : α → α) (k : ℕ) (hk : 0 < k) :
    (Fin k → α) ≃ Streams J k where
  toFun w := ⟨fun n => J^[n / k] (w ⟨n % k, Nat.mod_lt _ hk⟩), fun n => by
    dsimp only
    simp only [Nat.add_mod_right, Nat.add_div_right _ hk, iterate_succ_apply']⟩
  invFun u i := u.val i
  left_inv w := by
    funext i
    simp [Nat.div_eq_of_lt i.isLt, Nat.mod_eq_of_lt i.isLt]
  right_inv u := by
    apply Subtype.ext
    funext n
    change J^[n / k] (u.val (n % k)) = u.val n
    have h (b q : ℕ) : J^[q] (u.val b) = u.val (b + k * q) := by
      induction q with
      | zero => simp
      | succ q ih => rw [iterate_succ_apply', ih, Nat.mul_succ, ← Nat.add_assoc, u.property]
    rw [h, Nat.mod_add_div]

private theorem period_gcd {α : Type*} {u : ℕ → α} {N t : ℕ} (hN : Periodic u N) :
    Periodic u t ↔ Periodic u (N.gcd t) := by
  let shift (v : ℕ → α) (n : ℕ) := v (n + 1)
  have hs (p n : ℕ) : shift^[p] u n = u (n + p) := by
    induction p generalizing n with
    | zero => simp
    | succ p ih =>
      rw [iterate_succ_apply']
      change shift^[p] u (n + 1) = _
      rw [ih]
      congr 1
      omega
  have bridge (p : ℕ) : IsPeriodicPt shift p u ↔ Periodic u p := by
    simp only [IsPeriodicPt, IsFixedPt, funext_iff, hs, Periodic]
  exact ⟨fun ht => (bridge _).mp ((bridge _).mpr hN |>.gcd ((bridge _).mpr ht)),
    fun hg => (bridge _).mp (((bridge _).mpr hg).trans_dvd (Nat.gcd_dvd_right N t))⟩

private theorem count_transport {α β : Type*} {P : α → Prop} {Q : β → Prop}
    (e : α ≃ β) (h : ∀ a, P a ↔ Q (e a)) :
    Nat.card {a // P a} = Nat.card {b // Q b} :=
  Nat.card_congr (e.subtypeEquiv h)

variable {k : ℕ} [NeZero k]

private def wordStream {α : Type*} (J : α → α) (base : Fin k) :
    (Fin k → α) ≃ Streams J k :=
  (Equiv.arrowCongr (Equiv.addLeft base).symm (Equiv.refl α)).trans
    (streamEquiv J k (NeZero.pos k))

private theorem wordStream_apply {α : Type*} (J : α → α) (base : Fin k)
    (w : Fin k → α) (n : ℕ) :
    (wordStream J base w).val n = J^[n / k] (w (base + (n : Fin k))) := by
  rfl

private def seamTick {α : Type*} (J : α → α) (base : Fin k)
    (w : Fin k → α) (i : Fin k) :=
  if i = base then J (w (i - 1)) else w (i - 1)

private theorem stream_tick {α : Type*} (J : α → α) (hJ : Involutive J) (base : Fin k)
    (w : Fin k → α) (n : ℕ) :
    (wordStream J base (seamTick J base w)).val (n + 1) = (wordStream J base w).val n := by
  rw [wordStream_apply, wordStream_apply, seamTick, Nat.cast_add, Nat.cast_one, ← add_assoc,
    add_sub_cancel_right]
  have h : base + (n : Fin k) + 1 = base ↔ k ∣ n + 1 := by
    rw [add_assoc, ← Nat.cast_one (R := Fin k), ← Nat.cast_add]
    calc
      base + ((n + 1 : ℕ) : Fin k) = base ↔ ((n + 1 : ℕ) : Fin k) = 0 := by
        constructor
        · intro he
          exact add_left_cancel (he.trans (add_zero base).symm)
        · intro he
          simp [he]
      _ ↔ k ∣ n + 1 := by rw [← Fin.val_eq_zero_iff, Fin.val_natCast, Nat.dvd_iff_mod_eq_zero]
  rw [if_congr h rfl rfl, Nat.succ_div]
  split
  · rw [iterate_succ_apply, hJ _]
  · rfl

private theorem word_period_iff {α : Type*} (J : α → α) (hJ : Involutive J) (base : Fin k)
    (w : Fin k → α) (t : ℕ) :
    IsPeriodicPt (seamTick J base) t w ↔ Periodic (wordStream J base w).val t := by
  have h (n : ℕ) : (wordStream J base ((seamTick J base)^[t] w)).val (n + t) =
      (wordStream J base w).val n := by
    induction t with
    | zero => simp
    | succ t ih => rw [iterate_succ_apply', Nat.add_succ, stream_tick J hJ, ih]
  refine ⟨fun ht n => ?_, fun ht => ?_⟩
  · simpa only [ht.eq] using h n
  ·
    change (seamTick J base)^[t] w = w
    apply (wordStream J base).injective
    apply Subtype.ext
    funext n
    -- Compare the streams at n + k * t, where the iterate relation applies.
    have hmove (u : Streams J k) (q : ℕ) :
        u.val (n + k * q) = J^[q] (u.val n) := by
      induction q with
      | zero => simp
      | succ q ih => rw [Nat.mul_succ, ← Nat.add_assoc, u.property, ih, iterate_succ_apply']
    have hkt : t ≤ k * t := Nat.le_mul_of_pos_left _ (NeZero.pos k)
    have hh := h (n + k * t - t)
    have hp := ht (n + k * t - t)
    rw [Nat.sub_add_cancel (by omega)] at hh hp
    exact (hJ.injective.iterate t) (by rw [← hmove, ← hmove, hh, hp])

private theorem streams_double {α : Type*} {J : α → α} (hJ : Involutive J)
    {m : ℕ} (u : Streams J m) : Periodic u.val (2 * m) := fun n => by
  rw [show 2 * m = m + m by omega, ← Nat.add_assoc, u.property, u.property, hJ]

private theorem period_shift_mod {α : Type*} {u : ℕ → α} {d : ℕ} (h : Periodic u d)
    (n m : ℕ) : u (n + m % d) = u (n + m) := by
  rw [← h.map_mod_nat (n + m % d), Nat.add_mod_mod, h.map_mod_nat]

private theorem count_rotation {α : Type*} (t : ℕ) :
    Nat.card {w : Fin k → α // IsPeriodicPt (fun (v : Fin k → α) i => v (i - 1)) t w} =
      Nat.card α ^ k.gcd t := by
  have e : seamTick (id : α → α) (0 : Fin k) = fun v i => v (i - 1) := by
    funext v i
    simp [seamTick]
  rw [← e, count_transport (Q := fun u : Streams (id : α → α) k => Periodic u.val t)
    (wordStream id (0 : Fin k)) (fun w => word_period_iff id (fun _ => rfl) 0 w t)]
  let g := k.gcd t
  have hg := Nat.gcd_pos_of_pos_left t (NeZero.pos k)
  have lift_period (u : Streams (id : α → α) g) : Periodic u.val k := by
    obtain ⟨q, hq⟩ := Nat.gcd_dvd_left k t
    rw [hq, Nat.mul_comm]
    exact (show Periodic u.val g from u.property).nat_mul q
  let E : {u : Streams (id : α → α) k // Periodic u.val t} ≃ Streams id g := {
    toFun u := ⟨u.val.val, (period_gcd (show Periodic u.val.val k from u.val.property)).mp u.property⟩
    invFun u := ⟨⟨u.val, lift_period u⟩, (period_gcd (lift_period u)).mpr u.property⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  rw [Nat.card_congr E, ← Nat.card_congr (streamEquiv id g hg), Nat.card_fun, Nat.card_fin]

private theorem fixed_rev_unique {r : ℕ} {a b : Fin r} (ha : a.rev = a) (hb : b.rev = b) :
    a = b := by
  apply Fin.ext
  have ea := congrArg Fin.val ha
  have eb := congrArg Fin.val hb
  simp only [Fin.val_rev] at ea eb
  have := a.isLt
  have := b.isLt
  omega

omit [NeZero k] in
private theorem count_rev_streams_of_dvd (r d : ℕ) (hd : d ∣ k) :
    Nat.card {u : Streams (Fin.rev : Fin r → Fin r) k // Periodic u.val d} =
      if Odd r then 1 else 0 := by
  let S := {u : Streams (Fin.rev : Fin r → Fin r) k // Periodic u.val d}
  have hfixed (u : S) (n : ℕ) : (u.val.val n).rev = u.val.val n := by
    rw [← u.val.property]
    simpa [Nat.mod_eq_zero_of_dvd hd] using (period_shift_mod u.property n k).symm
  let : Subsingleton S := ⟨fun u v => Subtype.ext (Subtype.ext
    (funext fun n => fixed_rev_unique (hfixed u n) (hfixed v n)))⟩
  split
  · rename_i h
    obtain ⟨a, rfl⟩ := h
    let b : Fin (2 * a + 1) := ⟨a, by omega⟩
    have hb : b.rev = b := Fin.ext (by simp [Fin.val_rev, b]; omega)
    let : Nonempty S := ⟨⟨⟨fun _ => b, fun _ => hb.symm⟩, fun _ => rfl⟩⟩
    exact Nat.card_unique
  · rename_i h
    let : IsEmpty S := ⟨fun u => h (by
      let a := u.val.val 0
      have ha := congrArg Fin.val (hfixed u 0)
      change a.rev.val = a.val at ha
      simp only [Fin.val_rev] at ha
      have := a.isLt
      exact ⟨a.val, by omega⟩)⟩
    exact Nat.card_eq_zero.mpr (Or.inl inferInstance)

omit [NeZero k] in
private theorem count_rev_streams_of_not_dvd (r d : ℕ) (hd : 0 < d)
    (h₂ : d ∣ 2 * k) (h₁ : ¬ d ∣ k) :
    Nat.card {u : Streams (Fin.rev : Fin r → Fin r) k // Periodic u.val d} = r ^ (d / 2) := by
  have he : k % d + k % d = d := by
    have hh : (k % d + k % d) % d = 0 := by
      rw [← Nat.add_mod, ← two_mul, Nat.mod_eq_zero_of_dvd h₂]
    have hne : k % d ≠ 0 := fun e => h₁ (Nat.dvd_of_mod_eq_zero e)
    have hlt := Nat.mod_lt k hd
    obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hh
    cases q with
    | zero => simp at hq; omega
    | succ q =>
      rw [Nat.mul_succ] at hq
      have : q = 0 := by
        by_contra hn
        have := Nat.le_mul_of_pos_right d (Nat.pos_of_ne_zero hn)
        omega
      simp [this] at hq
      exact hq
  have hmod : k % d = d / 2 := by omega
  have hdouble : 2 * (d / 2) = d := by omega
  let E : {u : Streams (Fin.rev : Fin r → Fin r) k // Periodic u.val d} ≃
      Streams (Fin.rev : Fin r → Fin r) (d / 2) := {
    toFun u := ⟨u.val.val, fun n => by
      rw [← hmod, period_shift_mod u.property, u.val.property]⟩
    invFun u := by
      have h : Periodic u.val d := by
        simpa only [hdouble] using streams_double Fin.rev_involutive u
      exact ⟨⟨u.val, fun n => by rw [← period_shift_mod h n k, hmod, u.property]⟩, h⟩
    left_inv _ := rfl
    right_inv _ := rfl }
  rw [Nat.card_congr E, ← Nat.card_congr (streamEquiv _ _ (by omega : 0 < d / 2)), Nat.card_fun,
    Nat.card_fin, Nat.card_fin]

private theorem count_twist (r : ℕ) (seam : Fin k) (t : ℕ) :
    Nat.card {w : Fin k → Fin r // IsPeriodicPt (OddCyclicFiniteChains.wordTick seam) t w} =
      if (2 * k).gcd t ∣ k then (if Odd r then 1 else 0) else r ^ ((2 * k).gcd t / 2) := by
  change Nat.card {w : Fin k → Fin r // IsPeriodicPt (seamTick Fin.rev (seam + 1)) t w} = _
  rw [count_transport (Q := fun u : Streams (Fin.rev : Fin r → Fin r) k => Periodic u.val t)
    (wordStream Fin.rev (seam + 1)) (fun w => word_period_iff Fin.rev Fin.rev_involutive _ w t)]
  let d := (2 * k).gcd t
  rw [Nat.card_congr (Equiv.subtypeEquivRight
    fun u => period_gcd (streams_double Fin.rev_involutive u))]
  split
  · exact count_rev_streams_of_dvd r d ‹d ∣ k›
  · exact count_rev_streams_of_not_dvd r d (Nat.gcd_pos_of_pos_left t (by have := NeZero.pos k; omega))
      (Nat.gcd_dvd_left _ _) ‹¬ d ∣ k›

private theorem twist_exponent (k t : ℕ) (hk : 0 < k) :
    let g := k.gcd t
    let d := (2 * k).gcd t
    (d ∣ k ↔ ¬ Even (t / g)) ∧ (Even (t / g) → d / 2 = g) := by
  dsimp only
  let g := k.gcd t
  let d := (2 * k).gcd t
  have hg := Nat.gcd_pos_of_pos_left t hk
  change (d ∣ k ↔ ¬ Even (t / g)) ∧ (Even (t / g) → d / 2 = g)
  have hg' : 0 < g := hg
  have hcop := Nat.coprime_div_gcd_div_gcd hg
  have hd : d = g * (2 : ℕ).gcd (t / g) := calc
    d = (g * (2 * (k / g))).gcd (g * (t / g)) := by
      rw [show g * (2 * (k / g)) = 2 * (g * (k / g)) by ac_rfl,
        Nat.mul_div_cancel' (Nat.gcd_dvd_left k t), Nat.mul_div_cancel' (Nat.gcd_dvd_right k t)]
    _ = g * (2 * (k / g)).gcd (t / g) := Nat.gcd_mul_left _ _ _
    _ = _ := congrArg (g * ·) (hcop.gcd_mul_right_cancel 2)
  have hbase : d ∣ k ↔ d = g :=
    ⟨fun h => Nat.dvd_antisymm (Nat.dvd_gcd h (Nat.gcd_dvd_right _ _))
      (Nat.dvd_gcd ((Nat.gcd_dvd_left k t).trans (dvd_mul_left k 2)) (Nat.gcd_dvd_right k t)),
      fun h => h ▸ Nat.gcd_dvd_left k t⟩
  rcases (Nat.dvd_prime Nat.prime_two).mp (Nat.gcd_dvd_left 2 (t / g)) with he | he
  · have hn : ¬ Even (t / g) := by
      intro h
      have hh := Nat.gcd_eq_left_iff_dvd.mpr (even_iff_two_dvd.mp h)
      omega
    have hdg : d = g := by rw [hd, he, mul_one]
    exact ⟨⟨fun _ => hn, fun _ => hbase.mpr hdg⟩, fun h => (hn h).elim⟩
  · have h : Even (t / g) := even_iff_two_dvd.mpr (Nat.gcd_eq_left_iff_dvd.mp he)
    constructor
    · refine ⟨fun hdk => ?_, fun hn => (hn h).elim⟩
      have hdg := hbase.mp hdk
      rw [hd, he] at hdg
      omega
    · intro _
      rw [hd, he]
      omega

private theorem card_periodic_of_semiconj {α β : Type*} {P : β → Prop} {F : α → α} {G : β → β}
    (e : α ≃ Subtype P) (h : Semiconj (fun a => (e a).val) F G) (t : ℕ) :
    Nat.card {a // IsPeriodicPt F t a} = Nat.card {b : Subtype P // IsPeriodicPt G t b.val} := by
  apply count_transport e
  intro a
  change F^[t] a = a ↔ G^[t] (e a).val = (e a).val
  rw [← h.iterate_right t a]
  exact ⟨congrArg (fun a => (e a).val), fun h => e.injective (Subtype.ext h)⟩

/-- The iterate fixes one independently chosen equilibrium label per residue modulo the gcd.
The subtype requires validity and periodicity even at tick zero. -/
theorem even_fixed_iterate_count (n : Fin k → ℕ) (t : ℕ) (f : Fin k → ℕ → ℕ)
    (hf : ∀ i, Monotone (f i)) (hb : ∀ i a, a < n i → f i a < n (i + 1)) :
    Nat.card {x : {x : Fin k → ℕ // Valid n x ∧ x ∈ periodicPts (tick f)} //
      IsPeriodicPt (tick f) t x.val} = Nat.card (Equilibria n f) ^ gcd k t := by
  rw [← card_periodic_of_semiconj (periodicWord n f hf hb).symm
    (fun w => (periodicWord_tick n f hf hb w).symm) t]
  exact count_rotation t

/-- For the reversing seam, put d = gcd(2k,t). If d divides k only the midpoint word
can survive. Otherwise half of the d residues can be chosen freely. -/
theorem odd_fixed_iterate_count (n : Fin k → ℕ) (t : ℕ) (f : Fin k → ℕ → ℕ)
    (seam : Fin k) (hf : OddCyclicFiniteChains.SingleSeam f seam)
    (hb : ∀ i a, a < n i → f i a < n (i + 1)) (hn : ∀ i, 0 < n i) :
    (Nat.card {x : {x : Fin k → ℕ // Valid n x ∧ x ∈ periodicPts (tick f)} //
      IsPeriodicPt (tick f) t x.val} =
      if gcd (2 * k) t ∣ k then (if Odd (OddCyclicFiniteChains.periodicRanks n f (seam + 1)).card
        then 1 else 0)
      else (OddCyclicFiniteChains.periodicRanks n f (seam + 1)).card ^ (gcd (2 * k) t / 2)) ∧
    ((if gcd (2 * k) t ∣ k then (if Odd (OddCyclicFiniteChains.periodicRanks n f (seam + 1)).card
        then 1 else 0)
      else (OddCyclicFiniteChains.periodicRanks n f (seam + 1)).card ^ (gcd (2 * k) t / 2)) =
      if Even (t / gcd k t) then (OddCyclicFiniteChains.periodicRanks n f (seam + 1)).card ^ gcd k t
      else if Odd (OddCyclicFiniteChains.periodicRanks n f (seam + 1)).card then 1 else 0) := by
  constructor
  · rw [← card_periodic_of_semiconj (OddCyclicFiniteChains.periodicWord n f seam hf hb)
      (fun w => ((OddCyclicFiniteChains.periodic_word_tick n f seam hf hb hn).1 w).symm) t]
    exact count_twist _ seam t
  · simp only [gcd_eq_nat_gcd]
    obtain ⟨hd, he⟩ := twist_exponent k t (NeZero.pos k)
    by_cases h : Even (t / k.gcd t)
    · rw [ite_eq_right (fun hn => hd.mp hn h), ite_eq_left h, he h]
    · rw [ite_eq_left (hd.mpr h), ite_eq_right h]

end D5.S1.FixedPoints.CyclicFiniteChainOrbitCounts
