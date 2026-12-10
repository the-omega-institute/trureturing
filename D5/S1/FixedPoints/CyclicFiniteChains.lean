/- GID: D5/S1/FixedPoints/CyclicFiniteChains
   generality: G
   mirror-B: D5/B/S1/FixedPoints/CyclicFiniteChains
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Periodic states of monotone cyclic chains return after one revolution. -/

import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Order.Iterate
import Mathlib.SetTheory.Cardinal.Finite

/-! Synchronous evolution of finite ordered rank coordinates. -/

set_option autoImplicit false

namespace D5.S1.FixedPoints.CyclicFiniteChains

open Function
open Fin.NatCast

variable {k : ℕ} [NeZero k]

/-- Each rank is a natural number in the initial segment specified by its site.
The edge maps may be extended monotonically outside these initial segments. -/
abbrev Valid (n : Fin k → ℕ) (x : Fin k → ℕ) : Prop :=
  ∀ i, x i < n i

/-- Synchronous updating reads the predecessor at the preceding tick. -/
def tick (f : Fin k → ℕ → ℕ) (x : Fin k → ℕ) (i : Fin k) : ℕ :=
  letI : NeZero k := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
  f (i - 1) (x (i - 1))

/-- Follow an individual rank forward through the cycle. -/
def travel (f : Fin k → ℕ → ℕ) (i : Fin k) (a : ℕ) : ℕ → ℕ
  | 0 => a
  | t + 1 => f (i + (t : Fin k)) (travel f i a t)

private theorem travel_add (f : Fin k → ℕ → ℕ) (i : Fin k) (a s t : ℕ) :
    travel f i a (s + t) =
      travel f (i + (s : Fin k)) (travel f i a s) t := by
  induction t with
  | zero => simp [travel]
  | succ t ih =>
    rw [Nat.add_succ, travel, travel]
    rw [ih, Nat.cast_add, add_assoc]

private theorem travel_monotone (f : Fin k → ℕ → ℕ) (hf : ∀ i, Monotone (f i))
    (i : Fin k) (t : ℕ) : Monotone (fun a => travel f i a t) := by
  induction t with
  | zero => exact monotone_id
  | succ t ih => exact (hf _).comp ih

private theorem iterate_tick_travel (f : Fin k → ℕ → ℕ) (x : Fin k → ℕ)
    (i : Fin k) (t : ℕ) :
    (tick f)^[t] x (i + (t : Fin k)) = travel f i (x i) t := by
  induction t with
  | zero => simp [travel]
  | succ t ih =>
    rw [iterate_succ_apply', tick, travel, Nat.cast_succ, ← add_assoc,
      add_sub_cancel_right, ih]

/-- The return map follows a rank through one whole revolution. -/
def round (f : Fin k → ℕ → ℕ) (i : Fin k) (a : ℕ) : ℕ :=
  travel f i a k

private theorem round_eq_iterate (f : Fin k → ℕ → ℕ) (x : Fin k → ℕ) (i : Fin k) :
    (tick f)^[k] x i = round f i (x i) := by
  simpa [round] using iterate_tick_travel f x i k

private theorem round_commute (f : Fin k → ℕ → ℕ) (i : Fin k) (a : ℕ) (t : ℕ) :
    round f (i + (t : Fin k)) (travel f i a t) =
      travel f i (round f i a) t := by
  rw [round, ← travel_add, Nat.add_comm, travel_add]
  simp [round]

private theorem round_iterate (f : Fin k → ℕ → ℕ) (x : Fin k → ℕ) (i : Fin k) (t : ℕ) :
    ((tick f)^[k])^[t] x i = (round f i)^[t] (x i) := by
  induction t with
  | zero => rfl
  | succ t ih => rw [iterate_succ_apply', iterate_succ_apply', round_eq_iterate, ih]

private theorem monotone_periodic_fixed {g : ℕ → ℕ} (hg : Monotone g)
    {a p : ℕ} (hp : 0 < p) (ha : IsPeriodicPt g p a) : g a = a := by
  rcases le_total a (g a) with h | h
  · have hmono := hg.monotone_iterate_of_le_map h
    have hh := hmono (show 1 ≤ p by omega)
    simpa [ha.eq] using (le_antisymm (show g a ≤ a by simpa [ha.eq] using hh) h)
  · have hanti := hg.antitone_iterate_of_map_le h
    have hh := hanti (show 1 ≤ p by omega)
    exact le_antisymm h (by simpa [ha.eq] using hh)

/-- Every periodic synchronous orbit returns after one revolution. -/
theorem periodic_iff_round_fixed (f : Fin k → ℕ → ℕ)
    (hf : ∀ i, Monotone (f i)) (x : Fin k → ℕ) :
    x ∈ periodicPts (tick f) ↔ (tick f)^[k] x = x := by
  constructor
  · intro h
    obtain ⟨p, hp, hper⟩ := mem_periodicPts.mp h
    have hround := hper.iterate k
    funext i
    rw [round_eq_iterate]
    apply monotone_periodic_fixed (g := round f i) (travel_monotone f hf i k) hp
    simpa [IsPeriodicPt, IsFixedPt, round_iterate] using congrFun hround.eq i
  · exact mk_mem_periodicPts (NeZero.pos k)

/-- Forward distance between sites, in synchronous ticks. -/
def distance (i j : Fin k) : ℕ := (j - i).val

omit [NeZero k] in
private theorem distance_lt (i j : Fin k) : distance i j < k := (j - i).isLt

private theorem add_distance (i j : Fin k) : i + (distance i j : Fin k) = j := by
  simp [distance, Fin.cast_val_eq_self]

private theorem travel_valid (n : Fin k → ℕ) (f : Fin k → ℕ → ℕ)
    (hb : ∀ i a, a < n i → f i a < n (i + 1))
    (i : Fin k) (a : ℕ) (ha : a < n i) (t : ℕ) :
    travel f i a t < n (i + (t : Fin k)) := by
  induction t with
  | zero => simpa [travel] using ha
  | succ t ih => simpa [travel, Nat.cast_succ, ← add_assoc] using hb _ _ ih

/-- Valid equilibria of the simultaneous update. -/
abbrev Equilibria (n : Fin k → ℕ) (f : Fin k → ℕ → ℕ) :=
  {x : Fin k → ℕ // Valid n x ∧ tick f x = x}

/-- Valid fixed ranks of the full-round map at one site. -/
abbrev RoundFixed (n : Fin k → ℕ) (f : Fin k → ℕ → ℕ) (i : Fin k) :=
  {a : ℕ // a < n i ∧ round f i a = a}

private theorem equilibrium_travel (f : Fin k → ℕ → ℕ)
    {x : Fin k → ℕ} (hx : tick f x = x) (i : Fin k) (t : ℕ) :
    travel f i (x i) t = x (i + (t : Fin k)) := by
  rw [← iterate_tick_travel]
  exact congrFun ((show IsFixedPt (tick f) x from hx).iterate t).eq _

private theorem distance_succ (i j : Fin k) :
    distance i (j + 1) = (distance i j + 1) % k := by
  have h : j + 1 - i = ((distance i j + 1 : ℕ) : Fin k) := by
    rw [Nat.cast_add, Nat.cast_one]
    simp only [distance, Fin.cast_val_eq_self]
    simp only [sub_eq_add_neg]
    ac_rfl
  exact congrArg Fin.val h

/-- Evaluation at any site is a bijection from equilibria to fixed ranks
of the return map at that site. Its inverse transports the rank around
the cycle. -/
def equilibriumCoordinate (n : Fin k → ℕ) (f : Fin k → ℕ → ℕ)
    (hb : ∀ i a, a < n i → f i a < n (i + 1)) (i : Fin k) :
    Equilibria n f ≃ RoundFixed n f i where
  toFun e := ⟨e.val i, e.property.1 i, by
    simpa [round] using equilibrium_travel f e.property.2 i k⟩
  invFun a := ⟨fun j => travel f i a.val (distance i j), by
    constructor
    · intro j
      simpa [add_distance] using travel_valid n f hb i a.val a.property.1 (distance i j)
    · funext j
      let l := j - 1
      have hj : l + 1 = j := sub_add_cancel j 1
      have hd := distance_succ i l
      rw [hj] at hd
      change f l (travel f i a.val (distance i l)) =
        travel f i a.val (distance i j)
      rw [hd]
      have hstep : travel f i a.val (distance i l + 1) =
          f l (travel f i a.val (distance i l)) := by
        rw [travel, add_distance]
      rw [← hstep]
      have hlt := distance_lt i l
      by_cases h : distance i l + 1 = k
      · rw [h, Nat.mod_self]
        exact a.property.2
      · rw [Nat.mod_eq_of_lt (by omega)]⟩
  left_inv e := by
    apply Subtype.ext
    funext j
    change travel f i (e.val i) (distance i j) = e.val j
    rw [equilibrium_travel f e.property.2, add_distance]
  right_inv a := by
    apply Subtype.ext
    change travel f i a.val (distance i i) = a.val
    simp [distance, travel]

/-- A valid periodic state is a word of equilibria, one label per site. -/
def periodicWord (n : Fin k → ℕ) (f : Fin k → ℕ → ℕ)
    (hf : ∀ i, Monotone (f i))
    (hb : ∀ i a, a < n i → f i a < n (i + 1)) :
    {x : Fin k → ℕ // Valid n x ∧ x ∈ periodicPts (tick f)} ≃
      (Fin k → Equilibria n f) where
  toFun x i := (equilibriumCoordinate n f hb i).symm
    ⟨x.val i, x.property.1 i, by
      rw [← round_eq_iterate]
      exact congrFun ((periodic_iff_round_fixed f hf x.val).mp x.property.2) i⟩
  invFun w := ⟨fun i => (w i).val i, by
    constructor
    · exact fun i => (w i).property.1 i
    · apply (periodic_iff_round_fixed f hf _).mpr
      funext i
      rw [round_eq_iterate]
      simpa [round] using equilibrium_travel f (w i).property.2 i k⟩
  left_inv x := by
    apply Subtype.ext
    funext i
    exact congrArg Subtype.val ((equilibriumCoordinate n f hb i).apply_symm_apply _)
  right_inv w := by
    funext i
    apply (equilibriumCoordinate n f hb i).injective
    change (equilibriumCoordinate n f hb i) ((equilibriumCoordinate n f hb i).symm _) = _
    rw [Equiv.apply_symm_apply]
    rfl

/-- Under the canonical word representation, a tick shifts every equilibrium
label to the next site. -/
theorem periodicWord_tick (n : Fin k → ℕ) (f : Fin k → ℕ → ℕ)
    (hf : ∀ i, Monotone (f i))
    (hb : ∀ i a, a < n i → f i a < n (i + 1))
    (w : Fin k → Equilibria n f) :
    tick f ((periodicWord n f hf hb).symm w).val =
      ((periodicWord n f hf hb).symm (fun i => w (i - 1))).val := by
  funext i
  exact congrFun (w (i - 1)).property.2 i

/-- Count valid fixed ranks of a return map. -/
noncomputable def fixedRanks (N : ℕ) (g : ℕ → ℕ) : Finset ℕ := by
  classical
  exact (Finset.range N).filter (fun a => g a = a)

private theorem mem_fixedRanks (N : ℕ) (g : ℕ → ℕ) (a : ℕ) :
    a ∈ fixedRanks N g ↔ a < N ∧ g a = a := by
  classical
  simp [fixedRanks]

private theorem iterate_bounded (N : ℕ) (g : ℕ → ℕ)
    (hb : ∀ a < N, g a < N) (a : ℕ) (ha : a < N) (t : ℕ) :
    g^[t] a < N := by
  induction t with
  | zero => exact ha
  | succ t ih => rw [iterate_succ_apply']; exact hb _ ih

private theorem fixed_later (g : ℕ → ℕ) (a s t : ℕ)
    (h : g (g^[s] a) = g^[s] a) (hst : s ≤ t) :
    g (g^[t] a) = g^[t] a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hst
  rw [Nat.add_comm, iterate_add_apply, (show IsFixedPt g (g^[s] a) from h).iterate d |>.eq]
  exact h

/-- A bounded monotone chain orbit reaches a fixed rank after at most
the number of valid ranks outside the fixed set. -/
private theorem monotone_round_acceptance (N : ℕ) (g : ℕ → ℕ)
    (hg : Monotone g) (hb : ∀ a < N, g a < N) (a : ℕ) (ha : a < N) :
    g (g^[N - (fixedRanks N g).card] a) = g^[N - (fixedRanks N g).card] a := by
  classical
  let T := N - (fixedRanks N g).card
  by_contra h
  change ¬ g (g^[T] a) = g^[T] a at h
  let bad := (Finset.range N).filter (fun b => g b ≠ b)
  have hc : (fixedRanks N g).card + bad.card = N := by
    simpa [fixedRanks, bad] using
      (Finset.card_filter_add_card_filter_not (s := Finset.range N) (fun b => g b = b))
  have hmem : Set.MapsTo (fun t : ℕ => g^[t] a) ↑(Finset.range (T+1)) ↑bad := by
    intro t ht
    have ht' : t ≤ T := by exact Nat.le_of_lt_succ (Finset.mem_range.mp ht)
    simp only [bad, Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq]
    exact ⟨by simpa using iterate_bounded N g hb a ha t,
      fun he => h (fixed_later g a t T he ht')⟩
  have hinj : Set.InjOn (fun t : ℕ => g^[t] a) ↑(Finset.range (T+1)) := by
    intro s hs t ht he
    wlog hst : s ≤ t generalizing s t
    · exact (this ht hs he.symm (by omega)).symm
    by_contra hne
    have hp : 0 < t-s := by omega
    have hper : IsPeriodicPt g (t-s) (g^[s] a) := by
      change g^[t-s] (g^[s] a) = g^[s] a
      rw [← iterate_add_apply, Nat.sub_add_cancel hst]
      exact he.symm
    have hs' : s ≤ T := by exact Nat.le_of_lt_succ (Finset.mem_range.mp hs)
    exact h (fixed_later g a s T (monotone_periodic_fixed hg hp hper) hs')
  have hcard := Finset.card_le_card_of_injOn _ hmem hinj
  rw [Finset.card_range] at hcard
  dsimp [T] at hcard
  omega

private theorem round_bounded (n : Fin k → ℕ) (f : Fin k → ℕ → ℕ)
    (hb : ∀ i a, a < n i → f i a < n (i + 1)) (i : Fin k)
    (a : ℕ) (ha : a < n i) : round f i a < n i := by
  simpa [round] using travel_valid n f hb i a ha k

private noncomputable def fixedRanksEquiv (n : Fin k → ℕ) (f : Fin k → ℕ → ℕ)
    (i : Fin k) : RoundFixed n f i ≃ ↥(fixedRanks (n i) (round f i)) where
  toFun a := ⟨a.val, (mem_fixedRanks _ _ _).mpr a.property⟩
  invFun a := ⟨a.val, (mem_fixedRanks _ _ _).mp a.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Each site has exactly as many valid fixed ranks as the number of
global equilibria. -/
private theorem equilibrium_card (n : Fin k → ℕ) (f : Fin k → ℕ → ℕ)
    (hb : ∀ i a, a < n i → f i a < n (i + 1)) (i : Fin k) :
    Nat.card (Equilibria n f) = (fixedRanks (n i) (round f i)).card := by
  classical
  let e := (equilibriumCoordinate n f hb i).trans (fixedRanksEquiv n f i)
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- Nonempty finite chains admit at least one equilibrium and have at most
as many equilibria as ranks at any site. -/
theorem equilibrium_card_bounds (n : Fin k → ℕ) (f : Fin k → ℕ → ℕ)
    (hf : ∀ i, Monotone (f i)) (hb : ∀ i a, a < n i → f i a < n (i + 1))
    (i : Fin k) (hn : 0 < n i) :
    1 ≤ Nat.card (Equilibria n f) ∧ Nat.card (Equilibria n f) ≤ n i := by
  classical
  rw [equilibrium_card n f hb i]
  constructor
  · apply Finset.card_pos.mpr
    let t := n i - (fixedRanks (n i) (round f i)).card
    refine ⟨(round f i)^[t] 0, (mem_fixedRanks _ _ _).mpr ⟨?_, ?_⟩⟩
    · exact iterate_bounded (n i) (round f i) (round_bounded n f hb i) 0 hn t
    · exact monotone_round_acceptance (n i) (round f i)
        (travel_monotone f hf i k) (round_bounded n f hb i) 0 hn
  · apply (Finset.card_filter_le _ _).trans
    simp

private theorem travel_rounds (f : Fin k → ℕ → ℕ) (i : Fin k) (a d q : ℕ) :
    travel f i a (d + q*k) = (round f (i + (d : Fin k)))^[q] (travel f i a d) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, travel_add, ih, iterate_succ_apply']
    have hcast : ((q*k : ℕ) : Fin k) = 0 := by
      rw [Fin.natCast_eq_zero]
      exact dvd_mul_left k q
    rw [Nat.cast_add, hcast, add_zero]
    rfl

private theorem travel_round_fixed_later (f : Fin k → ℕ → ℕ)
    (i : Fin k) (a s t : ℕ) (hst : s ≤ t)
    (h : round f (i + (s : Fin k)) (travel f i a s) = travel f i a s) :
    round f (i + (t : Fin k)) (travel f i a t) = travel f i a t := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hst
  rw [travel_add, Nat.cast_add, ← add_assoc] at *
  rw [round_commute, h]

/-- The global state has reached the periodic restriction by the sharp
candidate time. Every starting site must have a size-m site within L
forward ticks, and r is the number of equilibria. -/
theorem synchronous_acceptance (n : Fin k → ℕ) (f : Fin k → ℕ → ℕ)
    (hf : ∀ i, Monotone (f i)) (hb : ∀ i a, a < n i → f i a < n (i + 1))
    (m L : ℕ)
    (hnear : ∀ i, ∃ j, n j = m ∧ distance i j ≤ L)
    (x : Fin k → ℕ) (hx : Valid n x) :
    (tick f)^[k*(m - Nat.card (Equilibria n f)) + L] x ∈ periodicPts (tick f) := by
  let q := m - Nat.card (Equilibria n f)
  let T := k*q + L
  apply (periodic_iff_round_fixed f hf _).mpr
  funext j
  rw [round_eq_iterate]
  let i := j - (T : Fin k)
  have hj : i + (T : Fin k) = j := sub_add_cancel j _
  change round f j ((tick f)^[T] x j) = (tick f)^[T] x j
  rw [← hj, iterate_tick_travel]
  obtain ⟨l, hl, hd⟩ := hnear i
  let d := distance i l
  have hphase : i + (d : Fin k) = l := add_distance i l
  have hvalid : travel f i (x i) d < n l := by
    simpa [hphase] using travel_valid n f hb i (x i) (hx i) d
  have hq : q = n l - (fixedRanks (n l) (round f l)).card := by
    rw [← equilibrium_card n f hb l, hl]
  have hfixed := monotone_round_acceptance (n l) (round f l)
    (travel_monotone f hf l k) (round_bounded n f hb l) _ hvalid
  rw [← hq] at hfixed
  apply travel_round_fixed_later f i (x i) (d+q*k) T (by dsimp [T, d]; rw [Nat.mul_comm q k]; omega)
  have hc : ((q*k : ℕ) : Fin k) = 0 := by
    rw [Fin.natCast_eq_zero]
    exact dvd_mul_left k q
  rw [travel_rounds, Nat.cast_add, hc, add_zero, hphase]
  exact hfixed

/-- All exact periods divide the cycle length. If two equilibrium labels
are available, each positive divisor is realized by a repeated marked word. -/
theorem period_spectrum (n : Fin k → ℕ) (f : Fin k → ℕ → ℕ)
    (hf : ∀ i, Monotone (f i)) (hb : ∀ i a, a < n i → f i a < n (i + 1))
    (e₀ e₁ : Equilibria n f) (hne : e₀ ≠ e₁) (d : ℕ) (hd : 0 < d) :
    (∃ x : Fin k → ℕ, Valid n x ∧ minimalPeriod (tick f) x = d) ↔ d ∣ k := by
  classical
  constructor
  · rintro ⟨x, _, hp⟩
    have hpos : 0 < minimalPeriod (tick f) x := hp ▸ hd
    have hper := minimalPeriod_pos_iff_mem_periodicPts.mp hpos
    rw [← hp]
    exact (show IsPeriodicPt (tick f) k x from
      (periodic_iff_round_fixed f hf x).mp hper).minimalPeriod_dvd
  · intro hdk
    let w : Fin k → Equilibria n f := fun i => if d ∣ i.val then e₀ else e₁
    let x : Fin k → ℕ := fun i => (w i).val i
    have hx : Valid n x := fun i => (w i).property.1 i
    have htravel (i : Fin k) (t : ℕ) :
        (tick f)^[t] x (i + (t : Fin k)) = (w i).val (i + (t : Fin k)) := by
      rw [iterate_tick_travel]
      exact equilibrium_travel f (w i).property.2 i t
    have hper : IsPeriodicPt (tick f) d x := by
      funext j
      let i := j - (d : Fin k)
      have he : i + (d : Fin k) = j := sub_add_cancel _ _
      rw [← he, htravel]
      have hw : w (i + (d : Fin k)) = w i := by
        simp only [w, Fin.val_add, Fin.val_natCast, Nat.add_mod_mod,
          Nat.dvd_mod_iff hdk, ← Nat.dvd_add_iff_left (dvd_refl d)]
      change (w i).val (i + (d : Fin k)) = (w (i + (d : Fin k))).val _
      rw [hw]
    refine ⟨x, hx, ?_⟩
    have hp := hper.minimalPeriod_dvd
    have hpos := minimalPeriod_pos_of_mem_periodicPts (mk_mem_periodicPts hd hper)
    have hle := Nat.le_of_dvd hd hp
    by_contra hneq
    let p := minimalPeriod (tick f) x
    have hpd : p < d := by omega
    have hpk : p < k := hpd.trans_le (Nat.le_of_dvd (NeZero.pos k) hdk)
    have hfixed := congrFun (iterate_minimalPeriod (f := tick f) (x := x)) (0 + (p : Fin k))
    rw [htravel] at hfixed
    have hw₀ : w 0 = e₀ := by simp [w]
    have hw₁ : w (0 + (p : Fin k)) = e₁ := by
      have hn : ¬ d ∣ p := fun h => (not_le_of_gt hpd) (Nat.le_of_dvd hpos h)
      simp [w, Nat.mod_eq_of_lt hpk, hn]
    change (w 0).val (0 + (p : Fin k)) = (w (0 + (p : Fin k))).val _ at hfixed
    rw [hw₀, hw₁] at hfixed
    apply hne
    apply (equilibriumCoordinate n f hb _).injective
    exact Subtype.ext hfixed

/-- A sole equilibrium label forces every valid state to settle to it
by the finite-chain acceptance time. -/
theorem unique_equilibrium_settles (n : Fin k → ℕ) (f : Fin k → ℕ → ℕ)
    (hf : ∀ i, Monotone (f i)) (hb : ∀ i a, a < n i → f i a < n (i + 1))
    (e : Equilibria n f) (hu : ∀ e' : Equilibria n f, e' = e)
    (m L : ℕ) (hnear : ∀ i, ∃ j, n j = m ∧ distance i j ≤ L)
    (x : Fin k → ℕ) (hx : Valid n x) :
    (tick f)^[k*(m - Nat.card (Equilibria n f)) + L] x = e.val := by
  let T := k*(m - Nat.card (Equilibria n f)) + L
  have hv : Valid n ((tick f)^[T] x) := by
    intro j
    let i := j - (T : Fin k)
    have hj : i + (T : Fin k) = j := sub_add_cancel _ _
    rw [← hj, iterate_tick_travel]
    exact travel_valid n f hb i (x i) (hx i) T
  let y : {y : Fin k → ℕ // Valid n y ∧ y ∈ periodicPts (tick f)} := ⟨(tick f)^[T] x, hv, synchronous_acceptance n f hf hb m L hnear x hx⟩
  have hword : periodicWord n f hf hb y = fun _ => e := by
    funext i
    exact hu _
  have hc := congrArg (periodicWord n f hf hb).symm hword
  rw [Equiv.symm_apply_apply] at hc
  exact congrArg Subtype.val hc

/-- Transfer the upper permanent labels and cap the active ranks, adding
one on the single edge entering the chosen starting site. -/
private def sharpEdge (n : Fin k → ℕ) (r : ℕ) (start i : Fin k) (a : ℕ) : ℕ :=
  if a ≤ n i - r then
    min (a + (if i + 1 = start then 1 else 0)) (n (i+1) - r)
  else min (n (i+1) - r + (a - (n i - r))) (n (i+1) - 1)

private theorem sharp_mono (n : Fin k → ℕ) (r : ℕ) (hr : 0 < r)
    (start i : Fin k) : Monotone (sharpEdge n r start i) := by
  intro a b hab
  unfold sharpEdge
  by_cases ha : a ≤ n i-r <;> by_cases hb : b ≤ n i-r
  · rw [ite_eq_left ha, ite_eq_left hb]
    exact min_le_min_right _ (Nat.add_le_add_right hab _)
  · rw [ite_eq_left ha, ite_eq_right hb]
    have hcap : n (i+1) - r ≤ n (i+1) - 1 := by omega
    exact (min_le_right _ _).trans (le_min (by omega) hcap)
  · omega
  · rw [ite_eq_right ha, ite_eq_right hb]
    exact min_le_min_right _ (by omega)

private theorem sharp_bounded (n : Fin k → ℕ) (r : ℕ) (hr : 0 < r)
    (hn : ∀ i, r ≤ n i) (start i : Fin k) (a : ℕ) :
    sharpEdge n r start i a < n (i+1) := by
  have h := hn (i+1)
  unfold sharpEdge
  split
  · exact (min_le_right _ _).trans_lt (by omega)
  · exact (min_le_right _ _).trans_lt (by omega)

private theorem sharp_active (n : Fin k → ℕ) (r : ℕ) (start i : Fin k)
    (a t : ℕ) (ha : a ≤ n i-r) :
    travel (sharpEdge n r start) i a t ≤ n (i+(t : Fin k))-r := by
  induction t with
  | zero => simpa [travel] using ha
  | succ t ih =>
    rw [travel, sharpEdge, ite_eq_left ih, Nat.cast_succ, ← add_assoc]
    exact min_le_right _ _

private theorem sharp_lower (n : Fin k → ℕ) (r : ℕ) (start i : Fin k)
    (a b t : ℕ) (ha : a ≤ n i-r) (hlab : b ≤ a)
    (hc : ∀ j, b ≤ n j-r) :
    b ≤ travel (sharpEdge n r start) i a t := by
  induction t with
  | zero => exact hlab
  | succ t ih =>
    rw [travel, sharpEdge, ite_eq_left (sharp_active n r start i a t ha)]
    exact le_min (by omega) (hc _)

private theorem sharp_active_round (n : Fin k → ℕ) (r m : ℕ)
    (hn : ∀ i, m ≤ n i) (start j : Fin k) (hj : n j = m)
    (a : ℕ) (ha : a ≤ m-r) :
    round (sharpEdge n r start) j a = a ↔ a = m-r := by
  let q := m-r
  have hcap : ∀ i, q ≤ n i-r := fun i => Nat.sub_le_sub_right (hn i) _
  have ha' : a ≤ n j-r := by simpa [hj] using ha
  have hupper : round (sharpEdge n r start) j a ≤ q := by
    simpa [round, hj, q] using sharp_active n r start j a k ha'
  have hlower := sharp_lower n r start j a a k ha' le_rfl
    (fun i => ha.trans (hcap i))
  constructor
  · intro he
    by_contra hne
    have hlt : a+1 ≤ q := by omega
    let d := distance j (start-1)
    have hd : d+1 ≤ k := Nat.succ_le_of_lt (distance_lt j (start-1))
    have hp : j+(d : Fin k) = start-1 := add_distance _ _
    have hactive := sharp_active n r start j a d ha'
    have hlow := sharp_lower n r start j a a d ha' le_rfl
      (fun i => ha.trans (hcap i))
    have hinc : a+1 ≤ travel (sharpEdge n r start) j a (d+1) := by
      rw [travel, sharpEdge, ite_eq_left hactive, hp, sub_add_cancel, ite_eq_left rfl]
      exact le_min (by omega) (hlt.trans (hcap _))
    have hrest := sharp_lower n r start (j+((d+1 : ℕ) : Fin k))
      (travel (sharpEdge n r start) j a (d+1)) (a+1) (k-(d+1))
      (sharp_active n r start j a (d+1) ha') hinc
      (fun i => hlt.trans (hcap i))
    rw [← travel_add, Nat.add_sub_of_le hd] at hrest
    change a+1 ≤ round (sharpEdge n r start) j a at hrest
    omega
  · intro he
    change a ≤ round (sharpEdge n r start) j a at hlower
    omega

private theorem sharp_label_round (n : Fin k → ℕ) (r : ℕ)
    (hn : ∀ i, r ≤ n i) (start j : Fin k)
    (b : ℕ) (hb : 0 < b) (hbr : b < r) :
    round (sharpEdge n r start) j (n j-r+b) = n j-r+b := by
  let x : Fin k → ℕ := fun i => n i-r+b
  have hx : tick (sharpEdge n r start) x = x := by
    funext i
    have h := hn i
    have h' := hn (i-1)
    unfold tick sharpEdge
    simp only [sub_add_cancel, x]
    rw [ite_eq_right (by omega)]
    rw [min_eq_left (by omega)]
    omega
  simpa [round, x] using equilibrium_travel (sharpEdge n r start) hx j k

private theorem sharp_card (n : Fin k → ℕ) (r m : ℕ)
    (hr : 0 < r) (hrm : r ≤ m) (hn : ∀ i, m ≤ n i)
    (start j : Fin k) (hj : n j = m) :
    Nat.card (Equilibria n (sharpEdge n r start)) = r := by
  have hn' : ∀ i, r ≤ n i := fun i => hrm.trans (hn i)
  let e : Fin r ≃ RoundFixed n (sharpEdge n r start) j := {
    toFun := fun b => ⟨m-r+b.val, by
      constructor
      · rw [hj]
        have := b.isLt
        omega
      · by_cases h : b.val = 0
        · rw [h, Nat.add_zero]
          exact (sharp_active_round n r m hn start j hj _ le_rfl).mpr rfl
        · have hh := sharp_label_round n r hn' start j b.val (by omega) b.isLt
          simpa [hj] using hh⟩
    invFun := fun a => ⟨a.val-(m-r), by
      have ha := a.property.1.trans_le (Nat.le_of_eq hj)
      omega⟩
    left_inv := fun b => Fin.ext (by simp)
    right_inv := by
      intro a
      apply Subtype.ext
      have hal : m-r ≤ a.val := by
        by_contra h
        have hle : a.val ≤ m-r := by omega
        have he := (sharp_active_round n r m hn start j hj _ hle).mp a.property.2
        omega
      exact Nat.add_sub_of_le hal }
  rw [Nat.card_congr ((equilibriumCoordinate n _ (fun i a _ =>
    sharp_bounded n r hr hn' start i a) j).trans e.symm)]
  simp

private theorem sharp_travel_formula (n : Fin k → ℕ) (r m L : ℕ)
    (hrm : r ≤ m) (hn : ∀ i, m ≤ n i) (start : Fin k)
    (hL : L < k) (hgap : ∀ d < L, m < n (start+(d : Fin k)))
    (t : ℕ) (ht : t < k*(m-r+1)+L) :
    travel (sharpEdge n r start) start 0 t = t/k := by
  let q := m-r
  change t < k*(q+1)+L at ht
  have hpos := NeZero.pos k
  have hcap (s : ℕ) (hs : s < k*(q+1)+L) :
      s/k ≤ n (start+(s : Fin k))-r := by
    have hdiv : s/k ≤ q+1 := by
      have hh : s < (q+1+1)*k := by
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (q+1) k]
        omega
      exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hpos).mpr hh)
    by_cases hd : s/k ≤ q
    · exact hd.trans (Nat.sub_le_sub_right (hn _) _)
    · have hq : s/k = q+1 := by omega
      have hm := Nat.mod_add_div s k
      rw [hq] at hm
      have hsmod : s%k < L := by omega
      have hcast : ((s%k : ℕ) : Fin k) = (s : Fin k) := by
        apply Fin.ext
        simp
      have hg := hgap (s%k) hsmod
      rw [hcast] at hg
      dsimp [q] at hq
      omega
  induction t with
  | zero => simp [travel]
  | succ t ih =>
    have hprev : t < k*(q+1)+L := by omega
    rw [travel, ih hprev, sharpEdge, ite_eq_left (hcap t hprev)]
    have hcut : start + (t : Fin k) + 1 = start ↔ k ∣ t+1 := by
      rw [add_assoc, ← Nat.cast_one (R := Fin k), ← Nat.cast_add, add_eq_left,
        Fin.natCast_eq_zero]
    rw [if_congr hcut rfl rfl, ← Nat.succ_div]
    apply min_eq_left
    simpa [Nat.cast_succ, ← add_assoc] using hcap (t+1) ht

/-- For every feasible equilibrium count and every maximizing start, the
capped increment construction attains the synchronous acceptance time. -/
private theorem sharpness_at_start (n : Fin k → ℕ) (r m L : ℕ)
    (hr : 0 < r) (hrm : r ≤ m) (hn : ∀ i, m ≤ n i)
    (hnear : ∀ i, ∃ j, n j = m ∧ distance i j ≤ L)
    (start : Fin k) (hL : L < k)
    (hgap : ∀ d < L, m < n (start+(d : Fin k)))
    (hmin : n (start+(L : Fin k)) = m) :
    ∃ (f : Fin k → ℕ → ℕ) (x : Fin k → ℕ),
      (∀ i, Monotone (f i)) ∧
      (∀ i a, a < n i → f i a < n (i+1)) ∧ Valid n x ∧
      Nat.card (Equilibria n f) = r ∧
      (tick f)^[k*(m-r)+L] x ∈ periodicPts (tick f) ∧
      ∀ t < k*(m-r)+L, (tick f)^[t] x ∉ periodicPts (tick f) := by
  let f := sharpEdge n r start
  let x : Fin k → ℕ := fun _ => 0
  have hn' : ∀ i, r ≤ n i := fun i => hrm.trans (hn i)
  have hf : ∀ i, Monotone (f i) := sharp_mono n r hr start
  have hb : ∀ i a, a < n i → f i a < n (i+1) :=
    fun i a _ => sharp_bounded n r hr hn' start i a
  have hx : Valid n x := fun i => lt_of_lt_of_le hr (hn' i)
  have hc := sharp_card n r m hr hrm hn start (start+(L : Fin k)) hmin
  refine ⟨f, x, hf, hb, hx, hc, ?_, ?_⟩
  · have hh := synchronous_acceptance n f hf hb m L hnear x hx
    change Nat.card (Equilibria n f) = r at hc
    rwa [hc] at hh
  · intro t ht hper
    have hfix := (periodic_iff_round_fixed f hf _).mp hper
    have he := congrFun hfix (start+(t : Fin k))
    rw [← iterate_add_apply] at he
    have hcast : ((k+t : ℕ) : Fin k) = (t : Fin k) := by simp
    rw [← hcast, iterate_tick_travel, hcast, iterate_tick_travel] at he
    have ha := sharp_travel_formula n r m L hrm hn start hL hgap t (by
      rw [Nat.mul_add] at *
      omega)
    have hb' := sharp_travel_formula n r m L hrm hn start hL hgap (k+t) (by
      rw [Nat.mul_add]
      omega)
    change travel f start 0 (k+t) = travel f start 0 t at he
    rw [hb', ha, Nat.add_div_of_dvd_right (dvd_refl k), Nat.div_self (NeZero.pos k)] at he
    omega

/-- Every positive size profile has a smallest size and a maximizing first-hit
distance. These parameters satisfy the hypotheses of sharpness_at_start. -/
private theorem bottleneck_parameters (n : Fin k → ℕ) :
    ∃ (m L : ℕ) (start : Fin k),
      (∀ i, m ≤ n i) ∧
      (∀ i, ∃ j, n j = m ∧ distance i j ≤ L) ∧
      L < k ∧ (∀ d < L, m < n (start+(d : Fin k))) ∧
      n (start+(L : Fin k)) = m := by
  classical
  obtain ⟨j, _, hj⟩ := Finset.exists_min_image Finset.univ n Finset.univ_nonempty
  let m := n j
  have hmin : ∀ i, m ≤ n i := fun i => hj i (Finset.mem_univ i)
  have hhit (i : Fin k) : ∃ d : ℕ, n (i+(d : Fin k)) = m :=
    ⟨distance i j, by rw [add_distance]⟩
  let lag : Fin k → ℕ := fun i => Nat.find (hhit i)
  obtain ⟨start, _, hs⟩ := Finset.exists_max_image Finset.univ lag Finset.univ_nonempty
  let L := lag start
  have hL : L < k := (Nat.find_min' (hhit start) (by
    rw [add_distance start j])).trans_lt (distance_lt start j)
  refine ⟨m, L, start, hmin, ?_, hL, ?_, Nat.find_spec (hhit start)⟩
  · intro i
    have hle := hs i (Finset.mem_univ i)
    have hlt : lag i < k := hle.trans_lt hL
    refine ⟨i+(lag i : Fin k), Nat.find_spec (hhit i), ?_⟩
    have he : distance i (i+(lag i : Fin k)) = lag i := by
      simp [distance, Nat.mod_eq_of_lt hlt]
    exact he.trans_le hle
  · intro d hd
    exact lt_of_le_of_ne (hmin _) (Ne.symm (Nat.find_min (hhit start) hd))

/-- Every size profile has a smallest size and a longest first arrival at that
size. For each feasible equilibrium count, there is a system and initial state
whose first periodic tick is exactly the resulting acceptance bound. -/
theorem synchronous_sharpness (n : Fin k → ℕ) :
    ∃ (m L : ℕ) (start : Fin k),
      (∀ i, m ≤ n i) ∧
      (∀ i, ∃ j, n j = m ∧ distance i j ≤ L) ∧
      L < k ∧ (∀ d < L, m < n (start+(d : Fin k))) ∧
      n (start+(L : Fin k)) = m ∧
      ∀ r : ℕ, 0 < r → r ≤ m →
        ∃ (f : Fin k → ℕ → ℕ) (x : Fin k → ℕ),
          (∀ i, Monotone (f i)) ∧
          (∀ i a, a < n i → f i a < n (i+1)) ∧ Valid n x ∧
          Nat.card (Equilibria n f) = r ∧
          (tick f)^[k*(m-r)+L] x ∈ periodicPts (tick f) ∧
          ∀ t < k*(m-r)+L, (tick f)^[t] x ∉ periodicPts (tick f) := by
  obtain ⟨m, L, start, hsize, hnear, hL, hgap, hmin⟩ := bottleneck_parameters n
  refine ⟨m, L, start, hsize, hnear, hL, hgap, hmin, ?_⟩
  intro r hr hrm
  exact sharpness_at_start n r m L hr hrm hsize hnear start hL hgap hmin

/-- A reflection of selected rank coordinates reverses their order. -/
noncomputable def reflect (n : Fin k → ℕ) (flip : Fin k → Prop)
    (x : Fin k → ℕ) : Fin k → ℕ := by
  classical
  exact fun i => if flip i then n i-1-x i else x i

omit [NeZero k] in
private theorem reflect_valid (n : Fin k → ℕ) (flip : Fin k → Prop)
    (x : Fin k → ℕ) (hx : Valid n x) : Valid n (reflect n flip x) := by
  classical
  intro i
  have h := hx i
  unfold reflect
  split <;> omega

omit [NeZero k] in
private theorem reflect_twice (n : Fin k → ℕ) (flip : Fin k → Prop)
    (x : Fin k → ℕ) (hx : Valid n x) : reflect n flip (reflect n flip x) = x := by
  classical
  funext i
  have h := hx i
  unfold reflect
  by_cases hf : flip i
  · simp [hf]
    omega
  · simp [hf]

/-- An even number of reversing edges permits a consistent orientation
of the sites. The signs are counted in forward cyclic order. -/
private theorem even_sign_orientation (rev : Fin k → Bool)
    (he : Even (∑ d ∈ Finset.range k, if rev (d : Fin k) then (1 : ℕ) else 0)) :
    ∃ flip : Fin k → Prop, ∀ i,
      (flip i ↔ flip (i+1)) ↔ rev i = false := by
  classical
  let count (t : ℕ) := ∑ d ∈ Finset.range t, if rev (d : Fin k) then (1 : ℕ) else 0
  let flip (i : Fin k) : Prop := count i.val % 2 = 1
  refine ⟨flip, ?_⟩
  intro i
  have hs : count (i.val+1) = count i.val + (if rev i then 1 else 0) := by
    simp [count, Finset.sum_range_succ, Fin.cast_val_eq_self]
  have hv : (i+1).val = (i.val+1)%k := by
    rw [← Nat.cast_one (R := Fin k), Fin.val_add, Fin.val_natCast, Nat.add_mod_mod]
  have hpar : count ((i+1).val) % 2 = count (i.val+1) % 2 := by
    rw [hv]
    by_cases h : i.val+1 = k
    · rw [h, Nat.mod_self, Nat.even_iff.mp he]
      simp [count]
    · have hh : i.val+1 < k := by have := i.isLt; omega
      rw [Nat.mod_eq_of_lt hh]
  change (count i.val % 2 = 1 ↔ count (i+1).val % 2 = 1) ↔ rev i = false
  rw [hpar, hs]
  cases rev i <;> simp <;> omega

private noncomputable def orientEdge (n : Fin k → ℕ) (flip : Fin k → Prop)
    (g : Fin k → ℕ → ℕ) (i : Fin k) (a : ℕ) : ℕ := by
  classical
  let b := min a (n i-1)
  let input := if flip i then n i-1-b else b
  let output := g i input
  exact if flip (i+1) then n (i+1)-1-output else output

private theorem orientEdge_bounded (n : Fin k → ℕ) (flip : Fin k → Prop)
    (g : Fin k → ℕ → ℕ) (hn : ∀ i, 0 < n i)
    (hb : ∀ i a, a < n i → g i a < n (i+1)) (i : Fin k) (a : ℕ) :
    orientEdge n flip g i a < n (i+1) := by
  classical
  have hcap := min_le_right a (n i-1)
  have hp := hn i
  have hi : (if flip i then n i-1-min a (n i-1) else min a (n i-1)) < n i := by
    split <;> omega
  have hval := hb i _ hi
  unfold orientEdge
  dsimp
  split <;> omega

private theorem orientEdge_tick (n : Fin k → ℕ) (flip : Fin k → Prop)
    (g : Fin k → ℕ → ℕ) (x : Fin k → ℕ) (hx : Valid n x) :
    tick (orientEdge n flip g) (reflect n flip x) = reflect n flip (tick g x) := by
  classical
  funext j
  let i := j-1
  have hji : i+1 = j := sub_add_cancel _ _
  have hr := reflect_valid n flip x hx i
  have ht := reflect_twice n flip x hx
  change orientEdge n flip g i (reflect n flip x i) = reflect n flip (tick g x) j
  unfold orientEdge
  dsimp
  rw [min_eq_left (by omega), hji]
  have heq := congrFun ht i
  change (if flip i then n i-1-reflect n flip x i else reflect n flip x i) = x i at heq
  rw [heq]
  simp [reflect, tick, i]

private theorem orientEdge_monotone (n : Fin k → ℕ) (g : Fin k → ℕ → ℕ)
    (hn : ∀ i, 0 < n i) (rev : Fin k → Bool) (flip : Fin k → Prop)
    (hs : ∀ i, (flip i ↔ flip (i+1)) ↔ rev i = false)
    (hg : ∀ i a b, a ≤ b → b < n i →
      if rev i then g i b ≤ g i a else g i a ≤ g i b)
    (hb : ∀ i a, a < n i → g i a < n (i+1)) :
    ∀ i, Monotone (orientEdge n flip g i) := by
  classical
  intro i a b hab
  have hle := min_le_min_right (n i-1) hab
  have hcap := min_le_right b (n i-1)
  have hp := hn i
  have ha : min a (n i-1) < n i := by omega
  have hb' : min b (n i-1) < n i := by omega
  have hsign := hs i
  unfold orientEdge
  dsimp
  by_cases hi : flip i <;> by_cases hj : flip (i+1)
  · have hr : rev i = false := hsign.mp ⟨fun _ => hj, fun _ => hi⟩
    have harg : n i-1-min b (n i-1) ≤ n i-1-min a (n i-1) := by omega
    have h₁ := hb i (n i-1-min a (n i-1)) (by omega)
    have h₂ := hb i (n i-1-min b (n i-1)) (by omega)
    have hh := hg i _ _ harg (by omega)
    simp [hr] at hh
    simp only [hi, hj, if_true]
    omega
  · have hr : rev i = true := by
      cases h : rev i
      · exact False.elim (hj ((hsign.mpr h).mp hi))
      · rfl
    have harg : n i-1-min b (n i-1) ≤ n i-1-min a (n i-1) := by omega
    simpa [hi, hj, hr] using hg i _ _ harg (by omega)
  · have hr : rev i = true := by
      cases h : rev i
      · exact False.elim (hi ((hsign.mpr h).mpr hj))
      · rfl
    have h₁ := hb i _ ha
    have h₂ := hb i _ hb'
    have hh := hg i _ _ hle hb'
    simp [hr] at hh
    simp only [hi, hj, if_true, if_false]
    omega
  · have hr : rev i = false := hsign.mp ⟨fun h => (hi h).elim, fun h => (hj h).elim⟩
    simpa [hi, hj, hr] using hg i _ _ hle hb'

private theorem orientEdge_signed (n : Fin k → ℕ) (f : Fin k → ℕ → ℕ)
    (rev : Fin k → Bool) (flip : Fin k → Prop)
    (hs : ∀ i, (flip i ↔ flip (i+1)) ↔ rev i = false)
    (hf : ∀ i, Monotone (f i))
    (hb : ∀ i a, a < n i → f i a < n (i+1)) :
    ∀ i a b, a ≤ b → b < n i →
      if rev i then orientEdge n flip f i b ≤ orientEdge n flip f i a
      else orientEdge n flip f i a ≤ orientEdge n flip f i b := by
  classical
  intro i a b hab hvalid
  have ha : a < n i := hab.trans_lt hvalid
  have hsign := hs i
  simp only [orientEdge, min_eq_left (show a ≤ n i-1 by omega),
    min_eq_left (show b ≤ n i-1 by omega)]
  by_cases hi : flip i <;> by_cases hj : flip (i+1)
  · have hr : rev i = false := hsign.mp ⟨fun _ => hj, fun _ => hi⟩
    have hh := hf i (show n i-1-b ≤ n i-1-a by omega)
    simp [hi, hj, hr]
    omega
  · have hr : rev i = true := by
      cases h : rev i
      · exact False.elim (hj ((hsign.mpr h).mp hi))
      · rfl
    simpa [hi, hj, hr] using hf i (show n i-1-b ≤ n i-1-a by omega)
  · have hr : rev i = true := by
      cases h : rev i
      · exact False.elim (hi ((hsign.mpr h).mpr hj))
      · rfl
    have hh := hf i hab
    simp [hi, hj, hr]
    omega
  · have hr : rev i = false := hsign.mp ⟨fun h => (hi h).elim, fun h => (hj h).elim⟩
    simpa [hi, hj, hr] using hf i hab

/-- An even prescribed sign pattern is equivalent to the monotone model on the
same rank intervals. One involutive coordinate reflection gives both directions
of the construction and intertwines the synchronous ticks. -/
theorem even_sign_reorientation (n : Fin k → ℕ) (hn : ∀ i, 0 < n i)
    (rev : Fin k → Bool)
    (he : Even (∑ d ∈ Finset.range k, if rev (d : Fin k) then (1 : ℕ) else 0)) :
    ∃ flip : Fin k → Prop,
      (∀ x, Valid n x → Valid n (reflect n flip x) ∧
        reflect n flip (reflect n flip x) = x) ∧
      (∀ g : Fin k → ℕ → ℕ,
        (∀ i a b, a ≤ b → b < n i →
          if rev i then g i b ≤ g i a else g i a ≤ g i b) →
        (∀ i a, a < n i → g i a < n (i+1)) →
        ∃ f : Fin k → ℕ → ℕ,
          (∀ i, Monotone (f i)) ∧
          (∀ i a, a < n i → f i a < n (i+1)) ∧
          ∀ x, Valid n x → tick f (reflect n flip x) = reflect n flip (tick g x)) ∧
      (∀ f : Fin k → ℕ → ℕ, (∀ i, Monotone (f i)) →
        (∀ i a, a < n i → f i a < n (i+1)) →
        ∃ g : Fin k → ℕ → ℕ,
          (∀ i a b, a ≤ b → b < n i →
            if rev i then g i b ≤ g i a else g i a ≤ g i b) ∧
          (∀ i a, a < n i → g i a < n (i+1)) ∧
          ∀ x, Valid n x → tick g (reflect n flip x) = reflect n flip (tick f x)) := by
  obtain ⟨flip, hs⟩ := even_sign_orientation rev he
  refine ⟨flip, fun x hx => ⟨reflect_valid n flip x hx, reflect_twice n flip x hx⟩, ?_, ?_⟩
  · intro g hg hb
    exact ⟨orientEdge n flip g, orientEdge_monotone n g hn rev flip hs hg hb,
      fun i a _ => orientEdge_bounded n flip g hn hb i a, orientEdge_tick n flip g⟩
  · intro f hf hb
    exact ⟨orientEdge n flip f, orientEdge_signed n f rev flip hs hf hb,
      fun i a _ => orientEdge_bounded n flip f hn hb i a, orientEdge_tick n flip f⟩

end D5.S1.FixedPoints.CyclicFiniteChains
