/- GID: D5 / S1 / FixedPoints / OddCyclicFiniteChains
   generality: G
   mirror - B: D5 / B / S1 / FixedPoints / OddCyclicFiniteChains
   mirror - E: none(waiver:evidence - not - specified - by - formal - manifest)
   anchors: []
   utility: none
   digest: Periodic ranks and transient bounds for cyclic chains with one reversing seam. -/

import D5.S1.FixedPoints.CyclicFiniteChains
import Mathlib.Data.Finset.Sort
import Batteries.Tactic.OpenPrivate

/-! Periodic ranks, rotation with reversal, and acceptance on odd-sign finite-chain cycles. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S1.FixedPoints.OddCyclicFiniteChains

open Function
open Fin.NatCast
open CyclicFiniteChains

open private travel_add iterate_tick_travel round_eq_iterate round_commute round_iterate
  monotone_periodic_fixed travel_valid round_bounded iterate_bounded travel_rounds
  mem_fixedRanks add_distance distance_lt distance_succ from D5.S1.FixedPoints.CyclicFiniteChains

variable {k : ℕ} [NeZero k]

/-- The seam is indexed by its outgoing edge. -/
def SingleSeam (f : Fin k → ℕ → ℕ) (seam : Fin k) : Prop :=
  Antitone (f seam) ∧ ∀ i ≠ seam, Monotone (f i)

private theorem travel_monotone_until {f : Fin k → ℕ → ℕ} {seam : Fin k}
    (hf : SingleSeam f seam) (i : Fin k) (t : ℕ)
    (havoid : ∀ s < t, i + (s : Fin k) ≠ seam) :
    Monotone (fun a => travel f i a t) := by
  induction t with
  | zero => exact monotone_id
  | succ t ih =>
    intro a b hab
    exact hf.2 _ (havoid t (by omega)) (ih (fun s hs => havoid s (by omega)) hab)

private theorem round_antitone {f : Fin k → ℕ → ℕ} {seam : Fin k}
    (hf : SingleSeam f seam) (i : Fin k) : Antitone (round f i) := by
  let d := distance i seam
  have hd : d < k := distance_lt i seam
  have hs : i + (d : Fin k) = seam := add_distance i seam
  have avoid (s : ℕ) (hsk : s < k) (hne : s ≠ d) : i + (s : Fin k) ≠ seam := by
    rw [← hs]
    intro he
    have hv := congrArg Fin.val (add_left_cancel he)
    simp [Nat.mod_eq_of_lt hsk, Nat.mod_eq_of_lt hd] at hv
    exact hne hv
  have hpre := travel_monotone_until hf i d (fun s h => avoid s (h.trans hd) h.ne)
  have hpost := travel_monotone_until hf (i + ((d + 1 : ℕ) : Fin k)) (k - (d + 1))
    (by
      intro s h
      rw [add_assoc, ← Nat.cast_add]
      exact avoid _ (by omega) (by omega))
  intro a b hab
  unfold round
  have hsplit (x : ℕ) : travel f i x k =
      travel f (i + ((d + 1 : ℕ) : Fin k)) (travel f i x (d + 1)) (k - (d + 1)) := by
    rw [← travel_add, Nat.add_sub_of_le (by omega)]
  rw [hsplit, hsplit]
  apply hpost
  rw [travel, travel, hs]
  exact hf.1 (hpre hab)

omit [NeZero k] in
/-- The alphabet at a site consists of valid ranks fixed by two full rounds. -/
noncomputable def periodicRanks (n : Fin k → ℕ) (f : Fin k → ℕ → ℕ)
    (i : Fin k) : Finset ℕ :=
  letI : NeZero k := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
  fixedRanks (n i) ((round f i)^[2])

private theorem mem_periodicRanks {n : Fin k → ℕ} {f : Fin k → ℕ → ℕ}
    {i : Fin k} {a : ℕ} :
    a ∈ periodicRanks n f i ↔ a < n i ∧ (round f i)^[2] a = a :=
  mem_fixedRanks _ _ _

private theorem two_rounds (f : Fin k → ℕ → ℕ) (x : Fin k → ℕ) (i : Fin k) :
    (tick f)^[2 * k] x i = (round f i)^[2] (x i) := by
  rw [Nat.mul_comm, iterate_mul, round_iterate]

private theorem antitone_periodic_square {g : ℕ → ℕ} (hg : Antitone g)
    {a p : ℕ} (hp : 0 < p) (ha : IsPeriodicPt g p a) : g^[2] a = a :=
  monotone_periodic_fixed (by intro x y h; exact hg (hg h))
    hp (ha.iterate 2)

/-- On valid states, membership in the periodic restriction is equivalent to
two - round return and to coordinatewise membership in the local alphabets. -/
theorem periodic_iff_two_rounds (n : Fin k → ℕ) (f : Fin k → ℕ → ℕ)
    (seam : Fin k) (hf : SingleSeam f seam) (x : Fin k → ℕ) (hx : Valid n x) :
    (x ∈ periodicPts (tick f) ↔ (tick f)^[2 * k] x = x) ∧
      ((tick f)^[2 * k] x = x ↔ ∀ i, x i ∈ periodicRanks n f i) := by
  constructor
  · constructor
    · intro h
      obtain ⟨p, hp, hper⟩ := mem_periodicPts.mp h
      have hround := hper.iterate k
      funext i
      rw [two_rounds]
      apply antitone_periodic_square (round_antitone hf i) hp
      simpa [IsPeriodicPt, IsFixedPt, round_iterate] using congrFun hround.eq i
    · exact mk_mem_periodicPts (Nat.mul_pos (by decide) (NeZero.pos k))
  · simp only [mem_periodicRanks, hx, true_and]
    exact ⟨fun h i => by rw [← two_rounds, h],
      fun h => funext fun i => (two_rounds f x i).trans (h i)⟩

private theorem square_commute (f : Fin k → ℕ → ℕ) (i : Fin k) (a t : ℕ) :
    (round f (i + (t : Fin k)))^[2] (travel f i a t) =
      travel f i ((round f i)^[2] a) t := by
  simp only [iterate_succ_apply', iterate_zero_apply, round_commute]

private theorem travel_periodicRanks {n : Fin k → ℕ} {f : Fin k → ℕ → ℕ}
    (hb : ∀ i a, a < n i → f i a < n (i + 1))
    (i : Fin k) (a t : ℕ) (ha : a ∈ periodicRanks n f i) :
    travel f i a t ∈ periodicRanks n f (i + (t : Fin k)) := by
  obtain ⟨hav, haf⟩ := mem_periodicRanks.mp ha
  exact mem_periodicRanks.mpr
    ⟨travel_valid n f hb i a hav t, by rw [square_commute, haf]⟩

private theorem travel_two_rounds (f : Fin k → ℕ → ℕ) (i : Fin k) (a : ℕ) :
    travel f i a (2 * k) = (round f i)^[2] a := by
  simpa [travel] using travel_rounds f i a 0 2

private def transport (n : Fin k → ℕ) (f : Fin k → ℕ → ℕ)
    (hb : ∀ i a, a < n i → f i a < n (i + 1)) (i : Fin k) (d : ℕ) :
    periodicRanks n f i → periodicRanks n f (i + (d : Fin k)) :=
  fun a => ⟨travel f i a.val d, travel_periodicRanks hb i a.val d a.property⟩

private theorem transport_bijective {n : Fin k → ℕ} {f : Fin k → ℕ → ℕ}
    (hb : ∀ i a, a < n i → f i a < n (i + 1)) (i : Fin k) {d : ℕ} (hd : d ≤ 2 * k) :
    Bijective (transport n f hb i d) := by
  let j := i + (d : Fin k)
  have hsum : d + (2 * k - d) = 2 * k := Nat.add_sub_of_le hd
  have hj : j + ((2 * k - d : ℕ) : Fin k) = i := by
    rw [show j = i + (d : Fin k) from rfl, add_assoc, ← Nat.cast_add, hsum]
    simp
  have hleft (a : periodicRanks n f i) :
      travel f j (travel f i a.val d) (2 * k - d) = a.val := by
    rw [show j = i + (d : Fin k) from rfl, ← travel_add, hsum, travel_two_rounds]
    exact (mem_periodicRanks.mp a.property).2
  constructor
  · intro a b h
    apply Subtype.ext
    rw [← hleft a, ← hleft b]
    exact congrArg (fun u : periodicRanks n f j => travel f j u.val (2 * k - d)) h
  · intro b
    let a : ℕ := travel f j b.val (2 * k - d)
    have ha : a ∈ periodicRanks n f i := by
      simpa only [hj] using travel_periodicRanks hb j b.val (2 * k - d) b.property
    refine ⟨⟨a, ha⟩, Subtype.ext ?_⟩
    change travel f i (travel f j b.val (2 * k - d)) d = b.val
    calc
      _ = travel f (j + ((2 * k - d : ℕ) : Fin k)) (travel f j b.val (2 * k - d)) d :=
        congrArg (fun site => travel f site (travel f j b.val (2 * k - d)) d) hj.symm
      _ = _ := by
        rw [← travel_add, Nat.add_comm (2 * k - d) d, hsum, travel_two_rounds]
        exact (mem_periodicRanks.mp b.property).2

private theorem card_at {n : Fin k → ℕ} {f : Fin k → ℕ → ℕ}
    (hb : ∀ i a, a < n i → f i a < n (i + 1)) (i j : Fin k) :
    (periodicRanks n f i).card = (periodicRanks n f j).card := by
  classical
  have hd := distance_lt i j
  have hc := Fintype.card_congr (Equiv.ofBijective _ (transport_bijective hb i
    (d := distance i j) (by omega)))
  simpa only [Fintype.card_coe, add_distance] using hc

private theorem orbit_hits_periodicRanks {n : Fin k → ℕ} {f : Fin k → ℕ → ℕ}
    {seam : Fin k} (hf : SingleSeam f seam)
    (hb : ∀ i a, a < n i → f i a < n (i + 1))
    (i : Fin k) (a : ℕ) (ha : a < n i) :
    (round f i)^[n i - (periodicRanks n f i).card] a ∈ periodicRanks n f i := by
  classical
  let g := round f i
  let bad := (Finset.range (n i)).filter (fun b => g^[2] b ≠ b)
  let T := n i - (periodicRanks n f i).card
  have hc : (periodicRanks n f i).card + bad.card = n i := by
    simpa [periodicRanks, fixedRanks, g, bad] using
      (Finset.card_filter_add_card_filter_not (s := Finset.range (n i)) (fun b => g^[2] b = b))
  have hlater {s : ℕ} (hs : s ≤ T) (he : g^[2] (g^[s] a) = g^[s] a) :
      g^[2] (g^[T] a) = g^[T] a := by
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hs
    rw [hd, Nat.add_comm s d, iterate_add_apply,
      ← iterate_add_apply, Nat.add_comm 2 d, iterate_add_apply, he]
  by_contra h
  have hbound := iterate_bounded (n i) g (round_bounded n f hb i) a ha
  have hbad (s : ℕ) (hs : s ≤ T) : g^[2] (g^[s] a) ≠ g^[s] a :=
    fun he => h (mem_periodicRanks.mpr ⟨hbound T, hlater hs he⟩)
  have hmem : Set.MapsTo (fun t : ℕ => g^[t] a) ↑(Finset.range (T + 1)) ↑bad := by
    intro t ht
    have ht' := Finset.mem_range.mp ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hbound t), hbad t (by omega)⟩
  have hinj : Set.InjOn (fun t : ℕ => g^[t] a) ↑(Finset.range (T + 1)) := by
    intro s hs t ht he
    wlog hst : s ≤ t generalizing s t
    · exact (this ht hs he.symm (by omega)).symm
    by_contra hne
    have hs' := Finset.mem_range.mp hs
    have hper : IsPeriodicPt g (t - s) (g^[s] a) := by
      rw [IsPeriodicPt, IsFixedPt, ← iterate_add_apply, Nat.sub_add_cancel hst]
      exact he.symm
    exact hbad s (by omega) (antitone_periodic_square (round_antitone hf i) (by omega) hper)
  have hcard := Finset.card_le_card_of_injOn _ hmem hinj
  rw [Finset.card_range] at hcard
  dsimp [T] at hcard
  omega

/-- If each site reaches a size - m chain within L ticks, every valid initial
state is periodic by k times the number of nonperiodic ranks there, plus L. -/
theorem synchronous_acceptance (n : Fin k → ℕ) (f : Fin k → ℕ → ℕ)
    (seam : Fin k) (hf : SingleSeam f seam)
    (hb : ∀ i a, a < n i → f i a < n (i + 1))
    (m L : ℕ) (hnear : ∀ i, ∃ j, n j = m ∧ distance i j ≤ L)
    (x : Fin k → ℕ) (hx : Valid n x) :
    (tick f)^[k * (m - (periodicRanks n f seam).card) + L] x ∈ periodicPts (tick f) := by
  let q := m - (periodicRanks n f seam).card
  let T := k * q + L
  have htravel (i : Fin k) :
      travel f i (x i) T ∈ periodicRanks n f (i + (T : Fin k)) := by
    obtain ⟨j, hj, hd⟩ := hnear i
    let d := distance i j
    have hphase : i + (d : Fin k) = j := add_distance i j
    have hvalid : travel f i (x i) d < n j := by
      simpa only [hphase] using travel_valid n f hb i (x i) (hx i) d
    have hq : q = n j - (periodicRanks n f j).card := by
      rw [← card_at hb seam j, hj]
    have hhit := orbit_hits_periodicRanks hf hb j _ hvalid
    rw [← hq] at hhit
    have hc : ((q * k : ℕ) : Fin k) = 0 := by simp
    have hphase' : i + ((d + q * k : ℕ) : Fin k) = j := by
      rw [Nat.cast_add, hc, add_zero, hphase]
    have hhit' : travel f i (x i) (d + q * k) ∈ periodicRanks n f (i + ((d + q * k : ℕ) : Fin k)) := by
      rwa [travel_rounds, hphase, hphase']
    have hle : d + q * k ≤ T := by dsimp [T, d]; rw [Nat.mul_comm q k]; omega
    obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le hle
    rw [hs, travel_add, Nat.cast_add, ← add_assoc]
    exact travel_periodicRanks hb _ _ s hhit'
  have hm (j : Fin k) : (tick f)^[T] x j ∈ periodicRanks n f j := by
    let i := j - (T : Fin k)
    have hj : i + (T : Fin k) = j := sub_add_cancel _ _
    have he := iterate_tick_travel f x i T
    rw [hj] at he
    simpa only [← he, hj] using htravel i
  have hv : Valid n ((tick f)^[T] x) := fun i => (mem_periodicRanks.mp (hm i)).1
  exact (periodic_iff_two_rounds n f seam hf _ hv).1.mpr
    ((periodic_iff_two_rounds n f seam hf _ hv).2.mpr hm)


/-- Increasing enumeration of the same number of periodic ranks at each site. -/
noncomputable def periodicAlphabet (n : Fin k → ℕ) (f : Fin k → ℕ → ℕ)
    (hb : ∀ i a, a < n i → f i a < n (i + 1)) (base i : Fin k) :
    Fin (periodicRanks n f base).card ≃o periodicRanks n f i :=
  (periodicRanks n f i).orderIsoOfFin (card_at hb i base)

/-- A cyclic word moves forward by one position and reverses the letter
crossing the seam. -/
def wordTick {r : ℕ} (seam : Fin k) (w : Fin k → Fin r) (i : Fin k) : Fin r :=
  if i = seam + 1 then (w (i - 1)).rev else w (i - 1)

private theorem label_edge (n : Fin k → ℕ) (f : Fin k → ℕ → ℕ)
    (seam : Fin k) (hf : SingleSeam f seam)
    (hb : ∀ i a, a < n i → f i a < n (i + 1)) (i : Fin k) :
    ∀ a : Fin (periodicRanks n f (seam + 1)).card,
      f i (periodicAlphabet n f hb (seam + 1) i a).val =
        (periodicAlphabet n f hb (seam + 1) (i + 1) (if i = seam then a.rev else a)).val := by
  let e (j : Fin k) := periodicAlphabet n f hb (seam + 1) j
  let j := i + ((1 : ℕ) : Fin k)
  let transfer := transport n f hb i 1
  have htransfer := transport_bijective hb i (d := 1) (by have := NeZero.pos k; omega)
  let perm := (e i).toEquiv.trans ((Equiv.ofBijective transfer htransfer).trans (e j).symm.toEquiv)
  have hperm (a) : e j (perm a) = transfer (e i a) := by simp [perm]
  have hmono (h : i ≠ seam) : Monotone perm := by
    intro a b hab
    apply (e j).le_iff_le.mp
    rw [hperm, hperm]
    simpa [transfer, transport, travel] using hf.2 i h ((e i).monotone hab)
  have hanti (h : i = seam) : Antitone perm := by
    intro a b hab
    apply (e j).le_iff_le.mp
    rw [hperm, hperm]
    simpa [transfer, transport, travel] using (h ▸ hf.1) ((e i).monotone hab)
  have eq_of_mono {r : ℕ} (p : Equiv.Perm (Fin r)) (hp : Monotone p) (a : Fin r) :
      p a = a := by
    let o : Fin r ≃o Fin r := ⟨p, (hp.strictMono_of_injective p.injective).le_iff_le⟩
    exact Fin.ext (Fin.coe_orderIso_apply o a)
  intro a
  have hp : perm a = if i = seam then a.rev else a := by
    split
    · rename_i h
      have hv := eq_of_mono (Fin.revPerm.trans perm)
        (fun _ _ hab => hanti h (Fin.rev_anti hab)) a.rev
      simpa [Fin.revPerm] using hv
    · rename_i h
      exact eq_of_mono perm (hmono h) a
  have he := congrArg Subtype.val (hperm a).symm
  rw [hp] at he
  exact (by simpa [transfer, transport, travel, e] using he :
      f i (e i a).val = (e j (if i = seam then a.rev else a)).val).trans
    (congrArg (fun site => (e site (if i = seam then a.rev else a)).val)
      (by simp only [j, Nat.cast_one]))

/-- A word of periodic rank labels determines a valid periodic state. -/
noncomputable def periodicWord (n : Fin k → ℕ) (f : Fin k → ℕ → ℕ)
    (seam : Fin k) (hf : SingleSeam f seam)
    (hb : ∀ i a, a < n i → f i a < n (i + 1)) :
    (Fin k → Fin (periodicRanks n f (seam + 1)).card) ≃
      {x : Fin k → ℕ // Valid n x ∧ x ∈ periodicPts (tick f)} where
  toFun w :=
    let x : Fin k → ℕ := fun i => (periodicAlphabet n f hb (seam + 1) i (w i)).val
    have hm (i) : x i ∈ periodicRanks n f i :=
      (periodicAlphabet n f hb (seam + 1) i (w i)).property
    have hv : Valid n x := fun i => (mem_periodicRanks.mp (hm i)).1
    ⟨x, hv, (periodic_iff_two_rounds n f seam hf x hv).1.mpr
      ((periodic_iff_two_rounds n f seam hf x hv).2.mpr hm)⟩
  invFun x i := (periodicAlphabet n f hb (seam + 1) i).symm
    ⟨x.val i, (periodic_iff_two_rounds n f seam hf x.val x.property.1).2.mp
      ((periodic_iff_two_rounds n f seam hf x.val x.property.1).1.mp x.property.2) i⟩
  left_inv w := by
    funext i
    exact (periodicAlphabet n f hb (seam + 1) i).symm_apply_apply _
  right_inv x := by
    apply Subtype.ext
    funext i
    exact congrArg Subtype.val ((periodicAlphabet n f hb (seam + 1) i).apply_symm_apply _)

/-- The canonical word representation intertwines a synchronous tick with
rotation and reversal at the seam. All sites have the same alphabet size,
which lies between one and the size of each nonempty chain. -/
theorem periodic_word_tick (n : Fin k → ℕ) (f : Fin k → ℕ → ℕ)
    (seam : Fin k) (hf : SingleSeam f seam)
    (hb : ∀ i a, a < n i → f i a < n (i + 1)) (hn : ∀ i, 0 < n i)
    :
    (∀ w, tick f (periodicWord n f seam hf hb w).val =
      (periodicWord n f seam hf hb (wordTick seam w)).val) ∧
    ∀ i, (periodicRanks n f i).card = (periodicRanks n f (seam + 1)).card ∧
      1 ≤ (periodicRanks n f i).card ∧ (periodicRanks n f i).card ≤ n i := by
  constructor
  · intro w
    funext j
    let i := j - 1
    have hi : i + 1 = j := sub_add_cancel _ _
    have he : i = seam ↔ j = seam + 1 := by rw [← hi, add_left_inj]
    have h := label_edge n f seam hf hb i (w i)
    rw [hi, if_congr he rfl rfl] at h
    exact h
  · classical
    intro i
    refine ⟨card_at hb i _, Finset.card_pos.mpr
      ⟨_, orbit_hits_periodicRanks hf hb i 0 (hn i)⟩, ?_⟩
    simpa [periodicRanks, fixedRanks] using
      (Finset.card_filter_le (s := Finset.range (n i)) (fun a => (round f i)^[2] a = a))


private theorem distance_add (base i : Fin k) (t : ℕ) :
    distance base (i + (t : Fin k)) = (distance base i + t) % k := by
  have h : i + (t : Fin k) - base = (i - base) + (t : Fin k) := by
    simp only [sub_eq_add_neg]
    ac_rfl
  rw [distance, h, Fin.val_add, Fin.val_natCast, Nat.add_mod_mod]
  rfl

private theorem word_travel {r : ℕ} (seam : Fin k) (w : Fin k → Fin r) (i : Fin k) (t : ℕ) :
    (wordTick seam)^[t] w (i + (t : Fin k)) =
      Fin.rev^[(distance (seam + 1) i + t) / k] (w i) := by
  let d := distance (seam + 1) i
  have hd : d < k := distance_lt _ _
  induction t with
  | zero => simp [Nat.div_eq_of_lt hd, d]
  | succ t ih =>
    rw [iterate_succ_apply', wordTick, Nat.cast_succ, ← add_assoc, add_sub_cancel_right, ih]
    have he : i + (t : Fin k) + 1 = seam + 1 ↔ k ∣ d + t + 1 := by
      have hz (j : Fin k) : distance (seam + 1) j = 0 ↔ j = seam + 1 := by
        simp [distance, Fin.val_eq_zero_iff, sub_eq_zero]
      rw [← hz, add_assoc, ← Nat.cast_succ, distance_add, Nat.dvd_iff_mod_eq_zero,
        Nat.add_succ]
    rw [Nat.add_succ, Nat.succ_div, if_congr he rfl rfl]
    split
    · rw [Nat.add_one, iterate_succ_apply']
    · rfl

private theorem word_round {r : ℕ} (seam : Fin k) (w : Fin k → Fin r) :
    (wordTick seam)^[k] w = fun i => (w i).rev := by
  funext i
  simpa [Nat.add_div_right, NeZero.pos k, Nat.div_eq_of_lt (distance_lt (seam + 1) i)] using
    word_travel seam w i k

private theorem word_fixed {r : ℕ} (seam : Fin k) {w : Fin k → Fin r}
    (h : (wordTick seam)^[k] w = w) :
    ∃ a : Fin r, a.rev = a ∧ w = fun _ => a := by
  rw [word_round] at h
  have ha (i : Fin k) : (w i).rev = w i := congrFun h i
  refine ⟨w 0, ha 0, funext fun i => ?_⟩
  apply Fin.ext
  have h₀ := congrArg Fin.val (ha 0)
  have hi := congrArg Fin.val (ha i)
  simp only [Fin.val_rev] at h₀ hi
  have := (w i).isLt
  have := (w 0).isLt
  omega

private theorem word_fix_iff {r : ℕ} (seam : Fin k) (w : Fin k → Fin r) :
    IsFixedPt (wordTick seam) w ↔ ∃ a : Fin r, a.rev = a ∧ w = fun _ => a := by
  constructor
  · intro h
    exact word_fixed seam (h.iterate k).eq
  · rintro ⟨a, h, rfl⟩
    funext i
    simp [wordTick, h]

private theorem fixed_letter_iff (r : ℕ) : (∃ a : Fin r, a.rev = a) ↔ Odd r := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a.val, ?_⟩
    have h := congrArg Fin.val ha
    simp only [Fin.val_rev] at h
    have := a.isLt
    omega
  · rintro ⟨a, rfl⟩
    exact ⟨⟨a, by omega⟩, Fin.ext (by simp [Fin.val_rev]; omega)⟩

private theorem word_period_of_stream {r : ℕ} (seam : Fin k) (u : ℕ → Fin r)
    (ha : ∀ t, u (t + k) = (u t).rev) (p : ℕ) :
    let w := fun i => u (distance (seam + 1) i)
    IsPeriodicPt (wordTick seam) p w ↔ ∀ d < k, u (d + p) = u d := by
  let w : Fin k → Fin r := fun i => u (distance (seam + 1) i)
  have hq (d q : ℕ) : u (d + k * q) = Fin.rev^[q] (u d) := by
    induction q with
    | zero => simp
    | succ q ih => rw [Nat.mul_succ, ← Nat.add_assoc, ha, ih, iterate_succ_apply']
  have he (i : Fin k) :
      u (distance (seam + 1) i + p) = Fin.rev^[(distance (seam + 1) i + p) / k]
        (w (i + (p : Fin k))) := by
    let s := distance (seam + 1) i + p
    have h := hq (s % k) (s / k)
    rwa [Nat.mod_add_div, ← distance_add] at h
  have hrev (q : ℕ) (a : Fin r) : Fin.rev^[q] (Fin.rev^[q] a) = a :=
    ((Fin.rev_involutive.leftInverse.iterate q) a)
  change IsPeriodicPt (wordTick seam) p w ↔ _
  constructor
  · intro hp d hd
    let i := seam + 1 + (d : Fin k)
    have hi : distance (seam + 1) i = d := by simp [i, distance, Nat.mod_eq_of_lt hd]
    have hp' := word_travel seam w i p
    rw [hp.eq] at hp'
    calc
      u (d + p) = u (distance (seam + 1) i + p) := by rw [hi]
      _ = w i := by rw [he, hp', hrev]
      _ = u d := congrArg u hi
  · intro hp
    funext j
    let i := j - (p : Fin k)
    have hj : i + (p : Fin k) = j := sub_add_cancel _ _
    have hi := word_travel seam w i p
    rw [hj] at hi
    rw [hi]
    have hstream : u (distance (seam + 1) i + p) = w i := hp _ (distance_lt _ _)
    rw [← hstream, he, hj, hrev]

private theorem half_period_arithmetic {d : ℕ} (hd : d ∣ 2 * k) (hn : ¬ d ∣ k) :
    ∃ h q : ℕ, 0 < h ∧ d = 2 * h ∧ k = h * (2 * q + 1) := by
  obtain ⟨v, hv⟩ := hd
  have hvo : v % 2 = 1 := by
    by_contra hh
    have hve : v = 2 * (v / 2) := by omega
    apply hn
    refine ⟨v / 2, ?_⟩
    rw [hve, ← Nat.mul_assoc, Nat.mul_comm d 2, Nat.mul_assoc] at hv
    omega
  have hd' : d = 2 * (d / 2) := by
    have hmod := congrArg (· % 2) hv
    rw [Nat.mul_mod d v 2, hvo, Nat.mul_one, Nat.mod_mod] at hmod
    have hz : (2 * k) % 2 = 0 := by simp
    rw [hz] at hmod
    omega
  refine ⟨d / 2, v / 2, ?_, hd', ?_⟩
  · by_contra hh
    have : d = 0 := by omega
    simp [this, NeZero.ne k] at hv
  · rw [hd', Nat.mul_assoc] at hv
    have hv' : v = 2 * (v / 2) + 1 := by omega
    rw [← hv']
    omega

private theorem word_realizes_period {r : ℕ} (seam : Fin k) (hr : 2 ≤ r)
    {d : ℕ} (hd : d ∣ 2 * k) (hn : ¬ d ∣ k) :
    ∃ w : Fin k → Fin r, minimalPeriod (wordTick seam) w = d := by
  obtain ⟨h, q, hh, hd', hk⟩ := half_period_arithmetic hd hn
  let a : Fin r := ⟨0, by omega⟩
  have hne : a ≠ a.rev := by
    intro he
    have he' := congrArg Fin.val he
    simp [a, Fin.val_rev] at he'
    omega
  let u (t : ℕ) : Fin r := if (t / h) % 2 = 0 then a else a.rev
  have hu (t : ℕ) : u (t + k) = (u t).rev := by
    have hdiv : (t + k) / h = t / h + (2 * q + 1) := by
      rw [hk, Nat.mul_comm h, Nat.add_mul_div_right _ _ hh]
    simp only [u, hdiv]
    by_cases ht : (t / h) % 2 = 0 <;>
      simp [ht, show (t / h + (2 * q + 1)) % 2 = 0 ↔ (t / h) % 2 ≠ 0 by omega]
  let w : Fin k → Fin r := fun i => u (distance (seam + 1) i)
  have hp : IsPeriodicPt (wordTick seam) d w := by
    apply (word_period_of_stream seam u hu d).mpr
    intro s _
    have hdiv : (s + d) / h = s / h + 2 := by
      rw [hd', Nat.add_mul_div_right _ _ hh]
    simp only [u, hdiv, show ∀ x : ℕ, (x + 2) % 2 = x % 2 by omega]
  let p := minimalPeriod (wordTick seam) w
  have pd := hp.minimalPeriod_dvd
  have hdpos : 0 < d := by omega
  have hp0 : 0 < p := minimalPeriod_pos_of_mem_periodicPts (mk_mem_periodicPts hdpos hp)
  have hp_le := Nat.le_of_dvd hdpos pd
  have hhk : h ≤ k := Nat.le_of_dvd (NeZero.pos k) ⟨_, hk⟩
  refine ⟨w, ?_⟩
  by_contra hpd
  have hlt : p < d := by omega
  have hsame := (word_period_of_stream seam u hu p).mp
    (iterate_minimalPeriod (f := wordTick seam) (x := w))
  let s := h - p
  have hsh : s < h := by dsimp [s]; omega
  have hs : s < k := hsh.trans_le hhk
  have hsp : h ≤ s + p ∧ s + p < h * 2 := by dsimp [s]; omega
  have hd₀ : s / h = 0 := Nat.div_eq_of_lt hsh
  have hd₁ : (s + p) / h = 1 := by
    apply Nat.le_antisymm
    · exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hh).mpr (by simpa [Nat.mul_comm] using hsp.2))
    · apply (Nat.le_div_iff_mul_le hh).mpr
      simpa using hsp.1
  have he := hsame s hs
  simp [u, hd₀, hd₁] at he
  exact hne he.symm

private theorem word_iterate_image (n : Fin k → ℕ) (f : Fin k → ℕ → ℕ)
    (seam : Fin k) (hf : SingleSeam f seam)
    (hb : ∀ i a, a < n i → f i a < n (i + 1)) (hn : ∀ i, 0 < n i)
    (w : Fin k → Fin (periodicRanks n f (seam + 1)).card) (t : ℕ) :
    (tick f)^[t] (periodicWord n f seam hf hb w).val =
      (periodicWord n f seam hf hb ((wordTick seam)^[t] w)).val := by
  have hs : Semiconj (fun w => (periodicWord n f seam hf hb w).val) (wordTick seam) (tick f) :=
    fun w => ((periodic_word_tick n f seam hf hb hn).1 w).symm
  exact (hs.iterate_right t w).symm

private theorem word_preserves_period (n : Fin k → ℕ) (f : Fin k → ℕ → ℕ)
    (seam : Fin k) (hf : SingleSeam f seam)
    (hb : ∀ i a, a < n i → f i a < n (i + 1)) (hn : ∀ i, 0 < n i)
    (w : Fin k → Fin (periodicRanks n f (seam + 1)).card) :
    minimalPeriod (tick f) (periodicWord n f seam hf hb w).val =
      minimalPeriod (wordTick seam) w := by
  apply minimalPeriod_eq_minimalPeriod_iff.mpr
  intro p
  simp only [IsPeriodicPt, IsFixedPt, word_iterate_image n f seam hf hb hn,
    Subtype.val_inj, Equiv.apply_eq_iff_eq]

/-- The exact positive least periods of global states. The period - one
alternative comes from the midpoint of an odd alphabet. -/
theorem period_spectrum (n : Fin k → ℕ) (f : Fin k → ℕ → ℕ)
    (seam : Fin k) (hf : SingleSeam f seam)
    (hb : ∀ i a, a < n i → f i a < n (i + 1)) (hn : ∀ i, 0 < n i)
    (d : ℕ) (hd : 0 < d) :
    (∃ x : Fin k → ℕ, Valid n x ∧ minimalPeriod (tick f) x = d) ↔
      (d = 1 ∧ Odd (periodicRanks n f (seam + 1)).card) ∨
      (2 ≤ (periodicRanks n f (seam + 1)).card ∧ d ∣ 2 * k ∧ ¬ d ∣ k) := by
  let e := periodicWord n f seam hf hb
  let r := (periodicRanks n f (seam + 1)).card
  constructor
  · rintro ⟨x, hx, hp⟩
    have hper := minimalPeriod_pos_iff_mem_periodicPts.mp (hp ▸ hd)
    let w := e.symm ⟨x, hx, hper⟩
    have hw : (e w).val = x := congrArg Subtype.val (e.apply_symm_apply _)
    have hm := word_preserves_period n f seam hf hb hn w
    rw [show periodicWord n f seam hf hb = e from rfl, hw, hp] at hm
    by_cases hdk : d ∣ k
    · have hk : IsPeriodicPt (wordTick seam) k w :=
        isPeriodicPt_iff_minimalPeriod_dvd.mpr (hm ▸ hdk)
      obtain ⟨a, ha, hea⟩ := word_fixed seam hk.eq
      have hfix := (word_fix_iff seam w).mpr ⟨a, ha, hea⟩
      exact Or.inl ⟨hm.trans (minimalPeriod_eq_one_iff_isFixedPt.mpr hfix),
        (fixed_letter_iff r).mp ⟨a, ha⟩⟩
    · refine Or.inr ⟨?_, ?_, hdk⟩
      · by_contra hr
        have hf' : IsFixedPt (wordTick seam) w := by
          funext i
          apply Fin.ext
          have ha := (wordTick seam w i).isLt
          have hb := (w i).isLt
          change _ < r at ha hb
          omega
        have hd' := hm.trans (minimalPeriod_eq_one_iff_isFixedPt.mpr hf')
        exact hdk (hd' ▸ one_dvd k)
      · rw [← hp]
        exact (show IsPeriodicPt (tick f) (2 * k) x from
          (periodic_iff_two_rounds n f seam hf x hx).1.mp hper).minimalPeriod_dvd
  · intro h
    have hw : ∃ w : Fin k → Fin r, minimalPeriod (wordTick seam) w = d := by
      rcases h with ⟨rfl, ho⟩ | ⟨hr, hd', hn'⟩
      · obtain ⟨a, ha⟩ := (fixed_letter_iff r).mpr ho
        exact ⟨fun _ => a, minimalPeriod_eq_one_iff_isFixedPt.mpr
          ((word_fix_iff seam _).mpr ⟨a, ha, rfl⟩)⟩
      · exact word_realizes_period seam hr hd' hn'
    obtain ⟨w, hw⟩ := hw
    exact ⟨(e w).val, (e w).property.1, (word_preserves_period n f seam hf hb hn w).trans hw⟩

/-- A single midpoint word gives the unique equilibrium for an odd alphabet.
Even alphabets have no equilibrium. -/
theorem equilibrium_count (n : Fin k → ℕ) (f : Fin k → ℕ → ℕ)
    (seam : Fin k) (hf : SingleSeam f seam)
    (hb : ∀ i a, a < n i → f i a < n (i + 1)) (hn : ∀ i, 0 < n i) :
    Nat.card (Equilibria n f) = if Odd (periodicRanks n f (seam + 1)).card then 1 else 0 := by
  let e := periodicWord n f seam hf hb
  let r := (periodicRanks n f (seam + 1)).card
  have hword (x : Equilibria n f) : ∃ a : Fin r, a.rev = a ∧
      x.val = (e (fun _ => a)).val := by
    have hp := mk_mem_periodicPts Nat.one_pos (show IsPeriodicPt (tick f) 1 x.val from x.property.2)
    let w := e.symm ⟨x.val, x.property.1, hp⟩
    have hw : (e w).val = x.val := congrArg Subtype.val (e.apply_symm_apply _)
    have hf' : IsFixedPt (wordTick seam) w := by
      apply e.injective
      apply Subtype.ext
      exact ((periodic_word_tick n f seam hf hb hn).1 w).symm.trans
        (hw ▸ x.property.2)
    obtain ⟨a, ha, h⟩ := (word_fix_iff seam w).mp hf'
    exact ⟨a, ha, hw.symm.trans (congrArg (fun w => (e w).val) h)⟩
  have : Subsingleton (Equilibria n f) := ⟨by
    intro x y
    obtain ⟨a, ha, hx⟩ := hword x
    obtain ⟨b, hb', hy⟩ := hword y
    have hab : a = b := by
      apply Fin.ext
      have h₁ := congrArg Fin.val ha
      have h₂ := congrArg Fin.val hb'
      simp only [Fin.val_rev] at h₁ h₂
      have := a.isLt
      have := b.isLt
      omega
    exact Subtype.ext (hx.trans (hab ▸ hy.symm))⟩
  change Nat.card (Equilibria n f) = if Odd r then 1 else 0
  split
  · rename_i ho
    obtain ⟨a, ha⟩ := (fixed_letter_iff r).mpr ho
    let w : Fin k → Fin r := fun _ => a
    have hw : wordTick seam w = w := (word_fix_iff seam w).mpr ⟨a,ha,rfl⟩
    have : Nonempty (Equilibria n f) := ⟨⟨(e w).val, (e w).property.1,
      ((periodic_word_tick n f seam hf hb hn).1 w).trans (congrArg (fun z => (e z).val) hw)⟩⟩
    exact Nat.card_unique
  · rename_i he
    have : IsEmpty (Equilibria n f) := ⟨fun x => by
      obtain ⟨a, ha, _⟩ := hword x
      exact he ((fixed_letter_iff r).mp ⟨a,ha⟩)⟩
    exact Nat.card_eq_zero.mpr (Or.inl inferInstance)


open private reflect_valid reflect_twice even_sign_orientation orientEdge orientEdge_bounded
  orientEdge_tick from D5.S1.FixedPoints.CyclicFiniteChains

/-- The prescribed weak signs concern the valid input intervals. -/
def SignedEdges (n : Fin k → ℕ) (rev : Fin k → Bool) (f : Fin k → ℕ → ℕ) : Prop :=
  ∀ i a b, a ≤ b → b < n i → if rev i then f i b ≤ f i a else f i a ≤ f i b

private theorem toggle_even (rev : Fin k → Bool) (seam : Fin k)
    (ho : Odd (∑ d ∈ Finset.range k, if rev (d : Fin k) then (1 : ℕ) else 0)) :
    Even (∑ d ∈ Finset.range k,
      if (if (d : Fin k) = seam then !rev (d : Fin k) else rev (d : Fin k))
        then (1 : ℕ) else 0) := by
  classical
  let s := (Finset.range k).erase seam.val
  let weight (d : ℕ) : ℕ := if rev (d : Fin k) then 1 else 0
  let other (d : ℕ) : ℕ :=
    if (if (d : Fin k) = seam then !rev (d : Fin k) else rev (d : Fin k)) then 1 else 0
  have hmem : seam.val ∈ Finset.range k := Finset.mem_range.mpr seam.isLt
  change Odd (∑ d ∈ Finset.range k, weight d) at ho
  change Even (∑ d ∈ Finset.range k, other d)
  rw [← Finset.sum_erase_add _ weight hmem] at ho
  rw [← Finset.sum_erase_add _ other hmem]
  have hsum : ∑ d ∈ s, other d = ∑ d ∈ s, weight d := by
    apply Finset.sum_congr rfl
    intro d hd
    obtain ⟨hne, hlt⟩ := Finset.mem_erase.mp hd
    have h : (d : Fin k) ≠ seam := by
      intro he
      exact hne (by
        simpa [Nat.mod_eq_of_lt (Finset.mem_range.mp hlt)] using congrArg Fin.val he)
    simp [weight, other, h]
  change Even ((∑ d ∈ s, other d) + other seam.val)
  rw [hsum]
  change Odd ((∑ d ∈ s, weight d) + weight seam.val) at ho
  rw [Nat.odd_iff] at ho
  rw [Nat.even_iff]
  cases h : rev seam <;> simp [weight, other, h, Fin.cast_val_eq_self] at * <;> omega

private theorem signed_orient {n : Fin k → ℕ} {g : Fin k → ℕ → ℕ}
    (hn : ∀ i, 0 < n i) (flip : Fin k → Prop) (rev target : Fin k → Bool)
    (hs : ∀ i, (flip i ↔ flip (i + 1)) ↔ rev i = target i)
    (hg : SignedEdges n rev g) (hb : ∀ i a, a < n i → g i a < n (i + 1)) :
    ∀ i a b, a ≤ b →
      if target i then orientEdge n flip g i b ≤ orientEdge n flip g i a
      else orientEdge n flip g i a ≤ orientEdge n flip g i b := by
  classical
  intro i a b hab
  have hl := min_le_min_right (n i - 1) hab
  have hu := min_le_right b (n i - 1)
  have hp := hn i
  have h₀ : min a (n i - 1) < n i := by omega
  have h₁ : min b (n i - 1) < n i := by omega
  have h₂ : n i - 1 - min b (n i - 1) ≤ n i - 1 - min a (n i - 1) := by omega
  have h₃ : n i - 1 - min a (n i - 1) < n i := by omega
  have raw := hg i _ _ hl h₁
  have reflected := hg i _ _ h₂ h₃
  have hb₀ := hb i _ h₀
  have hb₁ := hb i _ h₁
  have hb₂ := hb i _ h₃
  have hb₃ := hb i (n i - 1 - min b (n i - 1)) (by omega)
  have hsign := hs i
  by_cases hi : flip i <;> by_cases hj : flip (i + 1) <;>
    cases hr : rev i <;> cases ht : target i <;>
    simp [hi, hj, hr, ht, orientEdge] at hsign raw reflected ⊢ <;> omega

omit [NeZero k] in
private theorem seam_sign {n : Fin k → ℕ} {f : Fin k → ℕ → ℕ} {seam : Fin k}
    (hf : SingleSeam f seam) : SignedEdges n (fun i => decide (i = seam)) f := by
  intro i a b hab _
  by_cases hi : i = seam
  · subst i
    simpa using hf.1 hab
  · simpa [hi] using hf.2 i hi hab

/-- Any specified odd sign pattern is conjugate on valid states to the
single - seam pattern on the same rank intervals. The seam can be chosen
freely, and the same coordinate reflection works in both directions. -/
theorem odd_sign_reorientation (n : Fin k → ℕ) (hn : ∀ i, 0 < n i)
    (rev : Fin k → Bool) (seam : Fin k)
    (ho : Odd (∑ d ∈ Finset.range k, if rev (d : Fin k) then (1 : ℕ) else 0)) :
    ∃ flip : Fin k → Prop,
      (∀ x, Valid n x → Valid n (reflect n flip x) ∧
        reflect n flip (reflect n flip x) = x) ∧
      (∀ g : Fin k → ℕ → ℕ, SignedEdges n rev g →
        (∀ i a, a < n i → g i a < n (i + 1)) →
        ∃ f : Fin k → ℕ → ℕ, SingleSeam f seam ∧
          (∀ i a, a < n i → f i a < n (i + 1)) ∧
          ∀ x, Valid n x → tick f (reflect n flip x) = reflect n flip (tick g x)) ∧
      (∀ f : Fin k → ℕ → ℕ, SingleSeam f seam →
        (∀ i a, a < n i → f i a < n (i + 1)) →
        ∃ g : Fin k → ℕ → ℕ, SignedEdges n rev g ∧
          (∀ i a, a < n i → g i a < n (i + 1)) ∧
          ∀ x, Valid n x → tick g (reflect n flip x) = reflect n flip (tick f x)) := by
  let toggle (i : Fin k) := if i = seam then !rev i else rev i
  obtain ⟨flip, hflip⟩ := even_sign_orientation toggle (toggle_even rev seam ho)
  have hsign (i : Fin k) : (flip i ↔ flip (i + 1)) ↔ rev i = decide (i = seam) := by
    rw [hflip]
    by_cases hi : i = seam
    · subst i
      cases h : rev seam <;> simp [toggle, h]
    · simp [toggle, hi]
  refine ⟨flip, fun x hx => ⟨reflect_valid n flip x hx, reflect_twice n flip x hx⟩, ?_, ?_⟩
  · intro g hg hb
    refine ⟨orientEdge n flip g, ?_, fun i a _ => orientEdge_bounded n flip g hn hb i a,
      orientEdge_tick n flip g⟩
    have h := signed_orient hn flip rev (fun i => decide (i = seam)) hsign hg hb
    exact ⟨fun _ _ hab => by simpa using h seam _ _ hab,
      fun i hi _ _ hab => by simpa [hi] using h i _ _ hab⟩
  · intro f hf hb
    refine ⟨orientEdge n flip f, ?_, fun i a _ => orientEdge_bounded n flip f hn hb i a,
      orientEdge_tick n flip f⟩
    intro i a b hab _
    exact signed_orient hn flip (fun i => decide (i = seam)) rev
      (fun i => (hsign i).trans eq_comm) (seam_sign (n := n) hf) hb i a b hab

end D5.S1.FixedPoints.OddCyclicFiniteChains
