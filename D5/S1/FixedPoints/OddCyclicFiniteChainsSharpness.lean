/- GID: D5 / S1 / FixedPoints / OddCyclicFiniteChainsSharpness
   generality: G
   mirror - B: D5 / B / S1 / FixedPoints / OddCyclicFiniteChainsSharpness
   mirror - E: none(waiver:evidence - not - specified - by - formal - manifest)
   anchors: []
   utility: none
   digest: Sharp first - periodic time for every feasible odd - cycle periodic alphabet size. -/

import D5.S1.FixedPoints.OddCyclicFiniteChains

/-! The attained first-periodic tick for a single reversing seam. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S1.FixedPoints.OddCyclicFiniteChainsSharpness

open Function Fin.NatCast CyclicFiniteChains OddCyclicFiniteChains
open private travel_add travel_rounds iterate_tick_travel travel_valid add_distance distance_lt
  bottleneck_parameters from D5.S1.FixedPoints.CyclicFiniteChains
open private card_at distance_add mem_periodicRanks travel_periodicRanks
  travel_two_rounds two_rounds word_round from D5.S1.FixedPoints.OddCyclicFiniteChains

variable {k : ℕ} [NeZero k]

private def low (h : ℕ) : ℕ := (h + 2) / 2
private def high (h r : ℕ) : ℕ := low h + r - 1
private def pivot (h r : ℕ) : ℕ :=
  if h % 2 = 0 then low h - 1 else high h r + 1

private def pack (h r : ℕ) (early : Bool) (a : ℕ) : ℕ :=
  if early then a else
    if (if h % 2 = 0 then low h else high h r + 1) ≤ a then a - 1 else a

private def unpack (h r : ℕ) (early : Bool) (a : ℕ) : ℕ :=
  if early then min a (h + r) else
    let b := min a (h + r - 1)
    b + (if pivot h r ≤ b then 1 else 0)

private def inward (h r a : ℕ) : ℕ :=
  if a < low h then high h r + (low h - a - (if h % 2 = 0 then 1 else 0))
  else if high h r < a then low h - (a - high h r - h % 2)
  else low h + high h r - a

private def symbol (h r j : ℕ) : ℕ :=
  if j % 2 = 0 then j / 2 else h + r - j / 2

private def core (h r a : ℕ) : Prop := low h ≤ a ∧ a ≤ high h r

private theorem pack_mono (h r : ℕ) (e : Bool) : Monotone (pack h r e) := by
  intro a b hab
  cases e
  · let c := if h % 2 = 0 then low h else high h r + 1
    change (if c ≤ a then a - 1 else a) ≤ (if c ≤ b then b - 1 else b)
    by_cases ha : c ≤ a <;> by_cases hb : c ≤ b <;> simp [ha, hb] <;> omega
  · exact hab

private theorem unpack_mono (h r : ℕ) (e : Bool) : Monotone (unpack h r e) := by
  intro a b hab
  have hmin (s : ℕ) := min_le_min_right s hab
  cases e <;> simp [unpack]
  · split <;> split <;> omega
  · exact Or.inl hab

private theorem inward_anti (h r : ℕ) (_hr : 0 < r) : Antitone (inward h r) := by
  intro a b hab
  unfold inward high
  split <;> split <;> (try split) <;> (try split) <;> omega

private theorem unpack_le (h r a : ℕ) (_hr : 0 < r) (e : Bool) :
    unpack h r e a ≤ h + r := by
  have h₀ := min_le_right a (h + r - 1)
  cases e <;> simp [unpack]
  · split <;> omega

private theorem inward_le (h r a : ℕ) (hr : 0 < r) (ha : a ≤ h + r) :
    inward h r a ≤ h + r := by
  unfold inward high low
  split <;> (try split) <;> omega

private theorem pack_lt (h r a : ℕ) (hr : 0 < r) (ha : a ≤ h + r) (e : Bool) :
    pack h r e a < h + r + (if e then 1 else 0) := by
  cases e
  · by_cases he : h % 2 = 0 <;> simp [pack, he, high, low] <;> split <;> omega
  · simpa [pack] using Nat.lt_succ_of_le ha

private theorem unpack_pack (h r a : ℕ) (hr : 0 < r) (ha : a ≤ h + r) (e : Bool)
    (hp : e = false → a ≠ pivot h r) :
    unpack h r e (pack h r e a) = a := by
  cases e
  · have hcap : pack h r false a ≤ h + r - 1 := by
      have h := pack_lt h r a hr ha false
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h
      omega
    simp only [unpack, Bool.false_eq_true, ↓reduceIte, min_eq_left hcap]
    specialize hp rfl
    by_cases he : h % 2 = 0 <;> simp [pack, pivot, he, high, low] at hp ⊢ <;>
      split <;> (try split) <;> omega
  · simp [pack, unpack, min_eq_left ha]

private theorem core_bounded {h r a : ℕ} (ha : core h r a) : a ≤ h + r := by
  obtain ⟨_, h⟩ := ha
  simp [high, low] at h
  omega

private theorem core_ne_pivot {h r a : ℕ} (ha : core h r a) : a ≠ pivot h r := by
  obtain ⟨hl, hh⟩ := ha
  unfold pivot
  split <;> simp [low] at * <;> omega

private theorem inward_core {h r a : ℕ} (ha : core h r a) :
    inward h r a = low h + high h r - a ∧ core h r (inward h r a) := by
  obtain ⟨hl, hh⟩ := ha
  rw [inward, ite_eq_right (Nat.not_lt.mpr hl), ite_eq_right (Nat.not_lt.mpr hh)]
  exact ⟨rfl, by constructor <;> omega⟩

private theorem symbol_le {h r j : ℕ} (hj : j ≤ h) : symbol h r j ≤ h + r := by
  unfold symbol
  split <;> omega

private theorem symbol_step {h r j : ℕ} (hr : 0 < r) (hj : j < h) :
    inward h r (symbol h r j) = symbol h r (j + 1) := by
  unfold symbol inward high low
  by_cases hp : j % 2 = 0 <;> by_cases hh : h % 2 = 0 <;>
    simp [hp, hh, show (j + 1) % 2 = 0 ↔ j % 2 ≠ 0 by omega] <;>
    (try split) <;> (try split) <;> omega

private theorem symbol_outside {h r j : ℕ} (hr : 0 < r) (hj : j ≤ h) :
    ¬ core h r (symbol h r j) := by
  unfold symbol core high low
  split <;> omega

private theorem symbol_pivot_iff {h r j : ℕ} (hr : 0 < r) (hj : j ≤ h) :
    symbol h r j = pivot h r ↔ j = h := by
  unfold symbol pivot high low
  split <;> split <;> omega

private theorem symbol_injective {h r j l : ℕ} (hr : 0 < r) (hj : j ≤ h) (hl : l ≤ h)
    (he : symbol h r j = symbol h r l) : j = l := by
  unfold symbol at he
  split at he <;> split at he <;> omega

private theorem inward_pivot (h r : ℕ) (hr : 0 < r) :
    core h r (inward h r (pivot h r)) := by
  unfold inward pivot core high low
  by_cases he : h % 2 = 0 <;> simp [he] <;> omega

private theorem unpack_pack_pivot (h r : ℕ) (hr : 0 < r) :
    core h r (unpack h r false (pack h r false (pivot h r))) := by
  unfold unpack pack pivot core high low
  by_cases he : h % 2 = 0 <;> simp [he] <;> (try split) <;> omega


private def early (start : Fin k) (L : ℕ) (i : Fin k) : Bool :=
  decide (distance start i < L)

private def sharpEdge (h r : ℕ) (start : Fin k) (L : ℕ) (i : Fin k) (a : ℕ) : ℕ :=
  let b := unpack h r (early start L i) a
  pack h r (early start L (i + 1)) (if i + 1 = start then inward h r b else b)

private theorem sharp_seam (h r : ℕ) (hr : 0 < r) (start : Fin k) (L : ℕ) :
    SingleSeam (sharpEdge h r start L) (start - 1) := by
  constructor
  · intro a b hab
    simp only [sharpEdge, sub_add_cancel, ite_true]
    exact pack_mono h r _ (inward_anti h r hr (unpack_mono h r _ hab))
  · intro i hi a b hab
    have hn : i + 1 ≠ start := by
      intro he
      exact hi (eq_sub_of_add_eq he)
    simp only [sharpEdge, ite_eq_right hn]
    exact pack_mono h r _ (unpack_mono h r _ hab)

private theorem sharp_bounded (n : Fin k → ℕ) {h r : ℕ} (hr : 0 < r)
    (start : Fin k) (L : ℕ) (hsize : ∀ i, h + r ≤ n i)
    (hgap : ∀ d < L, h + r < n (start + (d : Fin k))) (i : Fin k) (a : ℕ) :
    sharpEdge h r start L i a < n (i + 1) := by
  have hb := unpack_le h r a hr (early start L i)
  have hv : (if i + 1 = start then inward h r (unpack h r (early start L i) a)
      else unpack h r (early start L i) a) ≤ h + r := by
    split
    · exact inward_le h r _ hr hb
    · exact hb
  have hp := pack_lt h r _ hr hv (early start L (i + 1))
  change sharpEdge h r start L i a < _
  apply hp.trans_le
  unfold early
  by_cases he : distance start (i + 1) < L
  · simpa [he, add_distance] using Nat.succ_le_of_lt (hgap _ he)
  · simpa [he] using hsize (i + 1)

private theorem unpack_edge_core {h r : ℕ} (hr : 0 < r) (start : Fin k) (L : ℕ)
    (i : Fin k) (a : ℕ) (ha : core h r (unpack h r (early start L i) a)) :
    core h r (unpack h r (early start L (i + 1)) (sharpEdge h r start L i a)) := by
  unfold sharpEdge
  dsimp only
  split
  · have hc := (inward_core ha).2
    rw [unpack_pack h r _ hr (core_bounded hc) _ (fun _ => core_ne_pivot hc)]
    exact hc
  · rw [unpack_pack h r _ hr (core_bounded ha) _ (fun _ => core_ne_pivot ha)]
    exact ha

private theorem unpack_travel_core {h r : ℕ} (hr : 0 < r) (start : Fin k) (L : ℕ)
    (i : Fin k) (a : ℕ) (ha : core h r (unpack h r (early start L i) a)) (t : ℕ) :
    core h r (unpack h r (early start L (i + (t : Fin k)))
      (travel (sharpEdge h r start L) i a t)) := by
  induction t with
  | zero => simpa [travel] using ha
  | succ t ih =>
    simpa [travel, Nat.cast_succ, ← add_assoc] using unpack_edge_core hr start L _ _ ih

private def packWord {h r : ℕ} (start : Fin k) (L : ℕ)
    (w : Fin k → Fin r) (i : Fin k) : ℕ :=
  pack h r (early start L i) (low h + (w i).val)

private theorem packWord_tick {h r : ℕ} (hr : 0 < r) (start : Fin k) (L : ℕ) :
    Semiconj (packWord (h := h) (r := r) start L)
      (wordTick (start - 1)) (tick (sharpEdge h r start L)) := by
  intro w
  funext i
  let j := i - 1
  have hj : j + 1 = i := sub_add_cancel _ _
  have hc : core h r (low h + (w j).val) := by
    unfold core high
    have := (w j).isLt
    omega
  change pack h r (early start L i) (low h + (wordTick (start - 1) w i).val) =
    sharpEdge h r start L j (pack h r (early start L j) (low h + (w j).val))
  unfold sharpEdge
  dsimp only
  rw [unpack_pack h r _ hr (core_bounded hc) _ (fun _ => core_ne_pivot hc), hj]
  simp only [wordTick, sub_add_cancel, ← show j = i - 1 from rfl]
  by_cases hi : i = start
  · simp only [hi, ite_true, (inward_core hc).1, Fin.val_rev, high]
    have := (w j).isLt
    congr 1
    omega
  · simp [hi]

private theorem sharp_formula {h r : ℕ} (hr : 0 < r) (start : Fin k) {L : ℕ} (hL : L < k)
    (t : ℕ) (ht : t ≤ k * h + L) :
    travel (sharpEdge h r start L) start (pack h r (early start L start) (symbol h r 0)) t =
      pack h r (early start L (start + (t : Fin k))) (symbol h r (t / k)) := by
  have hk := NeZero.pos k
  have hbound (s : ℕ) (hs : s ≤ k * h + L) : s / k ≤ h :=
    Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hk).mpr (by rw [Nat.succ_mul, Nat.mul_comm h k]; omega))
  induction t with
  | zero => simp [travel]
  | succ t ih =>
    have hb := hbound t (by omega)
    have hpivot : early start L (start + (t : Fin k)) = false → symbol h r (t / k) ≠ pivot h r := by
      intro he hp
      have hh := (symbol_pivot_iff hr hb).mp hp
      have hmod := Nat.mod_add_div t k
      rw [hh] at hmod
      have hl : t % k < L := by omega
      have hd : distance start (start + (t : Fin k)) = t % k := by
        simp [distance]
      simp [early, hd, hl] at he
    rw [travel, ih (by omega), sharpEdge, unpack_pack h r _ hr (symbol_le hb) _ hpivot]
    have hcut : start + (t : Fin k) + 1 = start ↔ k ∣ t + 1 := by
      rw [add_assoc, ← Nat.cast_one (R := Fin k), ← Nat.cast_add, add_eq_left,
        Fin.natCast_eq_zero]
    rw [if_congr hcut rfl rfl, Nat.succ_div, Nat.cast_succ, ← add_assoc]
    split
    · rename_i hd
      have hh := hbound (t + 1) ht
      rw [Nat.succ_div, ite_eq_left hd] at hh
      rw [symbol_step hr (by omega)]
    · simp

private theorem early_at (start : Fin k) {L : ℕ} (hL : L < k) (q : ℕ) :
    start + ((k * q + L : ℕ) : Fin k) = start + (L : Fin k) ∧
    early start L (start + (L : Fin k)) = false := by
  constructor
  · simp
  · simp [early, distance, Nat.mod_eq_of_lt hL]

private theorem sharp_before_core {h r : ℕ} (hr : 0 < r) (start : Fin k) {L : ℕ} (hL : L < k)
    {t : ℕ} (ht : t < k * h + L) :
    ¬ core h r (unpack h r (early start L (start + (t : Fin k)))
      (travel (sharpEdge h r start L) start (pack h r (early start L start) (symbol h r 0)) t)) := by
  have hk := NeZero.pos k
  have hb : t / k ≤ h :=
    Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul hk).mpr
      (by rw [Nat.succ_mul, Nat.mul_comm h k]; omega))
  rw [sharp_formula hr start hL _ ht.le, unpack_pack h r _ hr (symbol_le hb)]
  · exact symbol_outside hr hb
  · intro he hp
    have hh := (symbol_pivot_iff hr hb).mp hp
    have hmod := Nat.mod_add_div t k
    rw [hh] at hmod
    have hl : t % k < L := by omega
    simp [early, distance, hl] at he

private theorem sharp_at_core {h r : ℕ} (hr : 0 < r) (start : Fin k) {L : ℕ} (hL : L < k) :
    core h r (unpack h r (early start L (start + ((k * h + L : ℕ) : Fin k)))
      (travel (sharpEdge h r start L) start (pack h r (early start L start) (symbol h r 0)) (k * h + L))) := by
  have hdiv : (k * h + L) / k = h := by
    rw [Nat.mul_add_div (NeZero.pos k), Nat.div_eq_of_lt hL, Nat.add_zero]
  rw [sharp_formula hr start hL _ le_rfl, hdiv, (early_at start hL h).1, (early_at start hL h).2,
    (symbol_pivot_iff hr (le_refl h)).mpr rfl]
  exact unpack_pack_pivot h r hr


private theorem sharp_before_periodic {n : Fin k → ℕ} {h r : ℕ} (hr : 0 < r)
    (start : Fin k) {L : ℕ} (hL : L < k) {t : ℕ} (ht : t < k * h + L) :
    travel (sharpEdge h r start L) start (pack h r (early start L start) (symbol h r 0)) t ∉
      periodicRanks n (sharpEdge h r start L) (start + (t : Fin k)) := by
  let T := k * h + L
  let A := pack h r (early start L start) (symbol h r 0)
  let f := sharpEdge h r start L
  let i := start + (t : Fin k)
  let s := 2 * T * k
  have H : T ≤ t + s := by
    have h := Nat.mul_le_mul_left T (show 1 ≤ 2 * k by have := NeZero.pos k; omega)
    dsimp [s]
    rw [Nat.mul_comm 2 T, Nat.mul_assoc]
    omega
  have hsite : start + ((t + s : ℕ) : Fin k) = i := by simp [i, s, Nat.cast_add]
  intro hper
  have he : travel f start A (t + s) = travel f start A t := by
    dsimp [s]
    rw [travel_rounds, iterate_mul]
    exact (show IsFixedPt ((round f i)^[2]) (travel f start A t) from
      (mem_periodicRanks.mp hper).2).iterate T |>.eq
  have ha := sharp_at_core (h := h) hr start hL
  change core h r (unpack h r (early start L (start + (T : Fin k))) (travel f start A T)) at ha
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le H
  have hc := unpack_travel_core hr start L _ _ ha d
  rw [← travel_add, add_assoc, ← Nat.cast_add, ← hd, hsite, he] at hc
  exact sharp_before_core hr start hL ht hc

private theorem palette_card {n : Fin k → ℕ} {h r : ℕ} (hr : 0 < r)
    (start : Fin k) {L : ℕ} (hL : L < k)
    (hb : ∀ i a, a < n i → sharpEdge h r start L i a < n (i + 1))
    (hmin : n (start + (L : Fin k)) = h + r) :
    (periodicRanks n (sharpEdge h r start L) (start - 1)).card = r := by
  classical
  let i := start + (L : Fin k)
  let f := sharpEdge h r start L
  rw [card_at hb (start - 1) i]
  let P := periodicRanks n f i
  have hbound (a : Fin r) : core h r (low h + a.val) := by
    unfold core high
    have := a.isLt
    omega
  have hlower : r ≤ P.card := by
    let g (a : Fin r) := pack h r (early start L i) (low h + a.val)
    have hper (a : Fin r) : g a ∈ P := by
      let w : Fin k → Fin r := fun _ => a
      have hp : (wordTick (start - 1))^[2 * k] w = w := by
        rw [show 2 * k = k + k by omega, iterate_add_apply, word_round, word_round]
        simp only [Fin.rev_rev]
      have hx := (packWord_tick (h := h) hr start L).iterate_right (2 * k) w
      rw [hp] at hx
      have hvalid : g a < n i := by
        rw [show n i = h + r from hmin]
        change pack h r (early start L i) (low h + a.val) < h + r
        rw [show early start L i = false from (early_at start hL 0).2]
        simpa using pack_lt h r _ hr (core_bounded (hbound a)) false
      have he := congrFun hx.symm i
      rw [two_rounds] at he
      exact mem_periodicRanks.mpr ⟨hvalid, he⟩
    let E : Fin r ↪ P := ⟨fun a => ⟨g a, hper a⟩, by
      intro a b he
      have hh := congrArg (fun x : P => unpack h r (early start L i) x.val) he
      change unpack h r (early start L i) (g a) = unpack h r (early start L i) (g b) at hh
      dsimp [g] at hh
      rw [unpack_pack h r _ hr (core_bounded (hbound a)) _
          (fun _ => core_ne_pivot (hbound a)),
        unpack_pack h r _ hr (core_bounded (hbound b)) _
          (fun _ => core_ne_pivot (hbound b))] at hh
      exact Fin.ext (by omega)⟩
    simpa using Fintype.card_le_of_injective E E.injective
  let bad := (Finset.range (n i)).filter (fun a => a ∉ P)
  have hcount : P.card + bad.card = n i := by
    have he : (Finset.range (n i)).filter (fun a => a ∈ P) = P := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
      exact fun hm => (mem_periodicRanks.mp hm).1
    rw [← he]
    exact (Finset.card_filter_add_card_filter_not (s := Finset.range (n i))
      (fun a => a ∈ P )).trans (Finset.card_range _)
  let g (q : ℕ) := pack h r false (symbol h r q)
  have hbad : Set.MapsTo g ↑(Finset.range h) ↑bad := by
    intro q hq
    have hh := Finset.mem_range.mp hq
    have hk := NeZero.pos k
    have ht : k * q + L < k * h + L := Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left hh hk) _
    have hdiv : (k * q + L) / k = q := by
      rw [Nat.mul_add_div hk, Nat.div_eq_of_lt hL, Nat.add_zero]
    have hnon := sharp_before_periodic (n := n) hr start hL ht
    rw [sharp_formula hr start hL _ ht.le, hdiv, (early_at start hL q).1,
      (early_at start hL q).2] at hnon
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_range.mpr ?_, hnon⟩
    simpa [g, i, hmin] using pack_lt h r _ hr (symbol_le hh.le) false
  have hinj : Set.InjOn g ↑(Finset.range h) := by
    intro q hq s hs he
    have hh := Finset.mem_range.mp hq
    have hs' := Finset.mem_range.mp hs
    have hg := congrArg (unpack h r false) he
    dsimp [g] at hg
    rw [unpack_pack h r _ hr (symbol_le hh.le) _ (fun _ hp =>
        hh.ne ((symbol_pivot_iff hr hh.le).mp hp)),
      unpack_pack h r _ hr (symbol_le hs'.le) _ (fun _ hp =>
        hs'.ne ((symbol_pivot_iff hr hs'.le).mp hp))] at hg
    exact symbol_injective hr hh.le hs'.le hg
  have hupper := Finset.card_le_card_of_injOn _ hbad hinj
  rw [Finset.card_range] at hupper
  change n i = h + r at hmin
  change P.card = r
  omega


/-- The least size and the longest first - hit distance give an attained
first - periodic time for every feasible size of the periodic alphabet. -/
theorem synchronous_sharpness (n : Fin k → ℕ) :
    ∃ (m L : ℕ) (start : Fin k),
      (∀ i, m ≤ n i) ∧
      (∀ i, ∃ j, n j = m ∧ distance i j ≤ L) ∧
      L < k ∧ (∀ d < L, m < n (start + (d : Fin k))) ∧
      n (start + (L : Fin k)) = m ∧
      ∀ r : ℕ, 0 < r → r ≤ m →
        ∃ (f : Fin k → ℕ → ℕ) (x : Fin k → ℕ),
          SingleSeam f (start - 1) ∧
          (∀ i a, a < n i → f i a < n (i + 1)) ∧ Valid n x ∧
          (periodicRanks n f (start - 1)).card = r ∧
          (tick f)^[k * (m - r) + L] x ∈ periodicPts (tick f) ∧
          ∀ t < k * (m - r) + L, (tick f)^[t] x ∉ periodicPts (tick f) := by
  obtain ⟨m, L, start, hsize, hnear, hL, hgap, hmin⟩ := bottleneck_parameters n
  refine ⟨m, L, start, hsize, hnear, hL, hgap, hmin, ?_⟩
  intro r hr hrm
  let h := m - r
  have hm : h + r = m := Nat.sub_add_cancel hrm
  let f := sharpEdge h r start L
  let x (i : Fin k) := pack h r (early start L i) (symbol h r 0)
  have hf := sharp_seam h r hr start L
  have hb₀ := sharp_bounded (h := h) n hr start L (by simpa only [hm] using hsize)
    (by simpa only [hm] using hgap)
  have hb : ∀ i a, a < n i → f i a < n (i + 1) := fun i a _ => hb₀ i a
  have hx : Valid n x := by
    intro i
    have he := pack_lt h r _ hr (symbol_le (Nat.zero_le h) (r := r)) (early start L i)
    have hc : h + r + (if early start L i then 1 else 0) ≤ n i := by
      unfold early
      by_cases hi : distance start i < L
      · simpa [hi, hm, add_distance] using Nat.succ_le_of_lt (hgap _ hi)
      · simpa [hi, hm] using hsize i
    exact he.trans_le hc
  have hc := palette_card hr start hL hb (hmin.trans hm.symm)
  refine ⟨f, x, hf, hb, hx, hc, ?_, ?_⟩
  · have ha := OddCyclicFiniteChains.synchronous_acceptance n f (start - 1) hf hb m L hnear x hx
    change (periodicRanks n f (start - 1)).card = r at hc
    rwa [hc] at ha
  · intro t ht hp
    have hv : Valid n ((tick f)^[t] x) := by
      intro i
      let j := i - (t : Fin k)
      have hi : j + (t : Fin k) = i := sub_add_cancel _ _
      rw [← hi, iterate_tick_travel]
      exact travel_valid n f hb j (x j) (hx j) t
    have hper := periodic_iff_two_rounds n f (start - 1) hf _ hv
    have hmem := hper.2.mp (hper.1.mp hp) (start + (t : Fin k))
    rw [iterate_tick_travel] at hmem
    exact sharp_before_periodic hr start hL ht hmem

end D5.S1.FixedPoints.OddCyclicFiniteChainsSharpness
