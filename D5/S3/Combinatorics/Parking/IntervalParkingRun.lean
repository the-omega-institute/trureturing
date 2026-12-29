/- GID: D5/S3/Combinatorics/Parking/IntervalParkingRun
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Parking/IntervalParkingRun
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The actual bounded parking process splits at the last car's vacancy. -/
import D5.S3.Combinatorics.Parking.StirlingLuckyCount
import Mathlib.Order.Interval.Finset.Nat

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Parking.IntervalParkingAdjacentCutoffs

open D5.S3.Combinatorics.StirlingLuckyDisplacementSpectrum (firstFree parkAux spots)

abbrev parkStep (occupied : List Nat) (p : Nat) : Nat := firstFree occupied p

abbrev parkFrom (occupied prefs : List Nat) : List Nat := parkAux prefs occupied

private theorem le_parkStep (occupied : List Nat) (p : Nat) : p ≤ parkStep occupied p :=
  (D5.S3.Combinatorics.Parking.StirlingLuckyCount.ParkingPrefix.firstFree_spec occupied p).1

private theorem parkStep_spec (occupied : List Nat) (p : Nat) :
    parkStep occupied p ∉ occupied ∧
      ∀ s, p ≤ s → s < parkStep occupied p → s ∈ occupied :=
  (D5.S3.Combinatorics.Parking.StirlingLuckyCount.ParkingPrefix.firstFree_spec occupied p).2

theorem parkStep_of_not_mem (occupied : List Nat) (p : Nat) (h : p ∉ occupied) :
    parkStep occupied p = p := by
  apply le_antisymm _ (le_parkStep occupied p)
  by_contra! later
  exact h ((parkStep_spec occupied p).2 p le_rfl later)

theorem spots_length (prefs : List Nat) : (spots prefs).length = prefs.length :=
  D5.S3.Combinatorics.Parking.StirlingLuckyCount.parkAux_length prefs []


private theorem parkStep_eq_of_interval {occupied : List Nat} {p q : Nat}
    (lower : p ≤ q) (vacant : q ∉ occupied)
    (skipped : ∀ x, p ≤ x → x < q → x ∈ occupied) :
    parkStep occupied p = q := by
  obtain ⟨fresh, before⟩ := parkStep_spec occupied p
  have pref := le_parkStep occupied p
  rcases lt_trichotomy (parkStep occupied p) q with early | same | late
  · exact (fresh (skipped _ pref early)).elim
  · exact same
  · exact (vacant (before _ lower late)).elim

private theorem park_left_of_vacancy (occupied : List Nat) (p cut : Nat)
    (vacant : cut ∉ occupied) (left : p < cut) :
    parkStep occupied p = parkStep (occupied.filter (· < cut)) p ∧
      parkStep occupied p ≤ cut := by
  have lower := le_parkStep occupied p
  have spec := parkStep_spec occupied p
  have bound : parkStep occupied p ≤ cut := by
    by_contra! late
    exact vacant (spec.2 _ (by omega) late)
  refine ⟨(parkStep_eq_of_interval lower ?_ ?_).symm, bound⟩
  · intro h
    exact spec.1 (List.mem_filter.mp h).1
  · intro q hp hq
    exact List.mem_filter.mpr ⟨spec.2 q hp hq, by simpa using (show q < cut by omega)⟩

private theorem park_right_of_vacancy (occupied : List Nat) (p cut : Nat)
    (right : cut < p) :
    parkStep occupied p = parkStep (occupied.filter (cut < ·)) p := by
  have lower := le_parkStep occupied p
  have spec := parkStep_spec occupied p
  refine (parkStep_eq_of_interval lower ?_ ?_).symm
  · intro h
    exact spec.1 (List.mem_filter.mp h).1
  · intro q hp hq
    exact List.mem_filter.mpr ⟨spec.2 q hp hq, by simpa using (show cut < q by omega)⟩

private theorem park_shift (occupied : List Nat) (p offset : Nat) :
    parkStep (occupied.map (· + offset)) (p + offset) = parkStep occupied p + offset := by
  have spec := parkStep_spec occupied p
  have lower := le_parkStep occupied p
  apply parkStep_eq_of_interval (by omega)
  · intro h
    obtain ⟨x, hx, hs⟩ := List.mem_map.mp h
    exact spec.1 (by rwa [show x = parkStep occupied p by omega] at hx)
  · intro q hp hq
    exact List.mem_map.mpr ⟨q - offset, spec.2 _ (by omega) (by omega), by omega⟩



/-- A vacancy never reached in the original run splits both the preferences and
their assignments, with the original arrival order on each side. -/
theorem split_run (cut : Nat) (occupied prefs : List Nat)
    (fresh : cut ∉ occupied) (avoided : cut ∉ parkFrom occupied prefs) :
    (parkFrom occupied prefs).filter (· < cut) =
      parkFrom (occupied.filter (· < cut)) (prefs.filter (· < cut)) ∧
    (parkFrom occupied prefs).filter (cut < ·) =
      parkFrom (occupied.filter (cut < ·)) (prefs.filter (cut < ·)) := by
  induction prefs generalizing occupied with
  | nil => simp [parkFrom, parkAux]
  | cons p ps ih =>
      let q := parkStep occupied p
      change cut ∉ q :: parkFrom (q :: occupied) ps at avoided
      have qne : cut ≠ q := fun h => avoided (List.mem_cons.mpr (Or.inl h))
      have qfresh : cut ∉ q :: occupied := by simp [qne, fresh]
      have tail : cut ∉ parkFrom (q :: occupied) ps :=
        fun hit => avoided (List.mem_cons_of_mem _ hit)
      obtain ⟨hl, hr⟩ := ih (q :: occupied) qfresh tail
      change (q :: parkFrom (q :: occupied) ps).filter (· < cut) =
        parkFrom (occupied.filter (· < cut)) ((p :: ps).filter (· < cut)) ∧
        (q :: parkFrom (q :: occupied) ps).filter (cut < ·) =
        parkFrom (occupied.filter (cut < ·)) ((p :: ps).filter (cut < ·))
      by_cases left : p < cut
      · obtain ⟨hstep, hbound⟩ := park_left_of_vacancy occupied p cut fresh left
        change q = _ at hstep
        change q ≤ cut at hbound
        have qleft : q < cut := by omega
        have qr : ¬ cut < q := by omega
        have pr : ¬ cut < p := by omega
        simp only [List.filter_cons, decide_eq_true_eq, qleft, qr, left, pr,
          ite_true, ite_false, parkFrom, parkAux] at hl hr ⊢
        rw [← (show q = firstFree _ p from hstep)]
        exact ⟨congrArg (List.cons q) hl, hr⟩
      · have greater : cut < p := by
          by_contra! hp
          have ep : p = cut := by omega
          have hq : p ≤ q := le_parkStep occupied p
          have hq' : cut < q := by omega
          exact fresh ((parkStep_spec occupied p).2 _ (by omega) hq')
        have qgreater : cut < q := greater.trans_le (le_parkStep occupied p)
        have nql : ¬ q < cut := by omega
        have hstep : q = parkStep (occupied.filter (cut < ·)) p :=
          park_right_of_vacancy occupied p cut greater
        simp only [List.filter_cons, decide_eq_true_eq, nql, left, qgreater, greater,
          ite_true, ite_false, parkFrom, parkAux] at hl hr ⊢
        rw [← (show q = firstFree _ p from hstep)]
        exact ⟨hl, congrArg (List.cons q) hr⟩

theorem translate_run (occupied prefs : List Nat) (offset : Nat) :
    parkFrom (occupied.map (· + offset)) (prefs.map (· + offset)) =
      (parkFrom occupied prefs).map (· + offset) := by
  induction prefs generalizing occupied with
  | nil => rfl
  | cons p ps ih =>
      simp only [List.map_cons, parkFrom, parkAux, park_shift]
      exact congrArg (List.cons (parkStep occupied p + offset)) (ih (parkStep occupied p :: occupied))



private theorem append_last (occupied prefs : List Nat) (p : Nat) :
    parkFrom occupied (prefs ++ [p]) =
      parkFrom occupied prefs ++ [parkStep ((parkFrom occupied prefs).reverse ++ occupied) p] := by
  induction prefs generalizing occupied with
  | nil => simp [parkFrom, parkAux]
  | cons x xs ih =>
      simp only [List.cons_append, parkFrom, parkAux, ih, List.reverse_cons, List.append_assoc,
        List.nil_append]

theorem nodup_assignments (occupied prefs : List Nat) :
    (parkFrom occupied prefs).Nodup ∧
      ∀ s, s ∈ parkFrom occupied prefs → s ∉ occupied := by
  induction prefs generalizing occupied with
  | nil => simp [parkFrom, parkAux]
  | cons p ps ih =>
      let q := parkStep occupied p
      have fresh : q ∉ occupied := (parkStep_spec occupied p).1
      obtain ⟨nodup, disjoint⟩ := ih (q :: occupied)
      change (q :: parkFrom (q :: occupied) ps).Nodup ∧
        ∀ s, s ∈ q :: parkFrom (q :: occupied) ps → s ∉ occupied
      refine ⟨List.nodup_cons.mpr ⟨fun hit => disjoint q hit (by simp), nodup⟩, ?_⟩
      intro s h
      rcases List.mem_cons.mp h with rfl | tail
      · exact fresh
      · exact fun mem => disjoint s tail (List.mem_cons_of_mem _ mem)

theorem last_preference (occupied : List Nat) (p cut limit : Nat)
    (vacant : cut ∉ occupied) (filled : ∀ s, 1 ≤ s → s < cut → s ∈ occupied) :
    (1 ≤ p ∧ parkStep occupied p = cut ∧ parkStep occupied p ≤ p + limit) ↔
      1 ≤ p ∧ p ≤ cut ∧ cut ≤ p + limit := by
  constructor
  · rintro ⟨positive, landing, bounded⟩
    exact ⟨positive, landing ▸ le_parkStep occupied p, landing ▸ bounded⟩
  · rintro ⟨positive, below, bounded⟩
    have first := le_parkStep occupied p
    have spec := parkStep_spec occupied p
    have equal : parkStep occupied p = cut := by
      rcases lt_trichotomy (parkStep occupied p) cut with early | eq | late
      · exact (spec.1 (filled _ (le_trans positive first) early)).elim
      · exact eq
      · exact (vacant (spec.2 _ below late)).elim
    exact ⟨positive, equal, equal.symm ▸ bounded⟩

theorem last_car_vacancy (prefs : List Nat) (p : Nat) :
    let cut := parkStep (spots prefs).reverse p
    cut ∉ spots prefs ∧
    spots (prefs ++ [p]) = spots prefs ++ [cut] := by
  simp only [spots]
  exact ⟨by simpa using (parkStep_spec (parkFrom [] prefs).reverse p).1,
    by simpa using append_last [] prefs p⟩



theorem pairs_split_run (cut : Nat) (occupied prefs : List Nat)
    (fresh : cut ∉ occupied) (avoided : cut ∉ parkFrom occupied prefs) :
    (prefs.zip (parkFrom occupied prefs)).filter (fun pq => pq.1 < cut) =
      (prefs.filter (· < cut)).zip
        (parkFrom (occupied.filter (· < cut)) (prefs.filter (· < cut))) ∧
    (prefs.zip (parkFrom occupied prefs)).filter (fun pq => cut < pq.1) =
      (prefs.filter (cut < ·)).zip
        (parkFrom (occupied.filter (cut < ·)) (prefs.filter (cut < ·))) := by
  induction prefs generalizing occupied with
  | nil => simp [parkFrom, parkAux]
  | cons p ps ih =>
      let q := parkStep occupied p
      change cut ∉ q :: parkFrom (q :: occupied) ps at avoided
      have qne : cut ≠ q := fun h => avoided (List.mem_cons.mpr (Or.inl h))
      have qfresh : cut ∉ q :: occupied := by simp [qne, fresh]
      have tail : cut ∉ parkFrom (q :: occupied) ps :=
        fun hit => avoided (List.mem_cons_of_mem _ hit)
      obtain ⟨hl, hr⟩ := ih (q :: occupied) qfresh tail
      change ((p :: ps).zip (q :: parkFrom (q :: occupied) ps)).filter
            (fun pq => pq.1 < cut) =
          ((p :: ps).filter (· < cut)).zip
            (parkFrom (occupied.filter (· < cut)) ((p :: ps).filter (· < cut))) ∧
        ((p :: ps).zip (q :: parkFrom (q :: occupied) ps)).filter
            (fun pq => cut < pq.1) =
          ((p :: ps).filter (cut < ·)).zip
            (parkFrom (occupied.filter (cut < ·)) ((p :: ps).filter (cut < ·)))
      by_cases left : p < cut
      · obtain ⟨hstep, hbound⟩ := park_left_of_vacancy occupied p cut fresh left
        change q = _ at hstep
        change q ≤ cut at hbound
        have qleft : q < cut := by omega
        have qr : ¬ cut < q := by omega
        have pr : ¬ cut < p := by omega
        simp only [List.zip_cons_cons, List.filter_cons, decide_eq_true_eq, qleft, qr,
          left, pr, ite_true, ite_false, parkFrom, parkAux] at hl hr ⊢
        rw [← (show q = firstFree _ p from hstep)]
        exact ⟨congrArg (List.cons (p, q)) hl, hr⟩
      · have greater : cut < p := by
          by_contra! hp
          have ep : p = cut := by omega
          have hq : p ≤ q := le_parkStep occupied p
          have hq' : cut < q := by omega
          exact fresh ((parkStep_spec occupied p).2 _ (by omega) hq')
        have qgreater : cut < q := greater.trans_le (le_parkStep occupied p)
        have nql : ¬ q < cut := by omega
        have hstep : q = parkStep (occupied.filter (cut < ·)) p :=
          park_right_of_vacancy occupied p cut greater
        simp only [List.zip_cons_cons, List.filter_cons, decide_eq_true_eq, nql, left,
          qgreater, greater, ite_true, ite_false, parkFrom, parkAux] at hl hr ⊢
        rw [← (show q = firstFree _ p from hstep)]
        exact ⟨hl, congrArg (List.cons (p, q)) hr⟩



/-- Interleaving that consumes each list in its own order. -/
inductive Weave {α : Type*} : List α → List α → List α → Prop
  | nil : Weave [] [] []
  | left {a : α} {l r w : List α} : Weave l r w → Weave (a :: l) r (a :: w)
  | right {a : α} {l r w : List α} : Weave l r w → Weave l (a :: r) (a :: w)

theorem weave_run (cut : Nat) {l r w : List Nat} (h : Weave l r w) (occupied : List Nat)
    (fresh : cut ∉ occupied)
    (leftPrefs : ∀ p ∈ l, p < cut)
    (rightPrefs : ∀ p ∈ r, cut < p)
    (leftSpots : ∀ q ∈ parkFrom (occupied.filter (· < cut)) l, q < cut)
    (rightSpots : ∀ q ∈ parkFrom (occupied.filter (cut < ·)) r, cut < q) :
    Weave (parkFrom (occupied.filter (· < cut)) l)
      (parkFrom (occupied.filter (cut < ·)) r) (parkFrom occupied w) := by
  induction h generalizing occupied with
  | nil => exact Weave.nil
  | @left p l r w h ih =>
      let q := parkStep occupied p
      have pleft := leftPrefs p (by simp)
      have step : q = parkStep (occupied.filter (· < cut)) p :=
        (park_left_of_vacancy occupied p cut fresh pleft).1
      have qleft : q < cut := leftSpots q (by simp [parkFrom, parkAux, ← step])
      have nright : ¬ cut < q := by omega
      have qfresh : cut ∉ q :: occupied := by simp [show cut ≠ q by omega, fresh]
      have ll : (q :: occupied).filter (· < cut) =
          q :: occupied.filter (· < cut) := by simp [qleft]
      have rr : (q :: occupied).filter (cut < ·) =
          occupied.filter (cut < ·) := by simp [nright]
      have leftTail : ∀ s ∈ parkFrom ((q :: occupied).filter (· < cut)) l, s < cut := by
        intro s hs
        apply leftSpots s
        simpa [parkFrom, parkAux, ← step] using (Or.inr (show s ∈
          parkFrom (q :: occupied.filter (· < cut)) l by rwa [ll] at hs) :
          s = q ∨ s ∈ parkFrom (q :: occupied.filter (· < cut)) l)
      have rightTail : ∀ s ∈ parkFrom ((q :: occupied).filter (cut < ·)) r, cut < s := by
        rwa [rr]
      have tail := ih (q :: occupied) qfresh
        (fun p hp => leftPrefs p (List.mem_cons_of_mem _ hp)) rightPrefs leftTail rightTail
      simpa only [parkFrom, parkAux, ← step, ll, rr] using Weave.left (a := q) tail
  | @right p l r w h ih =>
      let q := parkStep occupied p
      have pright := rightPrefs p (by simp)
      have step : q = parkStep (occupied.filter (cut < ·)) p :=
        park_right_of_vacancy occupied p cut pright
      have qright : cut < q := rightSpots q (by simp [parkFrom, parkAux, ← step])
      have nleft : ¬ q < cut := by omega
      have qfresh : cut ∉ q :: occupied := by simp [show cut ≠ q by omega, fresh]
      have ll : (q :: occupied).filter (· < cut) =
          occupied.filter (· < cut) := by simp [nleft]
      have rr : (q :: occupied).filter (cut < ·) =
          q :: occupied.filter (cut < ·) := by simp [qright]
      have leftTail : ∀ s ∈ parkFrom ((q :: occupied).filter (· < cut)) l, s < cut := by
        rwa [ll]
      have rightTail : ∀ s ∈ parkFrom ((q :: occupied).filter (cut < ·)) r, cut < s := by
        intro s hs
        apply rightSpots s
        simpa [parkFrom, parkAux, ← step] using (Or.inr (show s ∈
          parkFrom (q :: occupied.filter (cut < ·)) r by rwa [rr] at hs) :
          s = q ∨ s ∈ parkFrom (q :: occupied.filter (cut < ·)) r)
      have tail := ih (q :: occupied) qfresh leftPrefs
        (fun p hp => rightPrefs p (List.mem_cons_of_mem _ hp)) leftTail rightTail
      simpa only [parkFrom, parkAux, ← step, ll, rr] using Weave.right (a := q) tail



def IsParkingFunction (prefs : List Nat) : Prop :=
  (∀ p ∈ prefs, 1 ≤ p ∧ p ≤ prefs.length) ∧
  (∀ q ∈ spots prefs, 1 ≤ q ∧ q ≤ prefs.length)


/-- The admitted parking semantics with every displacement bounded by `limit`. -/
def IntervalParking (limit : Nat) (prefs : List Nat) : Prop :=
  IsParkingFunction prefs ∧ ∀ pq ∈ prefs.zip (spots prefs), pq.2 ≤ pq.1 + limit

/-- Preference vectors label the physical spaces from 1 through `n`. -/
private def preferences {n : Nat} (choices : Fin n → Fin n) : List Nat :=
  List.ofFn (fun i => (choices i).val + 1)

def IntervalWord (n limit : Nat) :=
  {prefs : List Nat // prefs.length = n ∧ IntervalParking limit prefs}

private def choicesOfWord {n limit : Nat} (word : IntervalWord n limit) : Fin n → Fin n :=
  fun i =>
    let hn : i.val < word.val.length := by rw [word.property.1]; exact i.isLt
    let p := word.val[i.val]'hn
    ⟨p - 1, by
      have hp : p ∈ word.val := List.getElem_mem hn
      have bounds := word.property.2.1.1 p hp
      rw [word.property.1] at bounds
      omega⟩

private theorem preferences_of_word {n limit : Nat} (word : IntervalWord n limit) :
    preferences (choicesOfWord word) = word.val := by
  apply List.ext_getElem
  · simp [preferences, word.property.1]
  · intro i h1 h2
    have hp : word.val[i] ∈ word.val := List.getElem_mem h2
    have pos := (word.property.2.1.1 _ hp).1
    simp only [preferences, List.getElem_ofFn]
    change word.val[i] - 1 + 1 = word.val[i]
    omega

noncomputable instance intervalWordFintype (n limit : Nat) :
    Fintype (IntervalWord n limit) := by
  classical
  apply Fintype.ofInjective choicesOfWord
  intro a b hab
  apply Subtype.ext
  simpa [preferences_of_word] using congrArg preferences hab

theorem translate_pairs (prefs : List Nat) (offset : Nat) :
    (prefs.map (· + offset)).zip (spots (prefs.map (· + offset))) =
      (prefs.zip (spots prefs)).map (fun pq => (pq.1 + offset, pq.2 + offset)) := by
  have h := translate_run [] prefs offset
  simp only [List.map_nil] at h
  change _ = (prefs.zip (parkFrom [] prefs)).map _
  rw [show spots (prefs.map (· + offset)) = _ from h, List.zip_map]
  rfl



theorem last_car_preference_bound (limit : Nat) (prefs : List Nat) (p : Nat)
    (h : IntervalParking limit (prefs ++ [p])) :
    let occupied := spots prefs
    let cut := parkStep occupied.reverse p
    1 ≤ p ∧ p ≤ cut ∧ cut ≤ p + limit := by
  intro occupied cut
  obtain ⟨_, vacant⟩ := last_car_vacancy prefs p
  have hp := h.1.1 p (by simp)

  have hpre : prefs.length = (spots prefs).length := by
    exact (spots_length prefs).symm
  have hcut := h.2 (p, cut) (by
    rw [vacant, List.zip_append hpre]
    exact List.mem_append_right _ (by change _ ∈ [(p, cut)]; simp))
  exact ⟨hp.1, le_parkStep _ _, hcut⟩


/-- The original run fills the entire lot. Before the last car parks, the
only vacancy in that lot is its final spot. -/
theorem last_car_prefix_occupancy {n cut p : Nat} {prefs : List Nat}
    (hlen : prefs.length = n) (success : IsParkingFunction (prefs ++ [p]))
    (lands : parkStep (spots prefs).reverse p = cut) :
    (1 ≤ cut ∧ cut ≤ n + 1) ∧
      ∀ s, s ∈ spots prefs ↔ 1 ≤ s ∧ s ≤ n + 1 ∧ s ≠ cut := by
  obtain ⟨vacant, appendSpot⟩ := last_car_vacancy prefs p
  change parkStep (spots prefs).reverse p ∉ spots prefs at vacant
  change spots (prefs ++ [p]) = spots prefs ++ [parkStep (spots prefs).reverse p]
    at appendSpot
  rw [lands] at vacant appendSpot
  have bounded : ∀ s ∈ spots (prefs ++ [p]), 1 ≤ s ∧ s ≤ n + 1 := by
    simpa only [List.length_append, List.length_singleton, hlen] using success.2
  have nodup : (spots (prefs ++ [p])).Nodup := (nodup_assignments [] (prefs ++ [p])).1
  have subset : spots (prefs ++ [p]) ⊆ List.range' 1 (n + 1) := by
    intro s hs
    obtain ⟨positive, bound⟩ := bounded s hs
    exact List.mem_range'_1.mpr ⟨positive, by omega⟩
  have full := (List.subperm_of_subset nodup subset).perm_of_length_le (by
    simp [spots_length, hlen])
  refine ⟨bounded cut (by simp [appendSpot]), ?_⟩
  intro s
  constructor
  · intro hs
    obtain ⟨positive, bound⟩ := bounded s (by simp [appendSpot, hs])
    exact ⟨positive, bound, fun eq => vacant (eq ▸ hs)⟩
  · rintro ⟨positive, bound, ne⟩
    have inRange : s ∈ List.range' 1 (n + 1) :=
      List.mem_range'_1.mpr ⟨positive, by omega⟩
    have hit := full.mem_iff.mpr inRange
    simpa only [appendSpot, List.mem_append, List.mem_singleton, ne, or_false] using hit

/-- The left and right filters of the original prefix have exactly the
capacities of the two sides of the last car's final spot. -/
theorem last_car_filter_lengths {n cut p : Nat} {prefs : List Nat}
    (hlen : prefs.length = n) (success : IsParkingFunction (prefs ++ [p]))
    (lands : parkStep (spots prefs).reverse p = cut) :
    (prefs.filter (· < cut)).length = cut - 1 ∧
      (prefs.filter (cut < ·)).length = n + 1 - cut := by
  obtain ⟨⟨positive, inLot⟩, occupancy⟩ := last_car_prefix_occupancy hlen success lands
  have avoided : cut ∉ spots prefs := fun hit => ((occupancy cut).mp hit).2.2 rfl
  have nodup : (spots prefs).Nodup := (nodup_assignments [] prefs).1
  have leftSpots : ((spots prefs).filter (· < cut)).Perm (List.range' 1 (cut - 1)) := by
    apply (List.perm_ext_iff_of_nodup (nodup.filter _) (List.nodup_range' _)).2
    intro s
    simp only [List.mem_filter, decide_eq_true_eq, occupancy, List.mem_range'_1]
    omega
  have rightSpots :
      ((spots prefs).filter (cut < ·)).Perm (List.range' (cut + 1) (n + 1 - cut)) := by
    apply (List.perm_ext_iff_of_nodup (nodup.filter _) (List.nodup_range' _)).2
    intro s
    simp only [List.mem_filter, decide_eq_true_eq, occupancy, List.mem_range'_1]
    omega
  obtain ⟨leftRun, rightRun⟩ := split_run cut [] prefs (by simp) avoided
  change (spots prefs).filter (· < cut) = spots (prefs.filter (· < cut)) at leftRun
  change (spots prefs).filter (cut < ·) = spots (prefs.filter (cut < ·)) at rightRun
  constructor
  · simpa only [spots_length, List.length_range'] using
      (congrArg List.length leftRun).symm.trans leftSpots.length_eq
  · simpa only [spots_length, List.length_range'] using
      (congrArg List.length rightRun).symm.trans rightSpots.length_eq

/-- Drop the last car from the original preference/assignment pairs. The
two preference filters then give the pairs from the two separate runs. -/
theorem last_car_filter_pairs {cut p : Nat} {prefs : List Nat}
    (lands : parkStep (spots prefs).reverse p = cut) :
    let prefixPairs := ((prefs ++ [p]).zip (spots (prefs ++ [p]))).dropLast
    prefixPairs.filter (fun pq => pq.1 < cut) =
      (prefs.filter (· < cut)).zip (spots (prefs.filter (· < cut))) ∧
    prefixPairs.filter (fun pq => cut < pq.1) =
      (prefs.filter (cut < ·)).zip (spots (prefs.filter (cut < ·))) := by
  obtain ⟨vacant, appendSpot⟩ := last_car_vacancy prefs p
  have avoided : cut ∉ spots prefs := by simpa only [lands] using vacant
  have zipPrefix :
      ((prefs ++ [p]).zip (spots (prefs ++ [p]))).dropLast = prefs.zip (spots prefs) := by
    rw [appendSpot, List.zip_append (spots_length prefs).symm]
    exact List.dropLast_concat
  dsimp only
  rw [zipPrefix]
  exact pairs_split_run cut [] prefs (by simp) avoided


/-- A full list of distinct in-range assignments occupies the entire street. -/
theorem assignments_fill {assignments : List Nat} {n : Nat}
    (hlen : assignments.length = n) (hnodup : assignments.Nodup)
    (hbound : ∀ s ∈ assignments, 1 ≤ s ∧ s ≤ n) :
    assignments.toFinset = Finset.Icc 1 n := by
  apply Finset.eq_of_subset_of_card_le
  · intro s hs
    exact Finset.mem_Icc.mpr (hbound s (List.mem_toFinset.mp hs))
  · rw [List.toFinset_card_of_nodup hnodup, hlen, Nat.card_Icc]
    simp

private theorem mem_lastPreference_interval (cut limit p : Nat) :
    p ∈ Finset.Icc (max 1 (cut - limit)) cut ↔
      1 ≤ p ∧ p ≤ cut ∧ cut ≤ p + limit := by
  simp only [Finset.mem_Icc]
  omega

instance lastPreferenceFintype (cut limit : Nat) :
    Fintype {p : Nat // 1 ≤ p ∧ p ≤ cut ∧ cut ≤ p + limit} :=
  Fintype.subtype _ (mem_lastPreference_interval cut limit)

/-- The number of bounded preferences for a last car landing at `cut`. -/
theorem card_last_preference (cut limit : Nat) :
    Fintype.card {p : Nat // 1 ≤ p ∧ p ≤ cut ∧ cut ≤ p + limit} =
      min cut (limit + 1) := by
  rw [Fintype.card_of_subtype _ (mem_lastPreference_interval cut limit), Nat.card_Icc]
  omega

end D5.S3.Combinatorics.Parking.IntervalParkingAdjacentCutoffs
