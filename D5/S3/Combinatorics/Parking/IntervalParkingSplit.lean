/- GID: D5/S3/Combinatorics/Parking/IntervalParkingSplit
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Parking/IntervalParkingSplit
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A finite cardinality bijection computes all bounded parking counts by the final car. -/
import D5.S3.Combinatorics.Parking.IntervalParkingRun
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.List.FinRange
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Algebra.BigOperators.Fin

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Parking.IntervalParkingAdjacentCutoffs

open scoped BigOperators


/-- A true bit takes the next left entry and a false bit takes the next right entry.
An incompatible selection stops at the first missing entry. -/
private def mergeMask {α : Type*} : List Bool → List α → List α → List α
  | true :: m, x :: l, r => x :: mergeMask m l r
  | false :: m, l, x :: r => x :: mergeMask m l r
  | _, _, _ => []

/-- The valid masks for lists of lengths `a` and `b`. -/
private def FixedMask (a b : Nat) := {m : List Bool // m.length = a + b ∧ m.count true = a}

private theorem count_true_map {α : Type*} (p : α → Bool) (w : List α) :
    (w.map p).count true = (w.filter p).length := by
  rw [List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
  simp [Function.comp_def]

private theorem count_true_add_count_false (m : List Bool) :
    m.count true + m.count false = m.length := by
  induction m with
  | nil => simp
  | cons bit m ih => cases bit <;> simp <;> omega

private theorem FixedMask.count_false {a b : Nat} (m : FixedMask a b) : m.val.count false = b := by
  have h := count_true_add_count_false m.val
  rw [m.prop.1, m.prop.2] at h
  omega

private theorem Weave.length_eq {α : Type*} {l r w : List α} (h : Weave l r w) :
    w.length = l.length + r.length := by
  induction h <;> simp_all <;> omega

private theorem Weave.symm {α : Type*} {l r w : List α} (h : Weave l r w) : Weave r l w := by
  induction h with
  | nil => exact .nil
  | left _ ih => exact .right ih
  | right _ ih => exact .left ih

/-- A filter accepting the left entries and rejecting the right entries extracts the left list
in its original order, including repetitions. -/
private theorem Weave.filter_eq_left {α : Type*} {l r w : List α} (h : Weave l r w) (p : α → Bool)
    (hl : ∀ x ∈ l, p x = true) (hr : ∀ x ∈ r, p x = false) : w.filter p = l := by
  induction h with
  | nil => rfl
  | @left x l r w _ ih =>
      rw [List.filter_cons, hl x (by simp), ite_eq_left rfl,
        ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)) hr]
  | @right x l r w _ ih =>
      rw [List.filter_cons, hr x (by simp), ite_eq_right Bool.false_ne_true,
        ih hl (fun y hy => hr y (List.mem_cons_of_mem _ hy))]

private theorem Weave.filter_eq_right {α : Type*} {l r w : List α} (h : Weave l r w) (p : α → Bool)
    (hl : ∀ x ∈ l, p x = false) (hr : ∀ x ∈ r, p x = true) : w.filter p = r :=
  h.symm.filter_eq_left p hr hl

/-- Replaying the bits read from a weave reconstructs it exactly. -/
private theorem Weave.mergeMask_map {α : Type*} {l r w : List α} (h : Weave l r w) (p : α → Bool)
    (hl : ∀ x ∈ l, p x = true) (hr : ∀ x ∈ r, p x = false) :
    mergeMask (w.map p) l r = w := by
  induction h with
  | nil => rfl
  | @left x l r w _ ih =>
      rw [List.map_cons, hl x (by simp), mergeMask,
        ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)) hr]
  | @right x l r w _ ih =>
      rw [List.map_cons, hr x (by simp), mergeMask,
        ih hl (fun y hy => hr y (List.mem_cons_of_mem _ hy))]

/-- A mask with one bit per entry produces a weave, and a separating predicate reads back
the original mask. -/
private theorem mergeMask_spec {α : Type*} {l r : List α} (m : FixedMask l.length r.length)
    (p : α → Bool) (hl : ∀ x ∈ l, p x = true) (hr : ∀ x ∈ r, p x = false) :
    Weave l r (mergeMask m.val l r) ∧ (mergeMask m.val l r).map p = m.val := by
  obtain ⟨bits, hlen, hweight⟩ := m
  induction bits generalizing l r with
  | nil =>
      change 0 = l.length + r.length at hlen
      have el : l = [] := List.length_eq_zero_iff.mp (by omega)
      have er : r = [] := List.length_eq_zero_iff.mp (by omega)
      subst l
      subst r
      exact ⟨.nil, rfl⟩
  | cons bit bits ih =>
      cases bit with
      | false =>
          have hfalse := count_true_add_count_false (false :: bits)
          rw [hlen, hweight] at hfalse
          cases r with
          | nil => simp at hfalse
          | cons x r =>
              simp only [List.count_cons_of_ne Bool.false_ne_true, List.length_cons] at hweight hlen
              obtain ⟨weave, map_eq⟩ := ih hl
                (fun y hy => hr y (List.mem_cons_of_mem _ hy)) (by omega) hweight
              exact ⟨.right weave,
                by simp only [mergeMask, List.map_cons, hr x (by simp), map_eq]⟩
      | true =>
          cases l with
          | nil => simp at hweight
          | cons x l =>
              simp only [List.count_cons_self, List.length_cons, Nat.add_right_cancel_iff] at hweight hlen
              obtain ⟨weave, map_eq⟩ := ih
                (fun y hy => hl y (List.mem_cons_of_mem _ hy)) hr (by omega) hweight
              exact ⟨.left weave,
                by simp only [mergeMask, List.map_cons, hl x (by simp), map_eq]⟩

/-- Extract both strict sides of the vacancy using exactly the filters in the parking lane. -/
private theorem Weave.filters_at_cut {l r w : List Nat} (h : Weave l r w) (cut : Nat)
    (hl : ∀ x ∈ l, x < cut) (hr : ∀ x ∈ r, cut < x) :
    w.filter (· < cut) = l ∧ w.filter (cut < ·) = r := by
  exact ⟨h.filter_eq_left (fun x => decide (x < cut))
      (fun x hx => decide_eq_true (hl x hx))
      (fun x hx => decide_eq_false (not_lt_of_gt (hr x hx))),
    h.filter_eq_right (fun x => decide (cut < x))
      (fun x hx => decide_eq_false (not_lt_of_gt (hl x hx)))
      (fun x hx => decide_eq_true (hr x hx))⟩

/-- A list avoiding the cutoff is a weave of its two filtered sides. -/
private theorem weave_filters_at_cut (cut : Nat) (w : List Nat) (avoids : cut ∉ w) :
    Weave (w.filter (· < cut)) (w.filter (cut < ·)) w := by
  induction w with
  | nil => exact .nil
  | cons x w ih =>
      have hne : cut ≠ x := fun heq => avoids (List.mem_cons.mpr (.inl heq))
      have tail := ih (fun hmem => avoids (List.mem_cons_of_mem _ hmem))
      by_cases hx : x < cut
      · have hr : ¬ cut < x := not_lt_of_gt hx
        simpa only [List.filter_cons, decide_eq_true_eq, hx, hr, ite_true, ite_false] using
          Weave.left (a := x) tail
      · have hr : cut < x := by omega
        simpa only [List.filter_cons, decide_eq_true_eq, hx, hr, ite_true, ite_false] using
          Weave.right (a := x) tail

private def maskBit {a b : Nat} (m : FixedMask a b) (i : Fin (a + b)) : Bool :=
  m.val[i.val]'(by rw [m.prop.1]; exact i.isLt)

private theorem ofFn_maskBit {a b : Nat} (m : FixedMask a b) :
    List.ofFn (maskBit m) = m.val := by
  apply List.ext_getElem (by simp [m.prop.1])
  intro i hi hi'
  simp [maskBit]

private theorem count_true_ofFn {n : Nat} (f : Fin n → Bool) :
    (List.ofFn f).count true = (Finset.univ.filter (fun i => f i = true)).card := by
  rw [List.ofFn_eq_map, List.count_eq_countP, List.countP_map]
  simpa [Function.comp_def] using
    ((List.nodup_finRange n).card_eq_countP (P := fun i => f i = true)).symm

/-- A mask corresponds to the set of its true positions. The inverse reads subset membership
in increasing position order. -/
private def maskPowersetCardEquiv (a b : Nat) :
    FixedMask a b ≃ ↥((Finset.univ : Finset (Fin (a + b))).powersetCard a) where
  toFun m := ⟨Finset.univ.filter (fun i => maskBit m i = true),
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
      rw [← count_true_ofFn, ofFn_maskBit]
      exact m.prop.2⟩⟩
  invFun s := ⟨List.ofFn (fun i => decide (i ∈ s.val)), List.length_ofFn, by
    rw [count_true_ofFn]
    have hs : Finset.univ.filter (fun i => decide (i ∈ s.val) = true) = s.val := by
      ext i
      simp
    rw [hs]
    exact (Finset.mem_powersetCard.mp s.prop).2⟩
  left_inv m := by
    apply Subtype.ext
    change List.ofFn (fun i => decide (i ∈ Finset.univ.filter (fun j => maskBit m j = true))) =
      m.val
    simpa using ofFn_maskBit m
  right_inv s := by
    apply Subtype.ext
    change Finset.univ.filter
      (fun i => maskBit ⟨List.ofFn (fun j => decide (j ∈ s.val)), _⟩ i = true) = s.val
    ext i
    simp [maskBit]

instance (a b : Nat) : Fintype (FixedMask a b) :=
  Fintype.ofEquiv _ (maskPowersetCardEquiv a b).symm

private theorem card_fixedMask (a b : Nat) : Fintype.card (FixedMask a b) = (a + b).choose a := by
  rw [Fintype.card_congr (maskPowersetCardEquiv a b), Fintype.card_coe,
    Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]



open D5.S0.Certificates.Combinatorics.UnitIntervalParkingFoata
  (parkStep parkFrom spots spots_length)


private theorem left_word (limit : Nat) (prefs : List Nat) (p : Nat)
    (h : IntervalParking limit (prefs ++ [p])) :
    let cut := parkStep (spots prefs).reverse p
    ∃ left : IntervalWord (cut - 1) limit, left.val = prefs.filter (· < cut) := by
  let cut := parkStep (spots prefs).reverse p
  let left := prefs.filter (· < cut)
  have lands : parkStep (spots prefs).reverse p = cut := rfl
  have lengths := last_car_filter_lengths rfl h.1 lands
  have occ := last_car_prefix_occupancy rfl h.1 lands
  have avoid : cut ∉ spots prefs := fun hn => (occ.2 _ |>.1 hn).2.2 rfl
  obtain ⟨sp, _⟩ := split_run cut [] prefs (by simp) avoid
  change (spots prefs).filter (· < cut) = spots left at sp
  have allPairs := (last_car_filter_pairs lands).1
  refine ⟨⟨left, lengths.1, ⟨⟨?_, ?_⟩, ?_⟩⟩, rfl⟩
  · intro v hv
    have hm := List.mem_filter.mp hv
    have hp := h.1.1 v (List.mem_append_left _ hm.1)
    have below : v < cut := of_decide_eq_true hm.2
    exact ⟨hp.1, by rw [lengths.1]; omega⟩
  · intro s hs
    have hm := List.mem_filter.mp (sp.symm ▸ hs)
    have inside := (occ.2 s).mp hm.1
    have below : s < cut := of_decide_eq_true hm.2
    exact ⟨inside.1, by rw [lengths.1]; omega⟩
  · intro pair hp
    have hit := List.mem_filter.mp (allPairs.symm ▸ hp)
    exact h.2 _ (List.mem_of_mem_dropLast hit.1)

private theorem right_word (limit : Nat) (prefs : List Nat) (p : Nat)
    (h : IntervalParking limit (prefs ++ [p])) :
    let cut := parkStep (spots prefs).reverse p
    ∃ right : IntervalWord (prefs.length + 1 - cut) limit,
      right.val = (prefs.filter (cut < ·)).map (· - cut) := by
  let cut := parkStep (spots prefs).reverse p
  let raw := prefs.filter (cut < ·)
  let right := raw.map (· - cut)
  have lands : parkStep (spots prefs).reverse p = cut := rfl
  have lengths := last_car_filter_lengths rfl h.1 lands
  have occ := last_car_prefix_occupancy rfl h.1 lands
  have avoid : cut ∉ spots prefs := fun hn => (occ.2 _ |>.1 hn).2.2 rfl
  obtain ⟨_, sp⟩ := split_run cut [] prefs (by simp) avoid
  change (spots prefs).filter (cut < ·) = spots raw at sp
  have undo : right.map (· + cut) = raw := by
    dsimp [right]
    rw [List.map_map]
    calc
      _ = raw.map id := by
        apply List.map_congr_left
        intro v hv
        have hv' : cut < v := of_decide_eq_true (List.mem_filter.mp hv).2
        simp [Nat.sub_add_cancel (Nat.le_of_lt hv')]
      _ = raw := List.map_id _
  have shift : (spots right).map (· + cut) = spots raw := by
    have e := translate_run [] right cut
    simpa only [List.map_nil, spots, undo] using e.symm
  have rightlen : right.length = prefs.length + 1 - cut := by
    simpa only [right, List.length_map] using lengths.2
  have pairs := (last_car_filter_pairs lands).2
  refine ⟨⟨right,rightlen,⟨⟨?_, ?_⟩, ?_⟩⟩,rfl⟩
  · intro v hv
    have mapped : v + cut ∈ raw := undo ▸ List.mem_map_of_mem (f := (· + cut)) hv
    obtain ⟨pv, above⟩ := List.mem_filter.mp mapped
    have above' : cut < v + cut := of_decide_eq_true above
    have global := (h.1.1 _ (List.mem_append_left _ pv)).2
    simp only [List.length_append, List.length_singleton] at global
    rw [rightlen]
    omega
  · intro s hs
    have mapped : s + cut ∈ spots raw := shift ▸ List.mem_map_of_mem (f := (· + cut)) hs
    obtain ⟨hit, above⟩ := List.mem_filter.mp (sp.symm ▸ mapped)
    have above' : cut < s + cut := of_decide_eq_true above
    have global := ((occ.2 _).mp hit).2.1
    rw [rightlen]
    omega
  · intro pair hp
    have mapped := List.mem_map_of_mem (f := fun pq : Nat × Nat => (pq.1 + cut, pq.2 + cut)) hp
    rw [← translate_pairs, undo, ← pairs] at mapped
    have hd := h.2 _ (List.mem_of_mem_dropLast (List.mem_filter.mp mapped).1)
    dsimp at hd
    omega


open D5.S0.Certificates.Combinatorics.UnitIntervalParkingFoata
  (parkStep parkFrom spots spots_length)


private theorem Weave.mem_iff {α : Type*} {l r w : List α} (h : Weave l r w) (x : α) :
    x ∈ w ↔ x ∈ l ∨ x ∈ r := by
  induction h with
  | nil => simp
  | left h ih => simp only [List.mem_cons, ih, or_assoc]
  | right h ih => simp only [List.mem_cons, ih]; tauto

private theorem join_words {a b limit : Nat} (left : IntervalWord a limit)
    (right : IntervalWord b limit) {prefs : List Nat}
    (h : Weave left.val (right.val.map (· + (a + 1))) prefs)
    (p : Nat) (hp : 1 ≤ p ∧ p ≤ a + 1 ∧ a + 1 ≤ p + limit) :
    IntervalParking limit (prefs ++ [p]) ∧
      (prefs ++ [p]).length = a + b + 1 ∧
      parkStep (spots prefs).reverse p = a + 1 := by
  let cut := a + 1
  let raw := right.val.map (· + cut)
  have hLen : prefs.length = a + b := by
    simpa only [List.length_map, left.property.1, right.property.1] using h.length_eq
  have leftPref : ∀ v ∈ left.val, v < cut := by
    intro v hv
    have hb := (left.property.2.1.1 v hv).2
    rw [left.property.1] at hb
    omega
  have rightPref : ∀ v ∈ raw, cut < v := by
    intro v hv
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hv
    have positive := (right.property.2.1.1 q hq).1
    omega
  have shift : spots raw = (spots right.val).map (· + cut) := by
    simpa only [List.map_nil, spots] using translate_run [] right.val cut
  have leftSpot : ∀ q ∈ spots left.val, 1 ≤ q ∧ q ≤ a := by
    intro q hq
    simpa only [left.property.1] using left.property.2.1.2 q hq
  have rightSpot : ∀ q ∈ spots raw, cut < q ∧ q ≤ cut + b := by
    intro q hq
    rw [shift] at hq
    obtain ⟨r,br,rfl⟩ := List.mem_map.mp hq
    have hr := right.property.2.1.2 r br
    rw [right.property.1] at hr
    omega
  have ran := weave_run cut h [] (by simp) leftPref rightPref
    (fun q hq => by have hb := (leftSpot q hq).2; omega)
    (fun q hq => (rightSpot q hq).1)
  change Weave (spots left.val) (spots raw) (spots prefs) at ran
  have avoid : cut ∉ spots prefs := by
    intro hit
    rcases (ran.mem_iff _).mp hit with hl | hr
    · have := (leftSpot cut hl).2
      omega
    · exact (Nat.lt_irrefl cut) (rightSpot cut hr).1
  have fill := assignments_fill (spots_length left.val |>.trans left.property.1)
    (nodup_assignments [] left.val).1 leftSpot
  have land : parkStep (spots prefs).reverse p = cut := by
    apply ((last_preference (spots prefs).reverse p cut limit) (by simpa using avoid) ?_).mpr hp |>.2.1
    intro s hs hcut
    have mem : s ∈ (spots left.val).toFinset := by
      rw [fill, Finset.mem_Icc]
      exact ⟨hs,by omega⟩
    exact List.mem_reverse.mpr ((ran.mem_iff _).mpr (Or.inl (List.mem_toFinset.mp mem)))
  have ap : spots (prefs ++ [p]) = spots prefs ++ [cut] := by
    simpa only [land] using (last_car_vacancy prefs p).2
  have lengths : (prefs ++ [p]).length = a + b + 1 := by simp [hLen]
  refine ⟨⟨⟨?_,?_⟩,?_⟩, lengths, land⟩
  · intro v hv
    rw [lengths]
    rcases List.mem_append.mp hv with hv | hp'
    · rcases (h.mem_iff _).mp hv with lv | rv
      · have pr := left.property.2.1.1 _ lv
        rw [left.property.1] at pr
        omega
      · obtain ⟨q,qr,rfl⟩ := List.mem_map.mp rv
        have pr := right.property.2.1.1 _ qr
        rw [right.property.1] at pr
        omega
    · have e := List.mem_singleton.mp hp'
      omega
  · intro q hq
    rw [ap] at hq
    rw [lengths]
    rcases List.mem_append.mp hq with hq | eq
    · rcases (ran.mem_iff _).mp hq with lv | rv
      · have := leftSpot q lv
        omega
      · have := rightSpot q rv
        omega
    · have := List.mem_singleton.mp eq
      omega
  · intro pair hpair
    rw [ap, List.zip_append (spots_length prefs).symm] at hpair
    rcases List.mem_append.mp hpair with hpair | last
    · have avoidsPref : cut ∉ prefs := by
        intro hit
        rcases (h.mem_iff _).mp hit with lp | rp
        · exact Nat.lt_irrefl cut (leftPref cut lp)
        · exact Nat.lt_irrefl cut (rightPref cut rp)
      have hMem : pair.1 ∈ prefs := (List.of_mem_zip hpair).1
      have prefNot : pair.1 ≠ cut := fun e => avoidsPref (e ▸ hMem)
      obtain ⟨lp, rp⟩ := pairs_split_run cut [] prefs (by simp) avoid
      obtain ⟨lf, rf⟩ := h.filters_at_cut cut leftPref rightPref
      change (prefs.zip (spots prefs)).filter (fun pq => pq.1 < cut) =
        (prefs.filter (· < cut)).zip (spots (prefs.filter (· < cut))) at lp
      change (prefs.zip (spots prefs)).filter (fun pq => cut < pq.1) =
        (prefs.filter (cut < ·)).zip (spots (prefs.filter (cut < ·))) at rp
      rw [lf] at lp
      rw [rf] at rp
      by_cases isLeft : pair.1 < cut
      · have m : pair ∈ (prefs.zip (spots prefs)).filter (fun pq => pq.1 < cut) :=
          List.mem_filter.mpr ⟨hpair, decide_eq_true isLeft⟩
        rw [lp] at m
        exact left.property.2.2 _ m
      · have above : cut < pair.1 := by omega
        have m : pair ∈ (prefs.zip (spots prefs)).filter (fun pq => cut < pq.1) :=
          List.mem_filter.mpr ⟨hpair, decide_eq_true above⟩
        rw [rp, translate_pairs] at m
        obtain ⟨q,hq,rfl⟩ := List.mem_map.mp m
        have hb := right.property.2.2 _ hq
        dsimp
        omega
    · have e : pair = (p, cut) := List.mem_singleton.mp last
      subst pair
      exact hp.2.2


open D5.S0.Certificates.Combinatorics.UnitIntervalParkingFoata
  (parkStep parkStep_of_not_mem parkFrom spots)


private def SplitData (n limit : Nat) :=
  Σ a : Fin (n + 1), IntervalWord a.val limit ×
    IntervalWord (n - a.val) limit × FixedMask a.val (n - a.val) ×
    {p : Nat // 1 ≤ p ∧ p ≤ a.val + 1 ∧ a.val + 1 ≤ p + limit}

private theorem weaveAt {a b limit : Nat}
    (left : IntervalWord a limit) (right : IntervalWord b limit) (mask : FixedMask a b) :
    let cut := a + 1
    let raw := right.val.map (· + cut)
    Weave left.val raw (mergeMask mask.val left.val raw) ∧
      (mergeMask mask.val left.val raw).map (fun x => decide (x < cut)) = mask.val := by
  intro cut raw
  let typedMask : FixedMask left.val.length raw.length :=
    ⟨mask.val, by simpa [left.property.1, right.property.1, raw] using mask.property.1,
      by simpa [left.property.1] using mask.property.2⟩
  apply mergeMask_spec typedMask
  · intro s hs
    apply decide_eq_true
    have b := (left.property.2.1.1 s hs).2
    rw [left.property.1] at b
    omega
  · intro s hs
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hs
    apply decide_eq_false
    omega

private noncomputable def glue {n limit : Nat} (data : SplitData n limit) : IntervalWord (n + 1) limit :=
  let a := data.1.val
  let left := data.2.1
  let right := data.2.2.1
  let mask := data.2.2.2.1
  let last := data.2.2.2.2
  let joined := mergeMask mask.val left.val (right.val.map (· + (a + 1)))
  let law := join_words left right (weaveAt left right mask).1 last.val last.property
  ⟨joined ++ [last.val], by
    have ha : a ≤ n := Nat.le_of_lt_succ data.1.isLt
    exact law.2.1.trans (by omega), law.1⟩

private theorem boundLeft {a limit : Nat} (word : IntervalWord a limit) :
    ∀ q ∈ word.val, q < a + 1 := by
  intro q h
  have b := (word.property.2.1.1 q h).2
  rw [word.property.1] at b
  omega

private theorem boundRight {b limit : Nat} (cut : Nat) (word : IntervalWord b limit) :
    ∀ q ∈ word.val.map (· + cut), cut < q := by
  intro q h
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp h
  have positive := (word.property.2.1.1 p hp).1
  omega

private theorem glue_injective (n limit : Nat) : Function.Injective (@glue n limit) := by
  rintro ⟨a,left,right,mask,last⟩ ⟨a',left',right',mask',last'⟩ equal
  let pref := mergeMask mask.val left.val (right.val.map (· + (a.val+1)))
  let pref' := mergeMask mask'.val left'.val (right'.val.map (· + (a'.val+1)))
  have listEq : pref ++ [last.val] = pref' ++ [last'.val] :=
    congrArg Subtype.val equal
  have pp : pref = pref' := by
    simpa only [List.dropLast_concat] using congrArg List.dropLast listEq
  have pl : last.val = last'.val := by
    simpa using congrArg (fun w : List Nat => w.getLastD 0) listEq
  have va := (join_words left right (weaveAt left right mask).1 last.val last.property).2.2
  have vb := (join_words left' right' (weaveAt left' right' mask').1 last'.val last'.property).2.2
  change parkStep (spots pref).reverse last.val = a.val + 1 at va
  change parkStep (spots pref').reverse last'.val = a'.val + 1 at vb
  have ae : a = a' := Fin.ext (by rw [pp, pl, vb] at va; omega)
  subst a'
  have ⟨vl, vr⟩ := (weaveAt left right mask).1.filters_at_cut _
    (boundLeft left) (boundRight _ right)
  have ⟨vl', vr'⟩ := (weaveAt left' right' mask').1.filters_at_cut _
    (boundLeft left') (boundRight _ right')
  change pref.filter (· < a.val+1) = left.val at vl
  change pref'.filter (· < a.val+1) = left'.val at vl'
  change pref.filter (a.val+1 < ·) = right.val.map (· + (a.val+1)) at vr
  change pref'.filter (a.val+1 < ·) = right'.val.map (· + (a.val+1)) at vr'
  have leq : left = left' := Subtype.ext (vl.symm.trans (pp ▸ vl'))
  have req : right = right' := by
    apply Subtype.ext
    have mapInj : Function.Injective (List.map (fun x : Nat => x + (a.val+1))) :=
      List.map_injective_iff.mpr (fun _ _ e => Nat.add_right_cancel e)
    exact mapInj (vr.symm.trans (pp ▸ vr'))
  have maskEq : mask = mask' := by
    apply Subtype.ext
    have hm := (weaveAt left right mask).2
    have hm' := (weaveAt left' right' mask').2
    change pref.map (fun x => decide (x < a.val+1)) = mask.val at hm
    change pref'.map (fun x => decide (x < a.val+1)) = mask'.val at hm'
    exact hm.symm.trans (pp ▸ hm')
  have lastEq : last = last' := Subtype.ext pl
  subst leq req maskEq lastEq
  rfl

private theorem cut_pref_avoided (occupied prefs : List Nat) (cut : Nat)
    (fresh : cut ∉ occupied) (avoided : cut ∉ parkFrom occupied prefs) : cut ∉ prefs := by
  induction prefs generalizing occupied with
  | nil => simp
  | cons p ps ih =>
      let q := parkStep occupied p
      change cut ∉ q :: parkFrom (q :: occupied) ps at avoided
      have hq : cut ≠ q := fun h => avoided (List.mem_cons.mpr (.inl h))
      have hp : cut ≠ p := by
        intro e
        subst p
        exact hq ((parkStep_of_not_mem occupied cut fresh).symm)
      have hv : cut ∉ q :: occupied := by simp [hq, fresh]
      intro hit
      rcases List.mem_cons.mp hit with eq | tail
      · exact hp eq
      · exact ih (q :: occupied) hv
          (fun hit => avoided (List.mem_cons_of_mem _ hit)) tail

private theorem glue_surjective (n limit : Nat) : Function.Surjective (@glue n limit) := by
  intro word
  have nonempty : word.val ≠ [] := by
    intro eq
    have hl := word.property.1
    simp [eq] at hl
  let pref := word.val.dropLast
  let last := word.val.getLast nonempty
  have append : pref ++ [last] = word.val := by
    exact List.dropLast_concat_getLast nonempty
  have len : pref.length = n := by
    have q := congrArg List.length append
    rw [List.length_append, List.length_singleton, word.property.1] at q
    omega
  have good : IntervalParking limit (pref ++ [last]) := append.symm ▸ word.property.2
  let cut := parkStep (spots pref).reverse last
  have lands : parkStep (spots pref).reverse last = cut := rfl
  obtain ⟨left, leq⟩ := left_word limit pref last good
  obtain ⟨right, req⟩ := right_word limit pref last good
  have near := last_car_prefix_occupancy len good.1 lands
  let a : Fin (n + 1) := ⟨cut - 1, by have := near.1; omega⟩
  have cutEq : a.val + 1 = cut := by have := near.1.1; change cut - 1 + 1 = cut; omega
  have bEq : pref.length + 1 - cut = n - a.val := by rw [len, ← cutEq]; omega
  let right' : IntervalWord (n - a.val) limit := ⟨right.val,bEq ▸ right.property.1,right.property.2⟩
  let raw := pref.filter (cut < ·)
  have unshift : right'.val.map (· + (a.val+1)) = raw := by
    change right.val.map (· + (a.val+1)) = raw
    rw [req, cutEq, List.map_map]
    calc
      _ = raw.map id := by
        apply List.map_congr_left
        intro x hx
        exact Nat.sub_add_cancel (Nat.le_of_lt (of_decide_eq_true (List.mem_filter.mp hx).2))
      _ = raw := List.map_id _
  have avoided : cut ∉ spots pref := fun hit => ((near.2 cut).mp hit).2.2 rfl
  have prefAvoid : cut ∉ pref := cut_pref_avoided [] pref cut (by simp) avoided
  have weave := weave_filters_at_cut cut pref prefAvoid
  let mask : FixedMask a.val (n - a.val) := by
    refine ⟨pref.map (fun x => decide (x < cut)), ?_, ?_⟩
    · rw [List.length_map, len, Nat.add_sub_of_le (Nat.le_of_lt_succ a.isLt)]
    · exact (count_true_map (fun x => decide (x < cut)) pref).trans
        ((congrArg List.length leq.symm).trans left.property.1)
  have lastBound := (split_fixed limit pref last good).1
  let selected : {p : Nat // 1 ≤ p ∧ p ≤ a.val + 1 ∧ a.val + 1 ≤ p + limit} :=
    ⟨last, by simpa only [cutEq] using lastBound⟩
  refine ⟨⟨a,left,right',mask,selected⟩, Subtype.ext ?_⟩
  change mergeMask mask.val left.val (right'.val.map (· + (a.val+1))) ++ [last] = word.val
  rw [unshift, leq, ← append]
  congr 1
  apply weave.mergeMask_map (fun x => decide (x < cut))
  · exact fun x hx => (List.mem_filter.mp hx).2
  · intro x hx
    exact decide_eq_false (by
      have h : cut < x := of_decide_eq_true (List.mem_filter.mp hx).2
      omega)

private noncomputable def lastCarEquiv (n limit : Nat) : IntervalWord (n+1) limit ≃ SplitData n limit :=
  (Equiv.ofBijective glue ⟨glue_injective n limit, glue_surjective n limit⟩).symm


def lastCar (j : ℕ) (count : ℕ → ℕ) : Prop :=
  count 0 = 1 ∧ ∀ n, count (n + 1) =
    ∑ ab ∈ Finset.antidiagonal n,
      n.choose ab.1 * min (ab.1 + 1) (j + 1) * count ab.1 * count ab.2

noncomputable def count (limit n : Nat) : Nat := Fintype.card (IntervalWord n limit)

private def emptyWord (limit : Nat) : IntervalWord 0 limit :=
  ⟨[], by simp, by
    simp [IntervalParking,
      D5.S0.Certificates.Combinatorics.UnitIntervalParkingFoata.IsParkingFunction,
      D5.S0.Certificates.Combinatorics.UnitIntervalParkingFoata.spots,
      D5.S0.Certificates.Combinatorics.UnitIntervalParkingFoata.parkFrom]⟩

private theorem count_zero (limit : Nat) : count limit 0 = 1 := by
  classical
  let eq : IntervalWord 0 limit ≃ Unit :=
    { toFun := fun _ => ()
      invFun := fun _ => emptyWord limit
      left_inv := fun w => Subtype.ext ((List.length_eq_zero_iff.mp w.property.1).symm)
      right_inv := fun u => by cases u; rfl }
  exact (Fintype.card_congr eq).trans Fintype.card_unit

private noncomputable instance splitFintype (n limit : Nat) : Fintype (SplitData n limit) := by
  unfold SplitData
  infer_instance

theorem actual_last_car (limit : Nat) : lastCar limit (count limit) := by
  classical
  constructor
  · exact count_zero limit
  · intro n
    unfold count
    rw [Fintype.card_congr (lastCarEquiv n limit)]
    change Fintype.card (Σ a : Fin (n + 1), IntervalWord a.val limit ×
      IntervalWord (n - a.val) limit × FixedMask a.val (n - a.val) ×
      {p : Nat // 1 ≤ p ∧ p ≤ a.val + 1 ∧ a.val + 1 ≤ p + limit}) = _
    rw [Fintype.card_sigma]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro a _
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
      card_fixedMask, card_last_preference, Nat.add_sub_of_le (Nat.le_of_lt_succ a.isLt)]
    dsimp only
    ac_rfl

end D5.S3.Combinatorics.Parking.IntervalParkingAdjacentCutoffs
