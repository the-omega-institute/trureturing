/- GID: D5/S3/Combinatorics/GilLopezWeiner/DeletionBridge
   generality: I
   mirror-B: none(waiver:covered-by-gil-lopez-weiner-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Avoidance is invariant under retaining the marked slots. -/

import D5.S3.Combinatorics.GilLopezWeiner.Normalization
import Mathlib.Data.List.Forall2

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace GilLopezWeiner

open MarkedSuffix

private def Aligned (cut : ℕ) (u v : List ℕ) : Prop :=
  ∃ ps : List (ℕ × ℕ), ps.map Prod.fst = u ∧ ps.map Prod.snd = v ∧
    (∀ p ∈ ps, (p.1 < cut ∧ p.2 = p.1) ∨ (cut ≤ p.1 ∧ cut ≤ p.2)) ∧
    (∀ p ∈ ps, ∀ q ∈ ps, p.1 < q.1 ↔ p.2 < q.2)

private theorem Aligned.avoid {cut : ℕ} {u v : List ℕ} (h : Aligned cut u v) :
    (¬ Has1324 u) ↔ (¬ Has1324 v) := by
  obtain ⟨ps, rfl, rfl, _, hord⟩ := h
  classical
  let g (x : ℕ) := if h : ∃ p ∈ ps, p.1 = x then (Classical.choose h).2 else 0
  have hg (p : ℕ × ℕ) (hp : p ∈ ps) : g p.1 = p.2 := by
    have hex : ∃ q ∈ ps, q.1 = p.1 := ⟨p,hp,rfl⟩
    obtain ⟨hq, heq⟩ := Classical.choose_spec hex
    have h₁ := hord p hp (Classical.choose hex) hq
    have h₂ := hord (Classical.choose hex) hq p hp
    rw [heq] at h₁ h₂
    simp only [g, dite_eq_left hex]
    omega
  have he : (ps.map Prod.fst).map g = ps.map Prod.snd := by
    rw [List.map_map]
    exact List.map_congr_left hg
  rw [← he, has1324_map_iff]
  intro x hx y hy
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hx
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hy
  rw [hg p hp, hg q hq, hord p hp q hq]

private theorem Aligned.append {cut : ℕ} {u v up vp : List ℕ}
    (hu : Aligned cut u v) (hp : Aligned cut up vp)
    (h₁ : ∀ x ∈ u, ∀ y ∈ up, cut ≤ x → cut ≤ y → y < x)
    (h₂ : ∀ x ∈ v, ∀ y ∈ vp, cut ≤ x → cut ≤ y → y < x) :
    Aligned cut (u ++ up) (v ++ vp) := by
  obtain ⟨l,rfl,rfl,hl,hlo⟩ := hu
  obtain ⟨r,rfl,rfl,hr,hro⟩ := hp
  refine ⟨l ++ r, List.map_append, List.map_append, ?_, ?_⟩
  · intro p hm
    exact (List.mem_append.mp hm).elim (hl p) (hr p)
  · have hcross (p : ℕ × ℕ) (hp : p ∈ l) (q : ℕ × ℕ) (hq : q ∈ r) :
        (p.1 < q.1 ↔ p.2 < q.2) ∧ (q.1 < p.1 ↔ q.2 < p.2) := by
      rcases hl p hp with hp' | hp' <;> rcases hr q hq with hq' | hq'
      · rw [hp'.2, hq'.2]
        simp
      · exact ⟨⟨fun _ => by omega, fun _ => by omega⟩, ⟨fun h => by omega, fun h => by omega⟩⟩
      · exact ⟨⟨fun h => by omega, fun h => by omega⟩, ⟨fun _ => by omega, fun _ => by omega⟩⟩
      · have hleft := h₁ p.1 (List.mem_map_of_mem hp) q.1 (List.mem_map_of_mem hq) hp'.1 hq'.1
        have hright := h₂ p.2 (List.mem_map_of_mem hp) q.2 (List.mem_map_of_mem hq) hp'.2 hq'.2
        omega
    intro p hp q hq
    rcases List.mem_append.mp hp with hp | hp <;> rcases List.mem_append.mp hq with hq | hq
    · exact hlo p hp q hq
    · exact (hcross p hp q hq).1
    · exact (hcross q hq p hp).2
    · exact hro p hp q hq

private theorem Aligned.low {cut : ℕ} {w : List ℕ} (hw : ∀ x ∈ w, x < cut) :
    Aligned cut w w := by
  refine ⟨w.map (fun x => (x,x)), ?_, ?_, ?_, ?_⟩
  · simp [List.map_map, Function.comp_def]
  · simp [List.map_map, Function.comp_def]
  · intro p hp
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
    exact Or.inl ⟨hw x hx,rfl⟩
  · intro p hp q hq
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hp
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hq
    rfl

private def moveOld (cut l r x : ℕ) : ℕ :=
  if x < cut then x else r - 1 + (x - (l - 1))

private theorem NormalizedSlot.aligned_at {cut l r : ℕ} (s : NormalizedSlot cut)
    (hcl : cut ≤ l) (hcr : cut ≤ r) (hlo : 1 ≤ l) (hro : 1 ≤ r)
    : Aligned cut (render (s.blockAt l)) (render (s.blockAt r)) := by
  let g := moveOld cut l r
  have hbase (x : ℕ) (hx : x ∈ s.primitive.suffix) : 1 ≤ x := by
    have hmem : x ∈ s.primitive.word := by simp [Frame.word, hx]
    obtain ⟨i,_,h⟩ := List.mem_range'.mp (s.validPrimitive.1.2.1.mem_iff.mp hmem)
    rw [s.normalized] at h
    omega
  have htrans (x : ℕ) (hx : x ∈ s.primitive.suffix) :
      g (l - 1 + x) = r - 1 + x := by
    have hx' := hbase x hx
    have hgt : ¬ (l - 1 + x < cut) := by omega
    simp [g, moveOld, hgt]
  let b := s.blockAt l
  have he : (render b).map g = render (s.blockAt r) := by
    have hwords := s.validWords
    let u := s.words
    let v := s.primitive.suffix
    have hu : ∀ w ∈ u, ∀ x ∈ w, x < cut := hwords
    have hv : ∀ x ∈ v, g (l - 1 + x) = r - 1 + x := htrans
    change (render (u.zip (v.map (l - 1 + ·)))).map g =
      render (u.zip (v.map (r - 1 + ·)))
    clear_value u v
    induction u generalizing v with
    | nil => rfl
    | cons w ws ih =>
      cases v with
      | nil => rfl
      | cons x xs =>
        have hw : w.map g = w := by
          conv_rhs => rw [← List.map_id w]
          apply List.map_congr_left
          intro y hy
          simp [g, moveOld, hu w (by simp) y hy]
        simp only [List.map_cons, List.zip_cons_cons, render, List.flatMap_cons,
          List.map_append, List.map_cons, List.map_nil]
        rw [hw, hv x (by simp)]
        rw [show (List.flatMap (fun p => p.1 ++ [p.2]) (ws.zip (xs.map (l - 1 + ·)))).map g =
          (List.flatMap (fun p => p.1 ++ [p.2]) (ws.zip (xs.map (r - 1 + ·)))) from
          ih xs (fun w hw => hu w (by simp [hw])) (fun x hx => hv x (by simp [hx]))]
  have hlarge (x : ℕ) (hx : x ∈ render b) (h : cut ≤ x) :
      ∃ y, y ∈ s.primitive.suffix ∧ x = l - 1 + y := by
    obtain ⟨p,hp,rfl⟩ := render_high_entry (s.block_valid hcl hlo) hx h
    have hh : p.2 ∈ (s.frameAt l).suffix := by
      rw [← (s.block_projections (lo := l)).2]
      exact List.mem_map_of_mem hp
    obtain ⟨y,hy,he⟩ := List.mem_map.mp hh
    exact ⟨y,hy,he.symm⟩
  refine ⟨(render b).map (fun x => (x,g x)), ?_, ?_, ?_, ?_⟩
  · simp [List.map_map, Function.comp_def, b]
  · simpa [List.map_map, Function.comp_def] using he
  · intro p hp
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
    by_cases h : x < cut
    · exact Or.inl ⟨h, by simp [g, moveOld, h]⟩
    · obtain ⟨y,hy,rfl⟩ := hlarge x hx (by omega)
      have hy' := hbase y hy
      change (_ ∧ _) ∨ cut ≤ l - 1 + y ∧ cut ≤ g (l - 1 + y)
      rw [htrans y hy]
      exact Or.inr ⟨by omega,by omega⟩
  · intro p hp q hq
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hq
    change x < y ↔ g x < g y
    by_cases hxl : x < cut <;> by_cases hyl : y < cut
    · simp [g, moveOld, hxl, hyl]
    · obtain ⟨t,ht,rfl⟩ := hlarge y hy (by omega)
      rw [htrans t ht, show g x = x by simp [g, moveOld, hxl]]
      have := hbase t ht
      omega
    · obtain ⟨t,ht,rfl⟩ := hlarge x hx (by omega)
      rw [htrans t ht, show g y = y by simp [g, moveOld, hyl]]
      have := hbase t ht
      omega
    · obtain ⟨u,hu,rfl⟩ := hlarge x hx (by omega)
      obtain ⟨v,hv,rfl⟩ := hlarge y hy (by omega)
      rw [htrans u hu, htrans v hv]
      omega

private def BlockMatch (cut : ℕ) (b c : Block) : Prop :=
  Valid cut b ∧ Valid cut c ∧ Aligned cut (render b) (render c)

private theorem aligned_word {cut : ℕ} {bs cs : List Block}
    (h : List.Forall₂ (BlockMatch cut) bs cs) (hb : bs.Pairwise Desc) (hc : cs.Pairwise Desc) :
    Aligned cut (word bs) (word cs) := by
  induction h with
  | nil => exact Aligned.low (w := []) (by simp)
  | @cons b c bs cs hbc htail ih =>
    rw [List.pairwise_cons] at hb hc
    apply hbc.2.2.append (ih hb.2 hc.2)
    · intro x hx y hy hcutx hcuty
      obtain ⟨p,hp,rfl⟩ := render_high_entry hbc.1 hx hcutx
      have hvalid : ∀ t ∈ bs, Valid cut t := by
        exact ((List.forall₂_and_left bs cs).mp
          (htail.imp (fun _ _ hm => ⟨hm.1, hm⟩))).1
      obtain ⟨t,ht,q,hq,rfl⟩ := word_high_entry hvalid hy hcuty
      exact hb.1 t ht p hp q hq
    · intro x hx y hy hcutx hcuty
      obtain ⟨p,hp,rfl⟩ := render_high_entry hbc.2.1 hx hcutx
      have hvalid : ∀ t ∈ cs, Valid cut t := by
        exact ((List.forall₂_and_left cs bs).mp
          (htail.flip.imp (fun _ _ hm => ⟨hm.2.1, hm⟩))).1
      obtain ⟨t,ht,q,hq,rfl⟩ := word_high_entry hvalid hy hcuty
      exact hc.1 t ht p hp q hq

def retainMarked {cut : ℕ} (ss : List (NormalizedSlot cut)) : List (NormalizedSlot cut) :=
  ss.filter NormalizedSlot.isMarked

private theorem match_retained {cut l r : ℕ} (ha : 1 ≤ cut) (hl : cut ≤ l) (hr : cut ≤ r)
    (ss : List (NormalizedSlot cut)) :
    List.Forall₂ (BlockMatch cut) ((slotsBlocks l ss).filter marked)
      (slotsBlocks r (retainMarked ss)) := by
  induction ss generalizing l r with
  | nil => exact .nil
  | cons s ss ih =>
    have hol : 1 ≤ l := by omega
    have hor : 1 ≤ r := by omega
    by_cases hm : s.isMarked = true
    · have hm' : s.isMarked := hm
      simp only [slotsBlocks, List.filter_append, List.filter_cons, s.marked_block, hm,
        ite_true, List.filter_nil, retainMarked]
      change List.Forall₂ (BlockMatch cut)
        ((slotsBlocks (l + s.span) ss).filter marked ++ [s.blockAt l])
        (slotsBlocks (r + s.span) (retainMarked ss) ++ [s.blockAt r])
      exact List.rel_append (ih (by omega) (by omega))
        (.cons ⟨s.block_valid hl hol, s.block_valid hr hor, s.aligned_at hl hr hol hor⟩ .nil)
    · have hm' : s.isMarked = false := Bool.eq_false_of_not_eq_true hm
      simpa only [slotsBlocks, List.filter_append, List.filter_cons, s.marked_block,
        hm', Bool.false_eq_true, ite_false, List.filter_nil, List.append_nil, retainMarked]
        using ih (l := l + s.span) (r := r) (by omega) hr

private theorem blocks_desc {cut lo : ℕ} (hl : 1 ≤ lo) (ss : List (NormalizedSlot cut)) :
    (slotsBlocks lo ss).Pairwise Desc := by
  have hd := suffix_blocks_decreasing (slotsFactors_valid hl ss)
  rw [← slots_alignment ss, List.pairwise_map] at hd
  apply hd.imp
  intro b c h p hp q hq
  exact h p.2 (List.mem_map_of_mem hp) q.2 (List.mem_map_of_mem hq)

theorem retained_avoid_suffix {cut : ℕ} (ha : 1 ≤ cut) (ss : List (NormalizedSlot cut))
    (trail : List ℕ) (ht : ∀ x ∈ trail, x < cut) :
    (¬ Has1324 (word ((slotsBlocks cut ss).filter marked) ++ trail)) ↔
      (¬ Has1324 (word (slotsBlocks cut (retainMarked ss)) ++ trail)) := by
  have h := aligned_word (match_retained ha le_rfl le_rfl ss)
    ((blocks_desc ha ss).filter marked) (blocks_desc ha (retainMarked ss))
  exact (h.append (Aligned.low ht) (by intro x hx y hy hcx hcy; have := ht y hy; omega)
    (by intro x hx y hy hcx hcy; have := ht y hy; omega)).avoid

private theorem filter_all_marked {cut lo : ℕ} (ss : List (NormalizedSlot cut))
    (hm : ∀ s ∈ ss, s.isMarked = true) :
    (slotsBlocks lo ss).filter marked = slotsBlocks lo ss := by
  induction ss generalizing lo with
  | nil => rfl
  | cons s ss ih =>
    have hs := hm s (by simp)
    simp [slotsBlocks, s.marked_block, hs, ih (fun t ht => hm t (List.mem_cons_of_mem _ ht))]

/-- Deleting unmarked slots and recomposing with consecutive labels preserves 1324
avoidance, including a core with zero retained slots. -/
theorem slotsWord_avoid_retain {cut : ℕ} (ha : 1 ≤ cut) (ss : List (NormalizedSlot cut))
    (trail : List ℕ) (ht : ∀ x ∈ trail, x < cut) :
    (¬ Has1324 (slotsWord ss trail)) ↔ (¬ Has1324 (slotsWord (retainMarked ss) trail)) := by
  by_cases hss : ss = []
  · simp [hss, retainMarked]
  let hd := slotsDecoration ha ss hss trail ht
  have hb : hd.blocks = slotsBlocks cut ss := rfl
  have ht' : hd.trail = trail := rfl
  have hf := hd.avoid_iff_marked
  rw [hb, ht'] at hf
  rw [hf, retained_avoid_suffix ha ss trail ht]
  cases he : retainMarked ss with
  | nil =>
    have hm := match_retained ha le_rfl le_rfl ss
    rw [he] at hm
    have hempty : ((slotsBlocks cut ss).filter marked) = [] := List.forall₂_nil_right_iff.mp hm
    have hg := hd.avoid_iff_singleton (by rw [hb]; exact hempty)
    rw [ht'] at hg
    simpa only [slotsWord, slotsBlocks, hempty, word, List.flatMap_nil, List.nil_append] using hf.symm.trans hg
  | cons s tail =>
    let dr := slotsDecoration ha (s :: tail) (by simp) trail ht
    have hh := dr.avoid_iff_marked
    rw [show dr.blocks = slotsBlocks cut (s :: tail) from rfl,
      show dr.trail = trail from rfl] at hh
    have hm : ∀ t ∈ s :: tail, t.isMarked = true := by
      intro t ht'
      rw [← he] at ht'
      exact (List.mem_filter.mp ht').2
    rw [filter_all_marked (s :: tail) hm] at hh
    exact hh.symm


end GilLopezWeiner
