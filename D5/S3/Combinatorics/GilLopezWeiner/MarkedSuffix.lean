/- GID: D5/S3/Combinatorics/GilLopezWeiner/MarkedSuffix
   generality: I
   mirror-B: none(waiver:covered-by-gil-lopez-weiner-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Pattern detection after deleting unmarked suffix blocks. -/

import Mathlib.Data.List.Basic
import Lean.Elab.Tactic.Omega

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace MarkedSuffix

def Has1324 (w : List Nat) : Prop :=
  ∃ a b c d : Nat, [a,b,c,d].Sublist w ∧ a < c ∧ c < b ∧ b < d ∧ a < d

def Has213 (w : List Nat) : Prop :=
  ∃ b c d : Nat, [b,c,d].Sublist w ∧ c < b ∧ b < d

abbrev Block := List (List Nat × Nat)

def render (b : Block) : List Nat :=
  b.flatMap fun p => p.1 ++ [p.2]

def marked (b : Block) : Bool :=
  b.any fun p => !p.1.isEmpty

def word (bs : List Block) : List Nat := bs.flatMap render

def Valid (cut : Nat) (b : Block) : Prop :=
  ∀ p ∈ b, cut ≤ p.2 ∧ ∀ x ∈ p.1, x < cut

def oldOnly (cut : Nat) (w : List Nat) : List Nat :=
  w.filter fun x => decide (cut ≤ x)

-- With zero or one low letter, the last three letters of a 1324
-- witness are old and form a 213 witness in the old-only suffix.
theorem third_low {cut : Nat} {w : List Nat} {a b c d : Nat}
    (h : [a,b,c,d].Sublist w) (hcb : c < b) (hbd : b < d)
    (havoid : ¬ Has213 (oldOnly cut w)) : c < cut := by
  by_contra hn
  have hc : cut ≤ c := by omega
  have hb : cut ≤ b := by omega
  have hd : cut ≤ d := by omega
  apply havoid
  refine ⟨b,c,d,?_,hcb,hbd⟩
  have hf := (List.sublist_of_cons_sublist h).filter (fun x => decide (cut ≤ x))
  simpa [oldOnly, hb, hc, hd] using hf

-- Every nonempty rendered prefix ending in an old letter allows a low
-- triple within that prefix to be extended by an old letter.
theorem extend_low_triple {cut a b c : Nat} {u : List Nat}
    (hend : u = [] ∨ ∃ p e, u = p ++ [e] ∧ cut ≤ e)
    (h : [a,b,c].Sublist u)
    (ha : a < cut) (hb : b < cut) (hc : c < cut) :
    ∃ e, cut ≤ e ∧ [a,b,c,e].Sublist u := by
  rcases hend with he | ⟨p,e,rfl,he⟩
  · simp [he] at h
  obtain ⟨xs,ys,eq,hx,hy⟩ := List.sublist_append_iff.mp h
  have hmem : ∀ x ∈ ys, x = e := by
    intro x hx
    simpa using hy.subset hx
  cases ys with
  | nil =>
    simp at eq
    subst xs
    exact ⟨e, he, hx.append (List.Sublist.refl [e])⟩
  | cons y ys =>
    have hm : y ∈ [a,b,c] := by
      rw [eq]
      simp
    have hy := hmem y (by simp)
    simp at hm
    rcases hm with rfl | rfl | rfl <;> omega

theorem delete_middle {cut : Nat} {u v w : List Nat}
    (hhigh : ∀ y ∈ v, cut ≤ y)
    (hbefore : ∀ x ∈ u, cut ≤ x → ∀ y ∈ v, y < x)
    (hafter : ∀ y ∈ v, ∀ z ∈ w, cut ≤ z → z < y)
    (hend : u = [] ∨ ∃ p e, u = p ++ [e] ∧ cut ≤ e)
    (havoid : ¬ Has213 (oldOnly cut (u ++ v ++ w))) :
    Has1324 (u ++ v ++ w) → Has1324 (u ++ w) := by
  rintro ⟨a,b,c,d,h,hab,hcb,hbd,had⟩
  have hc := third_low h hcb hbd havoid
  have ha : a < cut := by omega
  rw [List.append_assoc] at h
  obtain ⟨xs,rest,eq,hx,hr⟩ := List.sublist_append_iff.mp h
  obtain ⟨ys,zs,eq2,hy,hz⟩ := List.sublist_append_iff.mp hr
  have eq3 : [a,b,c,d] = xs ++ ys ++ zs := by
    rw [eq, eq2, List.append_assoc]
  clear h hr eq eq2
  have hyHigh : ∀ y ∈ ys, cut ≤ y := fun y hm => hhigh y (hy.subset hm)
  have hxy : ∀ x ∈ xs, cut ≤ x → ∀ y ∈ ys, y < x :=
    fun x hm hh y hn => hbefore x (hx.subset hm) hh y (hy.subset hn)
  have hyz : ∀ y ∈ ys, ∀ z ∈ zs, cut ≤ z → z < y :=
    fun y hm z hn hh => hafter y (hy.subset hm) z (hz.subset hn) hh
  clear hhigh hbefore hafter havoid
  cases ys with
  | nil =>
    -- No witness letter is deleted. This includes the four-low case.
    refine ⟨a,b,c,d,?_,hab,hcb,hbd,had⟩
    rw [eq3]
    simpa using hx.append hz
  | cons y ys =>
    rcases xs with _ | ⟨x, _ | ⟨x', _ | ⟨x'', _ | ⟨x''', xs⟩⟩⟩⟩
    all_goals simp_all
    · omega
    · -- If the deleted block contains b, it cannot contain the low c.
      -- Then d is old in a later block, contradicting b < d.
      cases ys with
      | nil =>
        have hz' : zs = [c,d] := by simpa using eq3.2.2.symm
        have hh := hyz.1 d (by simp [hz']) (by omega)
        omega
      | cons t ts =>
        have ht : t = c := by simpa using (List.cons.inj eq3.2.2).1.symm
        have htc := hyHigh.2 t (by simp)
        omega
    · omega
    · -- If the deleted block contains d, an old b in the prefix
      -- would contradict b < d. The first three letters are therefore low.
      -- The retained prefix supplies an old final letter.
      have hbLow : x' < cut := by
        by_contra hn
        have hh := hxy.2.1 (by omega)
        omega
      obtain ⟨e,he,hsub⟩ := extend_low_triple hend hx ha hbLow hc
      exact ⟨x,x',x'',e,hsub.trans (List.sublist_append_left u w),
        hab,hcb,by omega,by omega⟩

def Desc (b c : Block) : Prop :=
  ∀ p ∈ b, ∀ q ∈ c, q.2 < p.2

def EndsOld (cut : Nat) (u : List Nat) : Prop :=
  u = [] ∨ ∃ p e, u = p ++ [e] ∧ cut ≤ e

theorem render_high_entry {cut : Nat} {b : Block} (hv : Valid cut b)
    {x : Nat} (hm : x ∈ render b) (hh : cut ≤ x) :
    ∃ p ∈ b, p.2 = x := by
  obtain ⟨p,hp,hm⟩ := List.mem_flatMap.mp hm
  rcases List.mem_append.mp hm with hm | hm
  · have := (hv p hp).2 x hm
    omega
  · exact ⟨p,hp,by simpa [eq_comm] using hm⟩

theorem unmarked_high {cut : Nat} {b : Block} (hv : Valid cut b)
    (hmark : marked b = false) :
    ∀ x ∈ render b, cut ≤ x := by
  intro x hm
  obtain ⟨p,hp,hm⟩ := List.mem_flatMap.mp hm
  rcases List.mem_append.mp hm with hm | hm
  · have hn : marked b = true := by
      apply List.any_eq_true.mpr
      refine ⟨p,hp,?_⟩
      cases hpword : p.1 with
      | nil => simp [hpword] at hm
      | cons y ys => simp
    simp [hn] at hmark
  · simp at hm
    rw [hm]
    exact (hv p hp).1

theorem render_ends_old {cut : Nat} {b : Block} (hv : Valid cut b) :
    EndsOld cut (render b) := by
  induction b with
  | nil => exact Or.inl rfl
  | cons p ps ih =>
    have hv' : Valid cut ps := fun q hq => hv q (by simp [hq])
    rcases ih hv' with he | ⟨v,e,he,hcut⟩
    · exact Or.inr ⟨p.1,p.2,by change (p.1 ++ [p.2]) ++ render ps = _; rw [he, List.append_nil],(hv p (by simp)).1⟩
    · refine Or.inr ⟨p.1 ++ [p.2] ++ v,e,?_,hcut⟩
      change (p.1 ++ [p.2]) ++ render ps = _
      simp only [he, List.append_assoc]

theorem ends_old_append {cut : Nat} {u v : List Nat}
    (hu : EndsOld cut u) (hv : EndsOld cut v) : EndsOld cut (u ++ v) := by
  rcases hv with he | ⟨p,e,he,hcut⟩
  · simpa [he] using hu
  · exact Or.inr ⟨u ++ p,e,by rw [he,List.append_assoc],hcut⟩

theorem Has213.mono {u v : List Nat} (h : Has213 u) (hs : u.Sublist v) :
    Has213 v := by
  obtain ⟨b,c,d,hw,hcb,hbd⟩ := h
  exact ⟨b,c,d,hw.trans hs,hcb,hbd⟩

theorem Has1324.mono {u v : List Nat} (h : Has1324 u) (hs : u.Sublist v) :
    Has1324 v := by
  obtain ⟨a,b,c,d,hw,hab,hcb,hbd,had⟩ := h
  exact ⟨a,b,c,d,hw.trans hs,hab,hcb,hbd,had⟩

theorem oldOnly_mono {cut : Nat} {u v : List Nat} (hs : u.Sublist v) :
    (oldOnly cut u).Sublist (oldOnly cut v) :=
  hs.filter _

theorem word_filter_sublist (bs : List Block) :
    (word (bs.filter marked)).Sublist (word bs) := by
  induction bs with
  | nil => exact List.Sublist.refl []
  | cons b bs ih =>
    cases hm : marked b with
    | false =>
      simp [hm, word]
      exact ih.trans (List.sublist_append_right _ _)
    | true =>
      simp [hm, word]
      exact ih

theorem word_high_entry {cut : Nat} {bs : List Block}
    (hv : ∀ b ∈ bs, Valid cut b) {x : Nat}
    (hm : x ∈ word bs) (hh : cut ≤ x) :
    ∃ b ∈ bs, ∃ p ∈ b, p.2 = x := by
  obtain ⟨b,hb,hm⟩ := List.mem_flatMap.mp hm
  obtain ⟨p,hp,he⟩ := render_high_entry (hv b hb) hm hh
  exact ⟨b,hb,p,hp,he⟩

theorem filter_preserves_pattern (cut : Nat) (bs : List Block) (trail : List Nat)
    (htrail : ∀ x ∈ trail, x < cut)
    (hv : ∀ b ∈ bs, Valid cut b)
    (hd : bs.Pairwise Desc)
    (pre : List Nat)
    (hpre : ∀ x ∈ pre, cut ≤ x → ∀ b ∈ bs, ∀ p ∈ b, p.2 < x)
    (hend : EndsOld cut pre)
    (ha : ¬ Has213 (oldOnly cut (pre ++ word bs ++ trail))) :
    Has1324 (pre ++ word bs ++ trail) →
      Has1324 (pre ++ word (bs.filter marked) ++ trail) := by
  induction bs generalizing pre with
  | nil => simp [word]
  | cons b bs ih =>
    have hvb : Valid cut b := hv b (by simp)
    have hvs : ∀ c ∈ bs, Valid cut c := fun c hc => hv c (by simp [hc])
    obtain ⟨hdb,hds⟩ := List.pairwise_cons.mp hd
    have hpre' : ∀ x ∈ pre, cut ≤ x → ∀ c ∈ bs, ∀ p ∈ c, p.2 < x :=
      fun x hx hh c hc p hp => hpre x hx hh c (by simp [hc]) p hp
    have hword : word (b :: bs) = render b ++ word bs := rfl
    cases hm : marked b with
    | true =>
      have hnew : ∀ x ∈ pre ++ render b, cut ≤ x →
          ∀ c ∈ bs, ∀ p ∈ c, p.2 < x := by
        intro x hx hh c hc p hp
        rcases List.mem_append.mp hx with hx | hx
        · exact hpre' x hx hh c hc p hp
        · obtain ⟨q,hq,rfl⟩ := render_high_entry hvb hx hh
          exact hdb c hc q hq p hp
      have hnewend := ends_old_append hend (render_ends_old hvb)
      have ha' : ¬ Has213 (oldOnly cut ((pre ++ render b) ++ word bs ++ trail)) := by
        simpa only [hword, List.append_assoc] using ha
      have hi := ih hvs hds (pre ++ render b) hnew hnewend ha'
      simpa [word, hm, List.append_assoc] using hi
    | false =>
      have hbhigh := unmarked_high hvb hm
      have hbefore : ∀ x ∈ pre, cut ≤ x → ∀ y ∈ render b, y < x := by
        intro x hx hh y hy
        obtain ⟨p,hp,rfl⟩ := render_high_entry hvb hy (hbhigh y hy)
        exact hpre x hx hh b (by simp) p hp
      have hafter : ∀ y ∈ render b, ∀ z ∈ word bs ++ trail, cut ≤ z → z < y := by
        intro y hy z hz hh
        obtain ⟨p,hp,rfl⟩ := render_high_entry hvb hy (hbhigh y hy)
        rcases List.mem_append.mp hz with hz | hz
        · obtain ⟨c,hc,q,hq,rfl⟩ := word_high_entry hvs hz hh
          exact hdb c hc p hp q hq
        · have := htrail z hz
          omega
      have ha' : ¬ Has213 (oldOnly cut (pre ++ render b ++ (word bs ++ trail))) := by
        simpa only [hword, List.append_assoc] using ha
      have hdelete := delete_middle hbhigh hbefore hafter hend ha'
      have hsub : (pre ++ word bs ++ trail).Sublist (pre ++ word (b :: bs) ++ trail) := by
        rw [hword]
        exact ((List.sublist_append_right (render b) (word bs)).append_left pre).append_right trail
      have ha'' : ¬ Has213 (oldOnly cut (pre ++ word bs ++ trail)) :=
        fun h => ha (h.mono (oldOnly_mono hsub))
      have hi := ih hvs hds pre hpre' hend ha''
      intro h
      have hd' : Has1324 (pre ++ word bs ++ trail) := by
        rw [List.append_assoc]
        apply hdelete
        simpa only [hword, List.append_assoc] using h
      simpa only [List.filter_cons, hm, Bool.false_eq_true, ite_false] using hi hd'

theorem low_word_oldOnly_nil {cut : Nat} {l : List Nat}
    (hl : ∀ x ∈ l, x < cut) : oldOnly cut l = [] := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    have hlt : x < cut := hl x (by simp)
    have hrest : ∀ y ∈ xs, y < cut := fun y hy => hl y (by simp [hy])
    simpa [oldOnly, Nat.not_le.mpr hlt] using ih hrest

theorem oldOnly_render {cut : Nat} {b : Block} (hv : Valid cut b) :
    oldOnly cut (render b) = b.map Prod.snd := by
  induction b with
  | nil => rfl
  | cons p ps ih =>
    have hp := hv p (by simp)
    have hps : Valid cut ps := fun q hq => hv q (by simp [hq])
    change oldOnly cut ((p.1 ++ [p.2]) ++ render ps) = _
    have hlow := low_word_oldOnly_nil hp.2
    have hrest := ih hps
    simp [oldOnly, List.filter_append, show p.1.filter (fun x => decide (cut ≤ x)) = [] from hlow,
      hp.1, show (render ps).filter (fun x => decide (cut ≤ x)) = ps.map Prod.snd from hrest]

def oldSuffix (bs : List Block) : List Nat := bs.flatMap (fun b => b.map Prod.snd)

theorem oldOnly_word {cut : Nat} {bs : List Block}
    (hv : ∀ b ∈ bs, Valid cut b) :
    oldOnly cut (word bs) = oldSuffix bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    have hb := oldOnly_render (hv b (by simp))
    have hbs := ih (fun c hc => hv c (by simp [hc]))
    change oldOnly cut (render b ++ word bs) = b.map Prod.snd ++ oldSuffix bs
    unfold oldOnly
    rw [List.filter_append]
    exact congrArg₂ List.append hb hbs

/-- The old suffix blocks have strictly decreasing value ranges, and each low
word is attached immediately before an old entry. Filtering out all blocks
with empty attachments preserves 1324 avoidance, including the trailing low word. -/
theorem marked_suffix_deletion (cut : Nat) (bs : List Block) (trail : List Nat)
    (hv : ∀ b ∈ bs, Valid cut b)
    (hd : bs.Pairwise Desc)
    (htrail : ∀ x ∈ trail, x < cut)
    (ha : ¬ Has213 (oldSuffix bs)) :
    (¬ Has1324 (word (bs.filter marked) ++ trail)) ↔
      (¬ Has1324 (word bs ++ trail)) := by
  have hOld : oldOnly cut (word bs ++ trail) = oldSuffix bs := by
    change (word bs ++ trail).filter (fun x => decide (cut ≤ x)) = _
    rw [List.filter_append]
    change oldOnly cut (word bs) ++ oldOnly cut trail = _
    rw [oldOnly_word hv, low_word_oldOnly_nil htrail, List.append_nil]
  constructor
  · intro hcore hfull
    apply hcore
    have aux := filter_preserves_pattern cut bs trail htrail hv hd []
      (by simp) (Or.inl rfl) (by simpa only [List.nil_append, hOld] using ha)
    simpa only [List.nil_append] using aux (by simpa only [List.nil_append] using hfull)
  · intro hfull hcore
    exact hfull (hcore.mono ((word_filter_sublist bs).append_right trail))


end MarkedSuffix
