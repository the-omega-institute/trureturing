/- GID: D5/S3/Combinatorics/GilLopezWeiner/WordReconstruction
   generality: I
   mirror-B: none(waiver:covered-by-gil-lopez-weiner-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Validity of words recomposed from normalized slots. -/

import D5.S3.Combinatorics.GilLopezWeiner.DeletionBridge
import D5.S3.Combinatorics.GilLopezWeiner.DecorationSlots
import D5.S3.Combinatorics.GilLopezWeiner.TupleCounts

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace GilLopezWeiner

open MarkedSuffix

private def lows (a : ℕ) (w : List ℕ) := w.filter (fun x => decide (x < a))

private theorem blocks_lows {a lo : ℕ} (ha : 1 ≤ a) (hl : a ≤ lo)
    (ss : List (NormalizedSlot a)) : lows a (word (slotsBlocks lo ss)) = slotsLows ss := by
  have hblock (b : Block) (hb : Valid a b) :
      lows a (render b) = (b.map Prod.fst).flatten := by
    induction b with
    | nil => rfl
    | cons p bs ih =>
      obtain ⟨hhi,hlo⟩ := hb p (by simp)
      have he : lows a p.1 = p.1 := List.filter_eq_self.mpr (by simpa using hlo)
      have ht := ih (fun q hq => hb q (by simp [hq]))
      simp only [render, List.flatMap_cons, lows, List.filter_append] at he ht ⊢
      simp [he, ht, Nat.not_lt_of_ge hhi]
  induction ss generalizing lo with
  | nil => rfl
  | cons s ss ih =>
    have hs := hblock (s.blockAt lo) (s.block_valid hl (by omega))
    rw [(s.block_projections (lo := lo)).1] at hs
    have ht := ih (lo := lo + s.span) (by omega)
    simp only [slotsBlocks, word, List.flatMap_append, List.flatMap_singleton, lows,
      List.filter_append, slotsLows] at ht ⊢
    exact congrArg₂ List.append ht hs

theorem slotsWord_lows {a : ℕ} (ha : 1 ≤ a) (ss : List (NormalizedSlot a))
    (tr : List ℕ) (ht : ∀ x ∈ tr, x < a) :
    lows a (slotsWord ss tr) = slotsLows ss ++ tr := by
  have htr : lows a tr = tr := List.filter_eq_self.mpr (by simpa using ht)
  cases ss with
  | nil => simp [slotsWord, slotsLows, lows] at htr ⊢; exact htr
  | cons s ss =>
    let d := slotsDecoration ha (s :: ss) (by simp) tr ht
    let p := Frame.compose d.factors
    obtain ⟨hp,hlo,_,_⟩ := compose_valid d.validFactors d.nonempty
    have hpre : lows a (framePrefix p) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro x hx
      have hm : x ∈ p.word := by rw [frame_word]; exact List.mem_append_left _ hx
      obtain ⟨i, _, he⟩ := List.mem_range'.mp (hp.2.1.mem_iff.mp hm)
      change x = p.lo + 1 * i at he
      change p.lo = a at hlo
      simpa using (show a ≤ x by omega)
    rw [d.rendered]
    change lows a (framePrefix p ++ (word (slotsBlocks a (s :: ss)) ++ tr)) = _
    simp only [lows, List.filter_append] at hpre htr ⊢
    rw [hpre, List.nil_append, htr]
    exact congrArg (· ++ tr) (blocks_lows ha le_rfl (s :: ss))

private theorem low_range (a n : ℕ) (ha : 1 ≤ a) (hn : a ≤ n) :
    lows a (List.range' 1 n) = List.range' 1 (a - 1) := by
  have he : List.range' 1 (a - 1) ++ List.range' a (n + 1 - a) = List.range' 1 n := by
    simpa only [show 1 + (a - 1) = a by omega, show a - 1 + (n + 1 - a) = n by omega]
      using List.range'_append_1 (s := 1) (m := a - 1) (n := n + 1 - a)
  have h1 : lows a (List.range' 1 (a - 1)) = List.range' 1 (a - 1) := by
    apply List.filter_eq_self.mpr
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp hx
    simp [show 1 + i < a by omega]
  have h2 : lows a (List.range' a (n + 1 - a)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_range'.mp hx
    simp
  rw [← he]
  simp only [lows, List.filter_append] at h1 h2 ⊢
  rw [h1, h2, List.append_nil]

private theorem slotsLows_perm {a n : ℕ} (ha : 1 ≤ a) (ss : List (NormalizedSlot a))
    (tr : List ℕ) (ht : ∀ x ∈ tr, x < a) (hn : a + slotsSpan ss = n)
    (hp : (slotsWord ss tr).Perm (List.range' 1 n)) :
    (slotsLows ss ++ tr).Perm (List.range' 1 (a - 1)) := by
  have h := hp.filter (fun x => decide (x < a))
  change (lows a (slotsWord ss tr)).Perm (lows a (List.range' 1 n)) at h
  rwa [slotsWord_lows ha ss tr ht, low_range a n ha (by omega)] at h

private theorem avoid_cons_max {a : ℕ} {tr : List ℕ} (ht : ∀ x ∈ tr, x < a) :
    (¬ Has1324 (a :: tr)) ↔ ¬ Has1324 tr := by
  constructor
  · intro h hpat
    exact h (hpat.mono (List.Sublist.cons _ (List.Sublist.refl _)))
  · intro h
    rintro ⟨x,y,z,t,hw,hxz,hzy,hyt,hxt⟩
    rw [List.sublist_cons_iff] at hw
    rcases hw with hw | ⟨r, he, hw⟩
    · exact h ⟨x,y,z,t,hw,hxz,hzy,hyt,hxt⟩
    · obtain ⟨rfl, rfl⟩ := List.cons.inj he
      have := ht t (hw.subset (by simp))
      omega

private theorem slots_injective {a : ℕ} (lo : ℕ) :
    Function.Injective (fun ss : List (NormalizedSlot a) => (slotsFactors lo ss, slotsBlocks lo ss)) := by
  intro ss ts he
  induction ss generalizing ts lo with
  | nil =>
    cases ts with
    | nil => rfl
    | cons t ts => have hf := congrArg Prod.fst he; simp [slotsFactors] at hf
  | cons s ss ih =>
    cases ts with
    | nil => have hf := congrArg Prod.fst he; simp [slotsFactors] at hf
    | cons t ts =>
      have hf := List.cons.inj (congrArg Prod.fst he)
      have hp : s.primitive = t.primitive := by
        have h := congrArg (Frame.unshift (lo - 1)) hf.1
        have cancel (p : Frame) : (p.shift (lo - 1)).unshift (lo - 1) = p := by
          simp [Frame.unshift, Frame.shift, List.map_map, Function.comp_def]
        exact (cancel _).symm.trans (h.trans (cancel _))
      have hspan : s.span = t.span := congrArg (fun p : Frame => p.hi - 1) hp
      have hb := congrArg Prod.snd he
      change slotsBlocks (lo + s.span) ss ++ [s.blockAt lo] =
        slotsBlocks (lo + t.span) ts ++ [t.blockAt lo] at hb
      have hz := List.cons.inj (by simpa using congrArg List.reverse hb :
        s.blockAt lo :: (slotsBlocks (lo + s.span) ss).reverse =
          t.blockAt lo :: (slotsBlocks (lo + t.span) ts).reverse)
      have hw : s.words = t.words := by
        rw [← (s.block_projections (lo := lo)).1, ← (t.block_projections (lo := lo)).1, hz.1]
      have hst : s = t := by cases s; cases t; cases hp; cases hw; rfl
      subst t
      exact congrArg (List.cons s) (ih (lo + s.span) (Prod.ext hf.2 (List.reverse_inj.mp hz.2)))

/-- Normalized factors and their attached low words, at fixed length and distance. -/
abbrev SlotWords (a k n : ℕ) :=
  {p : List (NormalizedSlot a) × List ℕ //
    p.1.length = k ∧ a + slotsSpan p.1 = n ∧
    (∀ x ∈ p.2, x < a) ∧ (slotsLows p.1 ++ p.2).Perm (List.range' 1 (a - 1)) ∧
    ¬ Has1324 (slotsWord p.1 p.2)}

private theorem slotsWord_counted {a k n : ℕ} (ha : 1 ≤ a) (p : SlotWords a k n) :
    slotsWord p.1.1 p.1.2 ∈ countedWords a k n := by
  obtain ⟨⟨ss,tr⟩,hl,hn,ht,hp,hav⟩ := p
  dsimp only at hl hn ht hp hav ⊢
  cases ss with
  | nil =>
    have hk : k = 0 := hl.symm
    have hn' : n = a := by simpa [slotsSpan] using hn.symm
    have hb : tr ∈ avoidingWords (a - 1) := by
      simpa [avoidingWords, slotsLows] using And.intro hp ((avoid_cons_max ht).mp hav)
    subst k n
    simp only [countedWords, ite_true, eq_self, slotsSpan, List.map_nil,
      List.sum_nil, Nat.add_zero, List.length_nil, slotsWord]
    exact Finset.mem_map.mpr ⟨tr,hb,rfl⟩
  | cons s ss =>
    let d := slotsDecoration ha (s :: ss) (by simp) tr ht
    have hk : k ≠ 0 := by simp [← hl]
    rw [countedWords, ite_eq_right hk, ← hn, ← hl]
    exact slotsWord_mem ha (s :: ss) (by simp) tr ht hp (d.avoid_iff_marked.mp hav)

private theorem slotWords_surjective {a k n : ℕ} (ha : 1 ≤ a)
    (w : (countedWords a k n : Type)) :
    ∃ p : SlotWords a k n, slotsWord p.1.1 p.1.2 = w.val := by
  by_cases hk : k = 0
  · subst k
    have hw := w.property
    have hn : n = a := by by_contra h; simp [countedWords, h] at hw
    subst n
    simp only [countedWords, ite_true, eq_self] at hw
    obtain ⟨tr,htr,he⟩ := Finset.mem_map.mp hw
    change a :: tr = w.val at he
    have ⟨hp,hav⟩ : tr.Perm (List.range' 1 (a - 1)) ∧ ¬ Has1324 tr := by
      simpa [avoidingWords] using htr
    have ht : ∀ x ∈ tr, x < a := by
      intro x hx
      obtain ⟨i, hi, he'⟩ := List.mem_range'.mp (hp.mem_iff.mp hx)
      omega
    exact ⟨⟨([],tr),rfl,by simp [slotsSpan],ht,hp,(avoid_cons_max ht).mpr hav⟩,he⟩
  · have hw : w.val ∈ separatedWords a k n := by simpa [countedWords, hk] using w.property
    obtain ⟨d,hd⟩ := decoration_exists (Nat.pos_of_ne_zero hk) hw
    obtain ⟨ss,hf,hb,hn⟩ := d.normalize ha
    have hl : ss.length = k := by rw [← slotsFactors_length (lo := a), hf, hd]
    have hne : ss ≠ [] := by intro h; simp [h] at hl; exact hk hl.symm
    have he : slotsWord ss d.trail = w.val := by
      refine Eq.trans ?_ d.rendered.symm
      rw [← hf, ← hb]
      cases ss with
      | nil => contradiction
      | cons s ss => rfl
    obtain ⟨hp,hav,_⟩ := mem_separatedWords.mp hw
    refine ⟨⟨(ss,d.trail),hl,hn,d.validTrail,?_,?_⟩,he⟩
    · apply slotsLows_perm ha ss d.trail d.validTrail hn
      rwa [he]
    · change ¬ Has1324 (slotsWord ss d.trail)
      rwa [he]

private theorem decoration_fields_eq {a n m : ℕ} {w v : List ℕ}
    (d : Decoration a n w) (e : Decoration a m v) (hn : n = m) (hw : w = v) :
    (d.factors, d.blocks, d.trail) = (e.factors, e.blocks, e.trail) := by
  subst m v
  rw [decoration_unique d e]

/-- The exact paper coefficients are enumerated by normalized decorated tuples,
including the singleton and its avoiding trailing permutation at distance zero. -/
noncomputable def slotWordsEquiv {a k n : ℕ} (ha : 1 ≤ a) :
    SlotWords a k n ≃ (countedWords a k n : Type) := by
  apply Equiv.ofBijective (fun p => ⟨slotsWord p.1.1 p.1.2, slotsWord_counted ha p⟩)
  refine ⟨?_, fun w => ?_⟩
  · rintro ⟨⟨ss,tr⟩,hs,hn,ht,hp,hav⟩ ⟨⟨ts,ur⟩,hs',hn',ht',hp',hav'⟩ h
    have he : slotsWord ss tr = slotsWord ts ur := congrArg Subtype.val h
    apply Subtype.ext
    change (ss,tr) = (ts,ur)
    by_cases he0 : ss = []
    · subst ss
      have he1 : ts = [] := List.length_eq_zero_iff.mp (hs'.trans hs.symm)
      subst ts
      exact congrArg (Prod.mk []) (List.cons.inj he).2
    · have he1 : ts ≠ [] := by
        intro hnil
        apply he0
        exact List.length_eq_zero_iff.mp (hs.trans (hs'.symm.trans (by simp [hnil])))
      let d := slotsDecoration ha ss he0 tr ht
      let e := slotsDecoration ha ts he1 ur ht'
      have hfields := decoration_fields_eq d e (hn.trans hn'.symm) he
      have hslots := slots_injective a (congrArg (fun q => (q.1,q.2.1)) hfields)
      exact Prod.ext hslots (congrArg (fun q => q.2.2) hfields)
  · obtain ⟨p,hp⟩ := slotWords_surjective ha w
    exact ⟨p, Subtype.ext hp⟩


end GilLopezWeiner
