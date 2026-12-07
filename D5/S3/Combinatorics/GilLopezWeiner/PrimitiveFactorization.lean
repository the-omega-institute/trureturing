/- GID: D5/S3/Combinatorics/GilLopezWeiner/PrimitiveFactorization
   generality: I
   mirror-B: none(waiver:covered-by-gil-lopez-weiner-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Unique primitive factorization of interval permutation words. -/

import Mathlib.Data.List.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! Gil–Lopez–Weiner, arXiv:2311.18227v3, §2.
The factors use absolute values and adjacent alphabets share one endpoint. -/

namespace GilLopezWeiner

def Avoids1324 (w : List Nat) : Prop :=
  ∀ ⦃a b c d⦄, a < c → c < b → b < d → ¬ [a,b,c,d].Sublist w

theorem Avoids1324.sublist {v w : List Nat} (h : Avoids1324 w) (hs : v.Sublist w) :
    Avoids1324 v := by
  intro a b c d hac hcb hbd ho
  exact h hac hcb hbd (ho.trans hs)

structure Frame where
  lo : Nat
  hi : Nat
  left : List Nat
  middle : List Nat
  suffix : List Nat

def Frame.word (f : Frame) : List Nat :=
  f.left ++ f.lo :: (f.middle ++ f.hi :: f.suffix)

def Frame.Valid (f : Frame) : Prop :=
  f.lo < f.hi ∧ f.word.Perm (List.range' f.lo (f.hi + 1 - f.lo)) ∧ Avoids1324 f.word

def Frame.Primitive (f : Frame) : Prop := f.Valid ∧ f.middle = []

def Frame.distance (f : Frame) : Nat := f.middle.length + 1

def Frame.shift (k : Nat) (f : Frame) : Frame :=
  ⟨k + f.lo, k + f.hi, f.left.map (k + ·), f.middle.map (k + ·),
    f.suffix.map (k + ·)⟩

/-- Formula (2.1) with the factors in their absolute alphabets. -/
def Frame.join (lower upper : Frame) : Frame :=
  ⟨lower.lo, upper.hi, upper.left ++ lower.left, lower.hi :: upper.middle,
    upper.suffix ++ lower.suffix⟩

private theorem range'_mem {lo len x : Nat} :
    x ∈ List.range' lo len ↔ lo ≤ x ∧ x < lo + len := by
  rw [List.mem_range']
  constructor
  · rintro ⟨i, hi, rfl⟩
    simp only [Nat.one_mul]
    omega
  · rintro ⟨hl, hu⟩
    exact ⟨x - lo, by omega, by simp only [Nat.one_mul]; omega⟩

private theorem Frame.Valid.bounds {f : Frame} (h : f.Valid) {x : Nat}
    (hx : x ∈ f.word) : f.lo ≤ x ∧ x ≤ f.hi := by
  have hm := range'_mem.mp (h.2.1.mem_iff.mp hx)
  have ht := h.1
  omega

private theorem Frame.Valid.nodup {f : Frame} (h : f.Valid) : f.word.Nodup :=
  h.2.1.nodup_iff.mpr List.nodup_range'

private theorem Frame.Valid.interior {f : Frame} (h : f.Valid) :
    ∀ x ∈ f.left ++ f.middle ++ f.suffix, f.lo < x ∧ x < f.hi := by
  have hn := h.nodup
  simp only [Frame.word, List.nodup_append, List.nodup_cons, List.mem_append,
    List.mem_cons, not_or, ] at hn
  intro x hx
  simp only [List.mem_append] at hx
  have hxw : x ∈ f.word := by
    simp only [Frame.word, List.mem_append, List.mem_cons]
    rcases hx with (hp | hm) | hs
    · exact Or.inl hp
    · exact Or.inr (Or.inr (Or.inl hm))
    · exact Or.inr (Or.inr (Or.inr (Or.inr hs)))
  obtain ⟨hl, hh⟩ := h.bounds hxw
  have hne₁ : x ≠ f.lo := by
    intro e
    subst x
    rcases hx with (hp | hm) | hs
    · exact hn.2.2 f.lo hp f.lo (by simp) rfl
    · exact hn.2.1.1.1 hm
    · exact hn.2.1.1.2.2 hs
  have hne₂ : x ≠ f.hi := by
    intro e
    subst x
    rcases hx with (hp | hm) | hs
    · exact hn.2.2 f.hi hp f.hi (by simp) rfl
    · exact hn.2.1.2.2.2 f.hi hm f.hi (by simp) rfl
    · exact hn.2.1.2.2.1.1 hs
  omega

private theorem increasing_middle {f : Frame} (h : f.Valid) :
    f.middle.Pairwise (· < ·) := by
  rw [List.pairwise_iff_forall_sublist]
  intro a b hab
  have ha := h.interior a (by simp [hab.subset (by simp : a ∈ [a,b])])
  have hb := h.interior b (by simp [hab.subset (by simp : b ∈ [a,b])])
  have hne : a ≠ b := by
    intro e
    subst b
    have hm : f.middle.Sublist f.word :=
      List.sublist_append_of_sublist_right ((List.sublist_append_left _ _).cons _)
    have hn := (hab.trans hm).nodup h.nodup
    simp at hn
  by_cases hlt : a < b
  · exact hlt
  · exfalso
    apply h.2.2 hb.1 (show b < a by omega) ha.2
    apply List.sublist_append_of_sublist_right
    apply List.Sublist.cons_cons
    exact hab.append (List.singleton_sublist.mpr (by simp))

/-- With no low entry before a high one, the two stable filters concatenate. -/
private theorem high_then_low {m : Nat} {w : List Nat}
    (hne : m ∉ w) (hcross : ∀ a b, [a,b].Sublist w → a < m → m < b → False) :
    w.filter (fun x => m < x) ++ w.filter (fun x => x < m) = w := by
  induction w with
  | nil => rfl
  | cons x xs ih =>
    have hxt : x ≠ m := by
      intro he
      exact hne (by simp [he])
    have ht := ih (fun hm => hne (List.mem_cons_of_mem _ hm))
      (fun a b hab ha hb => hcross a b (hab.cons _) ha hb)
    by_cases hs : m < x
    · have hn : ¬ x < m := by omega
      simpa [List.filter_cons, hs, hn] using congrArg (List.cons x) ht
    · have hx : x < m := by omega
      have hz : xs.filter (fun y => m < y) = [] := by
        apply List.filter_eq_nil_iff.mpr
        intro b hb hmb
        exact hcross x b ((List.singleton_sublist.mpr hb).cons_cons _) hx (by simpa using hmb)
      simpa [List.filter_cons, hs, hx, hz] using congrArg (List.cons x) ht

/-- The canonical lower and upper words at the first middle entry of §2. -/
def Frame.split (f : Frame) (m : Nat) (rest : List Nat) : Frame × Frame :=
  (⟨f.lo, m, f.left.filter (· < m), [], f.suffix.filter (· < m)⟩,
   ⟨m, f.hi, f.left.filter (m < ·), rest, f.suffix.filter (m < ·)⟩)

/-- Proposition 2.4's cut in both the left and the suffix. -/
theorem split_reconstruct {f : Frame} {m : Nat} {rest : List Nat}
    (h : f.Valid) (hm : f.middle = m :: rest) :
    (f.split m rest).1.join (f.split m rest).2 = f := by
  have hn := h.nodup
  have hmp : m ∉ f.left := by
    intro hmem
    have hh := List.nodup_append.mp hn
    exact hh.2.2 m hmem m (by simp [hm]) rfl
  have hms : m ∉ f.suffix := by
    intro hmem
    have hh := (List.nodup_append.mp hn).2.1
    have hh' := (List.nodup_cons.mp hh).2
    rw [hm] at hh'
    exact (List.nodup_cons.mp hh').1 (by simp [hmem])
  have hp := high_then_low hmp (fun a b hab ha hb => by
    have hd := h.interior b (by simp [hab.subset (by simp : b ∈ [a,b])])
    apply h.2.2 ha hb hd.2
    change ([a,b] ++ [m,f.hi]).Sublist f.word
    apply hab.append
    apply List.Sublist.cons
    rw [hm]
    apply List.Sublist.cons_cons
    exact List.sublist_append_of_sublist_right (List.singleton_sublist.mpr (by simp)))
  have hs := high_then_low hms (fun a b hab ha hb => by
    have ha' := h.interior a (by simp [hab.subset (by simp : a ∈ [a,b])])
    apply h.2.2 ha'.1 ha hb
    apply List.sublist_append_of_sublist_right
    apply List.Sublist.cons_cons
    rw [hm]
    apply List.Sublist.cons_cons
    exact List.sublist_append_of_sublist_right (hab.cons _))
  cases f
  simp_all [Frame.split, Frame.join]

private theorem Frame.valid_of_mem {f : Frame} (hlt : f.lo < f.hi)
    (hn : f.word.Nodup) (hm : ∀ x, x ∈ f.word ↔ f.lo ≤ x ∧ x ≤ f.hi)
    (ha : Avoids1324 f.word) : f.Valid := by
  refine ⟨hlt, (List.perm_ext_iff_of_nodup hn List.nodup_range').mpr ?_, ha⟩
  intro x
  rw [hm, range'_mem]
  omega

private theorem Frame.Valid.mem_iff {f : Frame} (h : f.Valid) {x : Nat} :
    x ∈ f.word ↔ f.lo ≤ x ∧ x ≤ f.hi := by
  rw [h.2.1.mem_iff, range'_mem]
  have ht := h.1
  omega

private theorem filter_all {w : List Nat} {p : Nat → Prop} [DecidablePred p]
    (h : ∀ x ∈ w, p x) : w.filter (fun x => decide (p x)) = w :=
  List.filter_eq_self.mpr fun x hx => decide_eq_true (h x hx)

private theorem filter_none {w : List Nat} {p : Nat → Prop} [DecidablePred p]
    (h : ∀ x ∈ w, ¬ p x) : w.filter (fun x => decide (p x)) = [] :=
  List.filter_eq_nil_iff.mpr fun x hx he => h x hx (of_decide_eq_true he)

private theorem filter_lt_eq_le {w : List Nat} {m : Nat} (h : m ∉ w) :
    w.filter (· < m) = w.filter (· ≤ m) := by
  apply List.filter_congr
  intro x hx
  have hne : x ≠ m := fun he => h (he ▸ hx)
  by_cases he : x = m
  · exact (hne he).elim
  · simp only [decide_eq_decide]
    omega

private theorem filter_gt_eq_ge {w : List Nat} {m : Nat} (h : m ∉ w) :
    w.filter (m < ·) = w.filter (m ≤ ·) := by
  apply List.filter_congr
  intro x hx
  have hne : x ≠ m := fun he => h (he ▸ hx)
  by_cases he : x = m
  · exact (hne he).elim
  · simp only [decide_eq_decide]
    omega

private theorem split_projections {f : Frame} {m : Nat} {rest : List Nat}
    (h : f.Valid) (hm : f.middle = m :: rest) :
    (f.split m rest).1.word = f.word.filter (· ≤ m) ∧
    (f.split m rest).2.word = f.word.filter (m ≤ ·) := by
  have hmid := increasing_middle h
  rw [hm, List.pairwise_cons] at hmid
  have hb := h.interior m (by simp [hm])
  have hleft : m ∉ f.left := by
    intro hx
    exact (List.nodup_append.mp h.nodup).2.2 m hx m (by simp [hm]) rfl
  have hsuffix : m ∉ f.suffix := by
    intro hx
    have hn := (List.nodup_cons.mp (List.nodup_append.mp h.nodup).2.1).2
    rw [hm] at hn
    exact (List.nodup_cons.mp hn).1 (by simp [hx])
  have hrl : rest.filter (· ≤ m) = [] :=
    filter_none fun x hx hxm => Nat.not_lt_of_ge hxm (hmid.1 x hx)
  have hrh : rest.filter (m ≤ ·) = rest :=
    filter_all fun x hx => Nat.le_of_lt (hmid.1 x hx)
  constructor
  · have hnot : ¬ f.hi ≤ m := by omega
    simp [Frame.split, Frame.word, hm, filter_lt_eq_le hleft, filter_lt_eq_le hsuffix,
      hrl, hnot, Nat.le_of_lt hb.1]
  · have hnot : ¬ m ≤ f.lo := by omega
    simp [Frame.split, Frame.word, hm, filter_gt_eq_ge hleft, filter_gt_eq_ge hsuffix,
      hrh, hnot, Nat.le_of_lt hb.2]

/-- Both restrictions in Proposition 2.4 have the required alphabets and avoidance. -/
theorem split_valid {f : Frame} {m : Nat} {rest : List Nat}
    (h : f.Valid) (hm : f.middle = m :: rest) :
    (f.split m rest).1.Primitive ∧ (f.split m rest).2.Valid := by
  obtain ⟨hl, hu⟩ := split_projections h hm
  have hb := h.interior m (by simp [hm])
  have hsl : (f.split m rest).1.word.Sublist f.word := hl ▸ List.filter_sublist
  have hsu : (f.split m rest).2.word.Sublist f.word := hu ▸ List.filter_sublist
  refine ⟨⟨Frame.valid_of_mem hb.1 (hsl.nodup h.nodup) ?_ (h.2.2.sublist hsl), rfl⟩,
    Frame.valid_of_mem hb.2 (hsu.nodup h.nodup) ?_ (h.2.2.sublist hsu)⟩
  · intro x
    rw [hl, List.mem_filter, h.mem_iff, decide_eq_true_eq]
    change (_ ∧ _) ↔ f.lo ≤ x ∧ x ≤ m
    omega
  · intro x
    rw [hu, List.mem_filter, h.mem_iff, decide_eq_true_eq]
    change (_ ∧ _) ↔ m ≤ x ∧ x ≤ f.hi
    omega

/-- The first middle entry and the two stable restrictions recover the factors. -/
theorem split_join {p q : Frame} (hp : p.Primitive) (hq : q.Valid)
    (he : p.hi = q.lo) :
    (p.join q).split p.hi q.middle = (p, q) := by
  have hl {x : Nat} (hx : x ∈ p.left ++ p.suffix) : x < p.hi :=
    (hp.1.interior x (by simpa [hp.2] using hx)).2
  have hh {x : Nat} (hx : x ∈ q.left ++ q.suffix) : p.hi < x :=
    he ▸ (hq.interior x (by
      simp only [List.mem_append] at hx ⊢
      exact hx.imp Or.inl id)).1
  have pll : p.left.filter (· < p.hi) = p.left :=
    filter_all fun x hx => hl (List.mem_append_left _ hx)
  have psl : p.suffix.filter (· < p.hi) = p.suffix :=
    filter_all fun x hx => hl (List.mem_append_right _ hx)
  have plh : p.left.filter (p.hi < ·) = [] :=
    filter_none fun x hx => Nat.not_lt_of_ge (Nat.le_of_lt (hl (List.mem_append_left _ hx)))
  have psh : p.suffix.filter (p.hi < ·) = [] :=
    filter_none fun x hx => Nat.not_lt_of_ge (Nat.le_of_lt (hl (List.mem_append_right _ hx)))
  have qll : q.left.filter (· < p.hi) = [] :=
    filter_none fun x hx => Nat.not_lt_of_ge (Nat.le_of_lt (hh (List.mem_append_left _ hx)))
  have qsl : q.suffix.filter (· < p.hi) = [] :=
    filter_none fun x hx => Nat.not_lt_of_ge (Nat.le_of_lt (hh (List.mem_append_right _ hx)))
  have qlh : q.left.filter (p.hi < ·) = q.left :=
    filter_all fun x hx => hh (List.mem_append_left _ hx)
  have qsh : q.suffix.filter (p.hi < ·) = q.suffix :=
    filter_all fun x hx => hh (List.mem_append_right _ hx)
  cases p
  cases q
  simp only [Frame.Primitive] at hp
  rcases hp with ⟨_, hm⟩
  simp only [Frame.split, Frame.join, List.filter_append, pll, psl, plh, psh, qll, qsl,
    qlh, qsh, List.nil_append, List.append_nil, hm]
  cases he
  rfl

/-- Proposition 2.4 with the upper factor still in its original value interval. -/
theorem split_unique {f : Frame} {m : Nat} {rest : List Nat}
    (hm : f.middle = m :: rest) {p q : Frame} (hp : p.Primitive) (hq : q.Valid)
    (he : p.hi = q.lo) (hj : p.join q = f) :
    p.hi = m ∧ q.middle = rest ∧ f.split m rest = (p, q) := by
  have hc : p.hi :: q.middle = m :: rest := congrArg Frame.middle hj |>.trans hm
  obtain ⟨h₁, h₂⟩ := List.cons.inj hc
  exact ⟨h₁, h₂, by rw [← h₁, ← h₂, ← hj]; exact split_join hp hq he⟩

private theorem sublist_append_of_head_not_mem {a : Nat} {xs l r : List Nat}
    (hs : (a :: xs).Sublist (l ++ r)) (ha : a ∉ l) : (a :: xs).Sublist r := by
  obtain ⟨u, v, he, hu, hv⟩ := List.sublist_append_iff.mp hs
  cases u with
  | nil =>
    rw [List.nil_append] at he
    rwa [he]
  | cons b u =>
    have hab := (List.cons.inj he).1
    exact (ha (hu.subset (by simp [← hab]))).elim

private theorem sublist_filter_of_all {w s : List Nat} {p : Nat → Prop} [DecidablePred p]
    (hs : s.Sublist w) (hp : ∀ x ∈ s, p x) :
    s.Sublist (w.filter (fun x => decide (p x))) := by
  have h := hs.filter (fun x => decide (p x))
  rwa [filter_all hp] at h

private theorem primitive_left_avoids132 {p : Frame} (hp : p.Primitive) {a b c : Nat}
    (hac : a < c) (hcb : c < b) (h : [a,b,c].Sublist (p.left ++ [p.lo,p.hi])) : False := by
  have ha := List.sublist_append_iff.mp h
  obtain ⟨u, v, he, hu, hv⟩ := ha
  have hlong := hv.length_le
  cases u with
  | nil =>
    rw [List.nil_append] at he
    subst v
    simp at hlong
  | cons x u =>
    cases u with
    | nil =>
      have hv' : [b,c].Sublist [p.lo,p.hi] := by simpa using (List.cons.inj he).2 ▸ hv
      have he' := hv'.eq_of_length (by rfl)
      have hc := (List.cons.inj (List.cons.inj he').2).1
      have hb := (List.cons.inj he').1
      have hlt := hp.1.1
      omega
    | cons y u =>
      cases u with
      | nil =>
        have hv' : [c].Sublist [p.lo,p.hi] := by
          have hs : [c] = v := (List.cons.inj (List.cons.inj he).2).2
          rwa [hs]
        have hc : c = p.lo ∨ c = p.hi := by simpa using hv'.subset (by simp : c ∈ [c])
        have hab : [a,b].Sublist p.left := by
          have hx := (List.cons.inj he).1
          have hy := (List.cons.inj (List.cons.inj he).2).1
          simpa [← hx, ← hy] using hu
        have hl := hp.1.interior a (by simp [hab.subset (by simp : a ∈ [a,b])])
        have hh := hp.1.interior b (by simp [hab.subset (by simp : b ∈ [a,b])])
        omega
      | cons z u =>
        have hx := (List.cons.inj he).1
        have hy := (List.cons.inj (List.cons.inj he).2).1
        have hz := (List.cons.inj (List.cons.inj (List.cons.inj he).2).2).1
        have hleft : [a,b,c].Sublist p.left := by
          have ht := hu
          rw [← hx, ← hy, ← hz] at ht
          exact (List.sublist_append_left [a,b,c] u).trans ht
        have hb := hp.1.interior b (by simp [hleft.subset (by simp : b ∈ [a,b,c])])
        apply hp.1.2.2 hac hcb hb.2
        rw [Frame.word, hp.2]
        exact hleft.append (List.singleton_sublist.mpr (by simp))

private theorem join_projections {p q : Frame} (hp : p.Primitive) (hq : q.Valid)
    (he : p.hi = q.lo) :
    (p.join q).word.filter (· ≤ p.hi) = p.word ∧
    (p.join q).word.filter (p.hi ≤ ·) = q.word := by
  have hl (x : Nat) (hx : x ∈ p.left ++ p.suffix) : x < p.hi :=
    (hp.1.interior x (by simpa [hp.2] using hx)).2
  have hh (x : Nat) (hx : x ∈ q.left ++ q.middle ++ q.suffix) : p.hi < x :=
    he ▸ (hq.interior x hx).1
  have h₁ : p.left.filter (· ≤ p.hi) = p.left :=
    filter_all fun x hx => Nat.le_of_lt (hl x (by simp [hx]))
  have h₂ : p.suffix.filter (· ≤ p.hi) = p.suffix :=
    filter_all fun x hx => Nat.le_of_lt (hl x (by simp [hx]))
  have h₃ : p.left.filter (p.hi ≤ ·) = [] :=
    filter_none fun x hx => Nat.not_le_of_lt (hl x (by simp [hx]))
  have h₄ : p.suffix.filter (p.hi ≤ ·) = [] :=
    filter_none fun x hx => Nat.not_le_of_lt (hl x (by simp [hx]))
  have h₅ : q.left.filter (· ≤ p.hi) = [] :=
    filter_none fun x hx => Nat.not_le_of_lt (hh x (by simp [hx]))
  have h₆ : q.middle.filter (· ≤ p.hi) = [] :=
    filter_none fun x hx => Nat.not_le_of_lt (hh x (by simp [hx]))
  have h₇ : q.suffix.filter (· ≤ p.hi) = [] :=
    filter_none fun x hx => Nat.not_le_of_lt (hh x (by simp [hx]))
  have h₈ : q.left.filter (p.hi ≤ ·) = q.left :=
    filter_all fun x hx => Nat.le_of_lt (hh x (by simp [hx]))
  have h₉ : q.middle.filter (p.hi ≤ ·) = q.middle :=
    filter_all fun x hx => Nat.le_of_lt (hh x (by simp [hx]))
  have h₁₀ : q.suffix.filter (p.hi ≤ ·) = q.suffix :=
    filter_all fun x hx => Nat.le_of_lt (hh x (by simp [hx]))
  have hplo := hp.1.1
  have hqhi := hq.1
  have hlo : ¬ p.hi ≤ p.lo := by omega
  have hhi : ¬ q.hi ≤ p.hi := by omega
  have hhi' : p.hi ≤ q.hi := by omega
  constructor
  · simp [Frame.join, Frame.word, hp.2, h₁, h₂, h₅, h₆, h₇, hhi, Nat.le_of_lt hplo]
  · simp [Frame.join, Frame.word, ← he, h₃, h₄, h₈, h₉, h₁₀, hlo, hhi']

private theorem join_avoids {p q : Frame} (hp : p.Primitive) (hq : q.Valid)
    (he : p.hi = q.lo) : Avoids1324 (p.join q).word := by
  intro a b c d hac hcb hbd ho
  obtain ⟨hl, hh⟩ := join_projections hp hq he
  by_cases hd : d ≤ p.hi
  · apply hp.1.2.2 hac hcb hbd
    rw [← hl]
    apply sublist_filter_of_all ho
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> omega
  by_cases ha : p.hi ≤ a
  · apply hq.2.2 hac hcb hbd
    rw [← hh]
    apply sublist_filter_of_all ho
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> omega
  let l := p.left ++ [p.lo,p.hi]
  let r := q.middle ++ q.hi :: q.suffix
  have heq : (p.join q).word = q.left ++ ((l ++ r) ++ p.suffix) := by
    simp [Frame.join, Frame.word, l, r, List.append_assoc]
  have hha : a ∉ q.left := fun h => by
    have hb := hq.interior a (by simp [h])
    omega
  have hld : d ∉ p.suffix := fun h => by
    have hb := hp.1.interior d (by simp [h])
    omega
  rw [heq] at ho
  have hs := sublist_append_of_head_not_mem ho hha
  have hrev : (d :: [c,b,a]).Sublist (p.suffix.reverse ++ (l ++ r).reverse) := by
    simpa using hs.reverse
  have ht : [a,b,c,d].Sublist (l ++ r) := by
    have hr := sublist_append_of_head_not_mem hrev (by simpa using hld)
    simpa using hr.reverse
  have hL (x : Nat) (hx : x ∈ l) : x ≤ p.hi := by
    simp only [l, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with hx | rfl | rfl
    · exact Nat.le_of_lt (hp.1.interior x (by simp [hx])).2
    · exact Nat.le_of_lt hp.1.1
    · exact Nat.le_refl _
  have hR (x : Nat) (hx : x ∈ r) : p.hi < x := by
    simp only [r, List.mem_append, List.mem_cons] at hx
    rcases hx with hx | rfl | hx
    · exact he ▸ (hq.interior x (by simp [hx])).1
    · exact he ▸ hq.1
    · exact he ▸ (hq.interior x (by simp [hx])).1
  obtain ⟨u,v,huv,hu,hv⟩ := List.sublist_append_iff.mp ht
  cases u with
  | nil =>
    have hv' : [a,b,c,d].Sublist r := by
      rw [List.nil_append] at huv
      rwa [huv]
    have hcontra := hR a (hv'.subset (by simp))
    omega
  | cons x u =>
    cases u with
    | nil =>
      have hv' : [b,c,d].Sublist r := by simpa using (List.cons.inj huv).2 ▸ hv
      have hc := hR c (hv'.subset (by simp))
      apply hq.2.2 (show q.lo < c by omega) hcb hbd
      exact List.sublist_append_of_sublist_right (hv'.cons_cons _)
    | cons y u =>
      cases u with
      | nil =>
        have hv' : [c,d].Sublist r := by
          simpa using (List.cons.inj (List.cons.inj huv).2).2 ▸ hv
        have hy := (List.cons.inj (List.cons.inj huv).2).1
        have hb := hL b (hu.subset (by simp [hy]))
        have hc := hR c (hv'.subset (by simp))
        omega
      | cons z u =>
        have hx := (List.cons.inj huv).1
        have hy := (List.cons.inj (List.cons.inj huv).2).1
        have hz := (List.cons.inj (List.cons.inj (List.cons.inj huv).2).2).1
        have htr : [a,b,c].Sublist l := by
          rw [← hx, ← hy, ← hz] at hu
          exact (List.sublist_append_left [a,b,c] u).trans hu
        exact primitive_left_avoids132 hp hac hcb htr

private theorem nodup_of_filters {m : Nat} {w : List Nat}
    (hl : (w.filter (· ≤ m)).Nodup) (hh : (w.filter (m ≤ ·)).Nodup) : w.Nodup := by
  induction w with
  | nil => simp
  | cons x xs ih =>
    by_cases hxl : x ≤ m
    · simp only [List.filter_cons, decide_eq_true_eq, hxl, ite_true, List.nodup_cons] at hl
      refine List.nodup_cons.mpr ⟨fun hx => hl.1 (List.mem_filter.mpr ⟨hx, decide_eq_true hxl⟩), ?_⟩
      apply ih hl.2
      by_cases hxh : m ≤ x
      · simp only [List.filter_cons, decide_eq_true_eq, hxh, ite_true, List.nodup_cons] at hh
        exact hh.2
      · simpa [List.filter_cons, hxh] using hh
    · have hxh : m ≤ x := by omega
      simp only [List.filter_cons, decide_eq_true_eq, hxh, ite_true, List.nodup_cons] at hh
      refine List.nodup_cons.mpr ⟨fun hx => hh.1 (List.mem_filter.mpr ⟨hx, decide_eq_true hxh⟩), ?_⟩
      exact ih (by simpa [List.filter_cons, hxl] using hl) hh.2

/-- Proposition 2.3 in absolute alphabets. -/
theorem join_valid {p q : Frame} (hp : p.Primitive) (hq : q.Valid)
    (he : p.hi = q.lo) : (p.join q).Valid := by
  obtain ⟨hl, hh⟩ := join_projections hp hq he
  have hplo := hp.1.1
  have hqhi := hq.1
  refine Frame.valid_of_mem (show p.lo < q.hi by omega)
    (nodup_of_filters (hl ▸ hp.1.nodup) (hh ▸ hq.nodup)) ?_ (join_avoids hp hq he)
  intro x
  change x ∈ (p.join q).word ↔ p.lo ≤ x ∧ x ≤ q.hi
  by_cases hx : x ≤ p.hi
  · have hm : x ∈ (p.join q).word ↔ x ∈ p.word := by
      rw [← hl, List.mem_filter, decide_eq_true_eq, and_iff_left hx]
    rw [hm, hp.1.mem_iff]
    omega
  · have hm : x ∈ (p.join q).word ↔ x ∈ q.word := by
      rw [← hh, List.mem_filter, decide_eq_true_eq, and_iff_left (show p.hi ≤ x by omega)]
    rw [hm, hq.mem_iff]
    omega

private theorem Frame.shift_word (k : Nat) (f : Frame) :
    (f.shift k).word = f.word.map (k + ·) := by
  simp [Frame.shift, Frame.word]

/-- Translation preserves interval permutation and pattern avoidance. -/
theorem shift_valid {f : Frame} (hf : f.Valid) (k : Nat) : (f.shift k).Valid := by
  have hlt := hf.1
  refine Frame.valid_of_mem (show k + f.lo < k + f.hi by omega) ?_ ?_ ?_
  · rw [Frame.shift_word, List.nodup_iff_pairwise_ne, List.pairwise_map]
    exact hf.nodup.imp (fun h he => h (by omega))
  · intro x
    rw [Frame.shift_word, List.mem_map]
    change (∃ y, y ∈ f.word ∧ k + y = x) ↔ k + f.lo ≤ x ∧ x ≤ k + f.hi
    constructor
    · rintro ⟨y, hy, rfl⟩
      have hb := hf.mem_iff.mp hy
      omega
    · intro hx
      exact ⟨x - k, hf.mem_iff.mpr (by omega), by omega⟩
  · rw [Frame.shift_word]
    intro a b c d hac hcb hbd ho
    have hs := ho.map (· - k)
    have hmap : (f.word.map (k + ·)).map (· - k) = f.word := by
      rw [List.map_map]
      have heq : ((· - k) ∘ (k + ·) : Nat → Nat) = id := by
        funext x
        simp
      rw [heq, List.map_id]
    rw [hmap] at hs
    have hbound : ∀ x ∈ [a,b,c,d], k ≤ x := by
      intro x hx
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp (ho.subset hx)
      omega
    have ha := hbound a (by simp)
    have hb := hbound b (by simp)
    have hc := hbound c (by simp)
    have hd := hbound d (by simp)
    exact hf.2.2 (show a - k < c - k by omega) (show c - k < b - k by omega)
      (show b - k < d - k by omega) hs

/-- Standardization of an interval alphabet by subtracting a common offset. -/
def Frame.unshift (k : Nat) (f : Frame) : Frame :=
  ⟨f.lo - k, f.hi - k, f.left.map (· - k), f.middle.map (· - k), f.suffix.map (· - k)⟩

def Frame.suffixBlocks : List Frame → List (List Nat)
  | [] => []
  | p :: ps => suffixBlocks ps ++ [p.suffix]

/-- Absolute value intervals share the endpoint between adjacent factors. -/
def Frame.Factors (lo hi : Nat) : List Frame → Prop
  | [] => lo = hi
  | p :: ps => p.lo = lo ∧ p.Primitive ∧ Factors p.hi hi ps

def Frame.compose : List Frame → Frame
  | [] => ⟨1, 1, [], [], []⟩
  | [p] => p
  | p :: q :: ps => p.join (compose (q :: ps))

theorem compose_suffix (ps : List Frame) :
    (Frame.compose ps).suffix = (Frame.suffixBlocks ps).flatten := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    cases ps with
    | nil => simp [Frame.compose, Frame.suffixBlocks]
    | cons q qs =>
      change (Frame.compose (q :: qs)).suffix ++ p.suffix =
        (Frame.suffixBlocks (p :: q :: qs)).flatten
      rw [ih]
      simp [Frame.suffixBlocks]

/-- Every letter of an earlier suffix block exceeds every letter of a later one. -/
theorem suffix_blocks_decreasing {lo hi : Nat} {ps : List Frame}
    (hs : Frame.Factors lo hi ps) :
    (Frame.suffixBlocks ps).Pairwise (fun u v => ∀ x ∈ u, ∀ y ∈ v, y < x) := by
  have bounds {lo hi : Nat} {ps : List Frame} (hs : Frame.Factors lo hi ps) :
      ∀ block ∈ Frame.suffixBlocks ps, ∀ x ∈ block, lo < x := by
    induction ps generalizing lo with
    | nil => simp [Frame.suffixBlocks]
    | cons p ps ih =>
      obtain ⟨he, hp, hs⟩ := hs
      intro block hb x hx
      simp only [Frame.suffixBlocks, List.mem_append, List.mem_singleton] at hb
      rcases hb with hb | rfl
      · exact he ▸ Nat.lt_trans hp.1.1 (ih hs block hb x hx)
      · exact he ▸ (hp.1.interior x (by simp [hx])).1
  induction ps generalizing lo with
  | nil => exact List.Pairwise.nil
  | cons p ps ih =>
    obtain ⟨_, hp, hs⟩ := hs
    apply List.pairwise_append.mpr
    refine ⟨ih hs, by simp, ?_⟩
    intro u hu v hv x hx y hy
    have hv' : v = p.suffix := by simpa using hv
    subst v
    exact Nat.lt_trans (hp.1.interior y (by simp [hy])).2 (bounds hs u hu x hx)

theorem compose_valid {lo hi : Nat} {ps : List Frame}
    (hs : Frame.Factors lo hi ps) (hne : ps ≠ []) :
    (Frame.compose ps).Valid ∧ (Frame.compose ps).lo = lo ∧
      (Frame.compose ps).hi = hi ∧ (Frame.compose ps).distance = ps.length := by
  induction ps generalizing lo with
  | nil => contradiction
  | cons p ps ih =>
    obtain ⟨hlo, hp, hs⟩ := hs
    cases ps with
    | nil =>
      exact ⟨hp.1, hlo, hs, by simp [Frame.compose, Frame.distance, hp.2]⟩
    | cons q qs =>
      obtain ⟨hv, hl, hh, hd⟩ := ih hs (by simp)
      refine ⟨join_valid hp hv hl.symm, hlo, hh, ?_⟩
      change ((Frame.compose (q :: qs)).middle.length + 1) + 1 = _
      rw [show (Frame.compose (q :: qs)).middle.length + 1 = (q :: qs).length from hd]
      rfl

private theorem factors_exist {f : Frame} (hf : f.Valid) :
    ∃ ps, Frame.Factors f.lo f.hi ps ∧ Frame.compose ps = f := by
  generalize hk : f.middle.length = k
  induction k using Nat.strongRecOn generalizing f with
  | ind k ih =>
    cases hm : f.middle with
    | nil => exact ⟨[f], ⟨rfl, ⟨hf, hm⟩, rfl⟩, rfl⟩
    | cons m rest =>
      obtain ⟨hp, hq⟩ := split_valid hf hm
      have hlen : ((f.split m rest).2).middle.length < k := by
        change rest.length < k
        rw [hm] at hk
        simp only [List.length_cons] at hk
        omega
      obtain ⟨ps, hs, hc⟩ := ih _ hlen hq rfl
      cases ps with
      | nil =>
        have hlt := hq.1
        change (f.split m rest).2.lo = (f.split m rest).2.hi at hs
        omega
      | cons q qs =>
        refine ⟨(f.split m rest).1 :: q :: qs, ⟨rfl, hp, hs⟩, ?_⟩
        change (f.split m rest).1.join (Frame.compose (q :: qs)) = f
        rw [hc]
        exact split_reconstruct hf hm

private theorem factors_unique {lo hi : Nat} {ps : List Frame}
    (hs : Frame.Factors lo hi ps) {qs : List Frame} (ht : Frame.Factors lo hi qs)
    (he : Frame.compose ps = Frame.compose qs) : ps = qs := by
  induction ps generalizing lo qs with
  | nil =>
    cases qs with
    | nil => rfl
    | cons q qs =>
      obtain ⟨hv, h₁, h₂, _⟩ := compose_valid ht (by simp)
      have hlt := hv.1
      change lo = hi at hs
      omega
  | cons p ps ih =>
    cases qs with
    | nil =>
      obtain ⟨hv, h₁, h₂, _⟩ := compose_valid hs (by simp)
      have hlt := hv.1
      change lo = hi at ht
      omega
    | cons q qs =>
      obtain ⟨_, hp, hs⟩ := hs
      obtain ⟨_, hq, ht⟩ := ht
      cases ps with
      | nil =>
        cases qs with
        | nil =>
          change p = q at he
          exact congrArg (fun f => [f]) he
        | cons r rs =>
          have hm := congrArg Frame.middle he
          simp [Frame.compose, Frame.join, hp.2] at hm
      | cons r rs =>
        cases qs with
        | nil =>
          have hm := congrArg Frame.middle he
          simp [Frame.compose, Frame.join, hq.2] at hm
        | cons t ts =>
          let u := Frame.compose (r :: rs)
          let v := Frame.compose (t :: ts)
          change p.join u = q.join v at he
          have hu := compose_valid hs (by simp)
          have hv := compose_valid ht (by simp)
          obtain ⟨_, _, hpair⟩ := split_unique (f := q.join v) (m := q.hi)
            (rest := v.middle) rfl hp hu.1 hu.2.1.symm he
          have hs' := split_join hq hv.1 hv.2.1.symm
          obtain ⟨hpq, huv⟩ := Prod.mk.inj (hpair.symm.trans hs')
          subst q
          exact congrArg (List.cons p) (ih hs ht huv)

/-- Corollary 2.5. The number of primitive factors is the endpoint distance. -/
theorem factorization {f : Frame} (hf : f.Valid) :
    ∃! ps : List Frame, Frame.Factors f.lo f.hi ps ∧
      Frame.compose ps = f ∧ ps.length = f.distance := by
  obtain ⟨ps, hs, hc⟩ := factors_exist hf
  have hne : ps ≠ [] := by
    intro he
    subst ps
    have hlt := hf.1
    change f.lo = f.hi at hs
    omega
  refine ⟨ps, ⟨hs, hc, ?_⟩, ?_⟩
  · exact ((congrArg Frame.distance hc).symm.trans (compose_valid hs hne).2.2.2).symm
  · intro qs hq
    exact factors_unique hq.1 hs (hq.2.1.trans hc.symm)

/-- The base suffix is the concatenation of the primitive suffixes,
in decreasing value-range order. -/
theorem factorization_suffix {f : Frame} {ps : List Frame}
    (hs : Frame.Factors f.lo f.hi ps) (hc : Frame.compose ps = f) :
    f.suffix = (Frame.suffixBlocks ps).flatten ∧
    (Frame.suffixBlocks ps).Pairwise (fun u v => ∀ x ∈ u, ∀ y ∈ v, y < x) := by
  exact ⟨hc ▸ compose_suffix ps, suffix_blocks_decreasing hs⟩

/-- The distance in the paper counts positions in the original list. -/
theorem distance_eq_index_difference {f : Frame} (hf : f.Valid) :
    f.word.idxOf f.hi - f.word.idxOf f.lo = f.distance := by
  have hleft₁ : f.lo ∉ f.left := fun hx =>
    (Nat.lt_irrefl _) (hf.interior f.lo (by simp [hx])).1
  have hleft₂ : f.hi ∉ f.left := fun hx =>
    (Nat.lt_irrefl _) (hf.interior f.hi (by simp [hx])).2
  have hmid : f.hi ∉ f.middle := fun hx =>
    (Nat.lt_irrefl _) (hf.interior f.hi (by simp [hx])).2
  have hne : f.lo ≠ f.hi := Nat.ne_of_lt hf.1
  simp [Frame.word, Frame.distance, List.idxOf_append_of_notMem, List.idxOf_cons_ne,
    hleft₁, hleft₂, hmid, hne]

/-- Every interval permutation whose minimum precedes its maximum has the
exact prefix/middle/suffix representation used in Definition 2.2. -/
theorem frame_of_word {lo hi : Nat} {w : List Nat}
    (hlt : lo < hi) (hp : w.Perm (List.range' lo (hi + 1 - lo)))
    (ha : Avoids1324 w) (ho : w.idxOf lo < w.idxOf hi) :
    ∃ f : Frame, f.Valid ∧ f.lo = lo ∧ f.hi = hi ∧ f.word = w := by
  have hn := hp.nodup_iff.mpr List.nodup_range'
  have hm : lo ∈ w := hp.mem_iff.mpr (range'_mem.mpr (by omega))
  have hh : hi ∈ w := hp.mem_iff.mpr (range'_mem.mpr (by omega))
  obtain ⟨left, right, rfl⟩ := List.append_of_mem hm
  have hnl : lo ∉ left := by
    intro hx
    exact (List.nodup_append.mp hn).2.2 lo hx lo (by simp) rfl
  have hnh : hi ∉ left := by
    intro hx
    have hiIdx := List.idxOf_append_of_mem (l₂ := lo :: right) hx
    have loIdx := List.idxOf_append_of_notMem (l₂ := lo :: right) hnl
    rw [hiIdx, loIdx, List.idxOf_cons_self, Nat.add_zero] at ho
    have hiLt := List.idxOf_lt_length_of_mem hx
    omega
  have hr : hi ∈ right := by
    simpa [hnh, Nat.ne_of_gt hlt] using hh
  obtain ⟨middle, suffix, rfl⟩ := List.append_of_mem hr
  exact ⟨⟨lo, hi, left, middle, suffix⟩, ⟨hlt, hp, ha⟩, rfl, rfl, rfl⟩

end GilLopezWeiner
