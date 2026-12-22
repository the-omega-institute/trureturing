/- GID: D5/S3/Combinatorics/Graph/OneBendUniversal/CanonicalBook
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/OneBendUniversal/CanonicalBook
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Canonical contour insertions give simultaneous noncrossing book layouts. -/

/- Source: Hazel Everett, Sylvain Lazard, Giuseppe Liotta and Stephen Wismath,
Small Universal Point Sets for Planar Graphs, DOI 10.1007/s00454-009-9149-3,
and the Lean4Human 84F0 target, frozen at 222c809fa7c5dc3337995337edeaf426aa7655e5.
The independently checked construction is credited to the authors and the public
Lean4Human issue 2 discussion; original Lean contributions also remain available
under CC BY 4.0 in the pinned 84F0 research checkpoint. -/

import Mathlib.Tactic
import D5.S3.Combinatorics.Graph.OneBendUniversal.RankLayouts
import D5.S3.Combinatorics.Graph.OneBendUniversal.External.ShiftAlgorithm

open OneBendTarget

namespace MonotoneBook

structure Arc where
  left : ℕ
  mark : ℕ
  right : ℕ
  deriving DecidableEq

def Proper (a : Arc) : Prop := a.left < a.mark ∧ a.mark < a.right

def Ordered (a b : Arc) : Prop :=
  (b.left ≤ a.left ∨ a.mark < b.left) ∧
  (b.right ≤ a.right ∨ a.right < b.mark)

def Compatible (a b : Arc) : Prop :=
  a.mark ≠ b.mark ∧ (a.mark < b.mark → Ordered a b) ∧
    (b.mark < a.mark → Ordered b a)

def Visible (a : Arc) (x : ℕ) : Prop := x ≤ a.mark ∨ a.right ≤ x

def shift (pivot gap x : ℕ) : ℕ := if x ≤ pivot then x else x + gap

def shiftArc (pivot gap : ℕ) (a : Arc) : Arc :=
  ⟨shift pivot gap a.left, shift pivot gap a.mark, shift pivot gap a.right⟩

def firstArc (pivot : ℕ) : Arc := ⟨pivot,pivot+1,pivot+2⟩

def outgoing (pivot gap x : ℕ) : Arc := ⟨pivot+2,pivot+gap-x,x+gap⟩

theorem shift_mono (pivot gap : ℕ) : StrictMono (shift pivot gap) := by
  intro a b h
  unfold shift
  split_ifs <;> omega

theorem shift_le_iff (pivot gap a b : ℕ) :
    shift pivot gap a ≤ shift pivot gap b ↔ a ≤ b :=
  (shift_mono pivot gap).le_iff_le

theorem shift_lt_iff (pivot gap a b : ℕ) :
    shift pivot gap a < shift pivot gap b ↔ a < b :=
  (shift_mono pivot gap).lt_iff_lt

theorem shift_proper {a : Arc} (h : Proper a) (pivot gap : ℕ) :
    Proper (shiftArc pivot gap a) := by
  simpa [Proper,shiftArc,shift_lt_iff] using h

theorem compatible_symm {a b : Arc} (h : Compatible a b) : Compatible b a := by
  exact ⟨h.1.symm,h.2.2,h.2.1⟩

theorem shift_compatible {a b : Arc} (h : Compatible a b) (pivot gap : ℕ) :
    Compatible (shiftArc pivot gap a) (shiftArc pivot gap b) := by
  unfold Compatible Ordered at *
  simp [shiftArc, (shift_mono pivot gap).injective.eq_iff, shift_lt_iff, shift_le_iff] at *
  exact h

theorem shift_visible {a : Arc} {x : ℕ} (h : Visible a x) (pivot gap : ℕ) :
    Visible (shiftArc pivot gap a) (shift pivot gap x) := by
  simpa [Visible,shiftArc,shift_le_iff] using h

theorem first_proper (pivot : ℕ) : Proper (firstArc pivot) := by
  simp [Proper,firstArc]

theorem outgoing_proper {pivot gap x : ℕ} (hx : pivot < x) (hgap : x+2 < gap) :
    Proper (outgoing pivot gap x) := by
  unfold Proper outgoing
  simp only
  omega

theorem old_first_compatible {a : Arc} {pivot gap : ℕ} (ha : Proper a)
    (hv : Visible a pivot) (hm : a.mark ≠ pivot) (hg : 2 < gap) :
    Compatible (shiftArc pivot gap a) (firstArc pivot) := by
  rcases a with ⟨l,m,r⟩
  simp only [Proper,Visible] at ha hv
  unfold Compatible Ordered shiftArc firstArc shift at *
  dsimp at *
  split_ifs <;> omega

theorem old_outgoing_compatible {a : Arc} {pivot gap x : ℕ} (ha : Proper a)
    (hv₁ : Visible a pivot) (hv₂ : Visible a x)
    (hm₁ : a.mark ≠ pivot) (hm₂ : a.mark ≠ x)
    (hx : pivot < x) (hg : x+2 < gap) :
    Compatible (shiftArc pivot gap a) (outgoing pivot gap x) := by
  rcases a with ⟨l,m,r⟩
  simp only [Proper,Visible] at ha hv₁ hv₂
  unfold Compatible Ordered shiftArc outgoing shift at *
  dsimp at *
  split_ifs <;> omega

theorem first_outgoing_compatible {pivot gap x : ℕ}
    (hg : x+2 < gap) : Compatible (firstArc pivot) (outgoing pivot gap x) := by
  unfold Compatible Ordered firstArc outgoing
  dsimp
  omega

theorem outgoing_compatible {pivot gap x y : ℕ}
    (hg₁ : x+2 < gap) (hg₂ : y+2 < gap) (hne : x ≠ y) :
    Compatible (outgoing pivot gap x) (outgoing pivot gap y) := by
  unfold Compatible Ordered outgoing
  dsimp
  omega

theorem new_visible_old {a : Arc} {pivot gap : ℕ} (hv : Visible a pivot)
    (hne : a.mark ≠ pivot) (hg : 2 < gap) :
    Visible (shiftArc pivot gap a) (pivot+2) := by
  unfold Visible shiftArc shift at *
  dsimp at *
  split_ifs <;> omega

theorem new_visible_first (pivot : ℕ) : Visible (firstArc pivot) (pivot+2) := by
  simp [Visible,firstArc]

theorem new_visible_outgoing {pivot gap x : ℕ} (hg : x+2 < gap) :
    Visible (outgoing pivot gap x) (pivot+2) := by
  unfold Visible outgoing
  dsimp
  omega

theorem survivor_visible_first {pivot gap w : ℕ} :
    Visible (firstArc pivot) (shift pivot gap w) := by
  unfold Visible firstArc shift
  dsimp
  split_ifs <;> omega

theorem survivor_visible_outgoing {pivot gap x w : ℕ}
    (hg : x+2 < gap) (hs : w ≤ pivot ∨ x ≤ w) :
    Visible (outgoing pivot gap x) (shift pivot gap w) := by
  unfold Visible outgoing shift
  dsimp
  split_ifs <;> omega

end MonotoneBook

namespace MonotoneBook

open OneBendLines

def arcOf {n : ℕ} (p : Fin n → ℕ) (m : Sym2 (Fin n) → ℕ) (i j : Fin n) : Arc :=
  ⟨min (p i) (p j), m s(i,j), max (p i) (p j)⟩

theorem arcOf_swap {n : ℕ} (p : Fin n → ℕ) (m : Sym2 (Fin n) → ℕ) (i j : Fin n) :
    arcOf p m j i = arcOf p m i j := by
  simp [arcOf,min_comm,max_comm,Sym2.eq_swap]

private theorem proper_of_layout {n : ℕ} {G : SimpleGraph (Fin n)}
    {p : Fin n → ℕ} {m : Sym2 (Fin n) → ℕ} (h : MarkedLayout G p m)
    {i j : Fin n} (ha : G.Adj i j) : Proper (arcOf p m i j) := h.2.1 i j ha

private theorem compatible_of_layout {n : ℕ} {G : SimpleGraph (Fin n)}
    {p : Fin n → ℕ} {m : Sym2 (Fin n) → ℕ} (h : MarkedLayout G p m)
    {i j u w : Fin n} (ha : G.Adj i j) (hb : G.Adj u w) (hne : s(i,j) ≠ s(u,w)) :
    Compatible (arcOf p m i j) (arcOf p m u w) := by
  exact ⟨h.2.2.2.1 i j u w ha hb hne, h.2.2.2.2 i j u w ha hb hne,
    h.2.2.2.2 u w i j hb ha hne.symm⟩

def VisibleAt {n : ℕ} (G : SimpleGraph (Fin n)) (p : Fin n → ℕ)
    (m : Sym2 (Fin n) → ℕ) (x : Fin n) : Prop :=
  ∀ i j, G.Adj i j → Visible (arcOf p m i j) (p x)

def insertPos {n : ℕ} (p : Fin n → ℕ) (v pivot : Fin n) (gap : ℕ) (i : Fin n) : ℕ :=
  if i = v then p pivot + 2 else shift (p pivot) gap (p i)

def newMark (u gap x : ℕ) : ℕ := if x = u then u+1 else u+gap-x

def insertMark {n : ℕ} (p : Fin n → ℕ) (m : Sym2 (Fin n) → ℕ)
    (v pivot : Fin n) (gap : ℕ) : Sym2 (Fin n) → ℕ :=
  Sym2.lift ⟨fun i j => if i = v then newMark (p pivot) gap (p j)
    else if j = v then newMark (p pivot) gap (p i)
    else shift (p pivot) gap (m s(i,j)), by
      intro i j
      by_cases hi : i = v <;> by_cases hj : j = v
      · subst i; subst j; rfl
      · simp [hi,hj]
      · simp [hi,hj]
      · simp [hi,hj,Sym2.eq_swap]⟩

private theorem insert_mark_value {n : ℕ} (p : Fin n → ℕ) (m : Sym2 (Fin n) → ℕ)
    (v pivot : Fin n) (gap : ℕ) (i j : Fin n) :
    insertMark p m v pivot gap s(i,j) =
      if i = v then newMark (p pivot) gap (p j)
      else if j = v then newMark (p pivot) gap (p i)
      else shift (p pivot) gap (m s(i,j)) := rfl

def newArc (u gap x : ℕ) : Arc :=
  if x = u then firstArc u else outgoing u gap x

private theorem shift_min (u g a b : ℕ) :
    min (shift u g a) (shift u g b) = shift u g (min a b) := by
  rcases le_total a b with h|h
  · rw [min_eq_left ((shift_mono u g).monotone h),min_eq_left h]
  · rw [min_eq_right ((shift_mono u g).monotone h),min_eq_right h]

private theorem shift_max (u g a b : ℕ) :
    max (shift u g a) (shift u g b) = shift u g (max a b) := by
  rcases le_total a b with h|h
  · rw [max_eq_right ((shift_mono u g).monotone h),max_eq_right h]
  · rw [max_eq_left ((shift_mono u g).monotone h),max_eq_left h]

theorem insert_old_arc {n : ℕ} (p : Fin n → ℕ) (m : Sym2 (Fin n) → ℕ)
    (v pivot : Fin n) (gap : ℕ) {i j : Fin n} (hi : i ≠ v) (hj : j ≠ v) :
    arcOf (insertPos p v pivot gap) (insertMark p m v pivot gap) i j =
      shiftArc (p pivot) gap (arcOf p m i j) := by
  simp [arcOf,insertPos,insert_mark_value,hi,hj,shiftArc,shift_min,shift_max]

theorem insert_new_arc {n : ℕ} (p : Fin n → ℕ) (m : Sym2 (Fin n) → ℕ)
    (v pivot : Fin n) (gap : ℕ) {w : Fin n} (hw : w ≠ v)
    (hle : p pivot ≤ p w) (hg : 2 < gap) :
    arcOf (insertPos p v pivot gap) (insertMark p m v pivot gap) v w =
      newArc (p pivot) gap (p w) := by
  by_cases he : p w = p pivot
  · simp [arcOf,insertPos,insert_mark_value,hw,newArc,newMark,he,shift,firstArc]
  · have hlt : p pivot < p w := lt_of_le_of_ne hle (Ne.symm he)
    have hle' : p pivot+2 ≤ p w+gap := by omega
    simp [arcOf,insertPos,insert_mark_value,hw,newArc,newMark,he,shift,
      Nat.not_le.mpr hlt,outgoing,min_eq_left hle',max_eq_right hle']

private theorem insert_pos_injective {n : ℕ} {p : Fin n → ℕ} (hp : Function.Injective p)
    (v pivot : Fin n) (gap : ℕ) (hg : 2 < gap) :
    Function.Injective (insertPos p v pivot gap) := by
  intro i j hij
  by_cases hi : i = v <;> by_cases hj : j = v
  · exact hi.trans hj.symm
  · simp [insertPos,hi,hj,shift] at hij
    split_ifs at hij <;> omega
  · simp [insertPos,hi,hj,shift] at hij
    split_ifs at hij <;> omega
  · simp only [insertPos,hi,hj,ite_false] at hij
    exact hp ((shift_mono _ _).injective hij)

private theorem new_proper {u gap x : ℕ} (hx : u ≤ x) (hg : x+2 < gap) :
    Proper (newArc u gap x) := by
  unfold newArc
  split_ifs with he
  · exact first_proper u
  · exact outgoing_proper (lt_of_le_of_ne hx (Ne.symm he)) hg

private theorem old_new_compatible {a : Arc} {u gap x : ℕ}
    (ha : Proper a) (hu : Visible a u) (hv : Visible a x)
    (hm₁ : a.mark ≠ u) (hm₂ : a.mark ≠ x) (hx : u ≤ x) (hg : x+2 < gap) :
    Compatible (shiftArc u gap a) (newArc u gap x) := by
  unfold newArc
  split_ifs with he
  · apply old_first_compatible ha hu hm₁
    omega
  · exact old_outgoing_compatible ha hu hv hm₁ hm₂ (lt_of_le_of_ne hx (Ne.symm he)) hg

private theorem new_new_compatible {u gap x y : ℕ} (hx : x+2 < gap) (hy : y+2 < gap)
    (hne : x ≠ y) : Compatible (newArc u gap x) (newArc u gap y) := by
  unfold newArc
  split_ifs with ex ey ey
  · exact False.elim (hne (ex.trans ey.symm))
  · exact first_outgoing_compatible hy
  · exact compatible_symm (first_outgoing_compatible hx)
  · exact outgoing_compatible hx hy hne

private theorem shift_not_new {u gap x : ℕ} (hg : 2 < gap) :
    shift u gap x ≠ u+2 := by
  unfold shift
  split_ifs <;> omega

private theorem new_mark_in_gap {u gap x : ℕ} (hg : x+2 < gap) :
    u < (newArc u gap x).mark ∧ (newArc u gap x).mark ≤ u+gap := by
  unfold newArc firstArc outgoing
  split_ifs <;> dsimp <;> omega

private theorem new_mark_not_vertex {u gap x w : ℕ} (hg : x+2 < gap) :
    shift u gap w ≠ (newArc u gap x).mark := by
  obtain ⟨h₁,h₂⟩ := new_mark_in_gap (u := u) hg
  unfold shift
  split_ifs <;> omega

private theorem new_mark_not_new_vertex {u gap x : ℕ} (hg : x+2 < gap) :
    u+2 ≠ (newArc u gap x).mark := by
  unfold newArc firstArc outgoing
  split_ifs <;> dsimp <;> omega

private theorem classify_inserted_arc {n : ℕ} (G H : SimpleGraph (Fin n))
    (p : Fin n → ℕ) (m : Sym2 (Fin n) → ℕ) (v pivot : Fin n) (gap : ℕ)
    (hg : 2 < gap) (hold : ∀ i j, H.Adj i j → i ≠ v → j ≠ v → G.Adj i j)
    (hneighbors : ∀ w, H.Adj v w → p pivot ≤ p w) :
    ∀ i j, H.Adj i j →
      (G.Adj i j ∧ i ≠ v ∧ j ≠ v ∧
        arcOf (insertPos p v pivot gap) (insertMark p m v pivot gap) i j = shiftArc (p pivot) gap (arcOf p m i j)) ∨
      ∃ w, H.Adj v w ∧ s(i,j) = s(v,w) ∧
        arcOf (insertPos p v pivot gap) (insertMark p m v pivot gap) i j = newArc (p pivot) gap (p w) := by
  intro i j ha
  by_cases hi : i = v
  · subst i
    exact Or.inr ⟨j,ha,rfl,insert_new_arc p m v pivot gap ha.ne.symm (hneighbors j ha) hg⟩
  · by_cases hj : j = v
    · subst j
      refine Or.inr ⟨i,ha.symm,Sym2.eq_swap,?_⟩
      rw [arcOf_swap]
      exact insert_new_arc p m v pivot gap hi (hneighbors i ha.symm) hg
    · exact Or.inl ⟨hold i j ha hi hj,hi,hj,insert_old_arc p m v pivot gap hi hj⟩

/-- The graph update adds only edges incident to a previously isolated vertex. The new
neighbors are visible before insertion, and the pivot is their leftmost site. -/
theorem insert_marked_layout {n : ℕ} (G H : SimpleGraph (Fin n))
    (p : Fin n → ℕ) (m : Sym2 (Fin n) → ℕ) (h : MarkedLayout G p m)
    (v pivot : Fin n) (gap : ℕ) (hgap : ∀ i, p i+2 < gap)
    (hold : ∀ i j, H.Adj i j → i ≠ v → j ≠ v → G.Adj i j)
    (hneighbor : ∀ w, H.Adj v w → p pivot ≤ p w ∧ VisibleAt G p m w)
    (hvisible : VisibleAt G p m pivot) :
    MarkedLayout H (insertPos p v pivot gap) (insertMark p m v pivot gap) := by
  let p' := insertPos p v pivot gap
  let m' := insertMark p m v pivot gap
  have hg : 2 < gap := by have := hgap pivot; omega
  have hclass := classify_inserted_arc G H p m v pivot gap hg hold
    (fun w hw => (hneighbor w hw).1)
  have hproper : ∀ i j, H.Adj i j → Proper (arcOf p' m' i j) := by
    intro i j ha
    rcases hclass i j ha with ⟨ho,hi,hj,he⟩ | ⟨w,hw,he,he'⟩
    · rw [he]
      exact shift_proper (proper_of_layout h ho) _ _
    · rw [he']
      exact new_proper (hneighbor w hw).1 (hgap w)
  have hno : ∀ i j, H.Adj i j → ∀ k, p' k ≠ (arcOf p' m' i j).mark := by
    intro i j ha k
    rcases hclass i j ha with ⟨ho,hi,hj,he⟩ | ⟨w,hw,he,he'⟩
    · rw [he]
      by_cases hk : k = v
      · simp only [p',insertPos,hk,ite_true,shiftArc,arcOf]
        exact (shift_not_new (x := m s(i,j)) hg).symm
      · simp only [p',insertPos,hk,ite_false,shiftArc,arcOf]
        exact fun hEq => h.2.2.1 i j ho k ((shift_mono _ _).injective hEq)
    · rw [he']
      by_cases hk : k = v
      · simp only [p',insertPos,hk,ite_true]
        exact new_mark_not_new_vertex (hgap w)
      · simp only [p',insertPos,hk,ite_false]
        exact new_mark_not_vertex (hgap w)
  have hcompat : ∀ i j a b, H.Adj i j → H.Adj a b → s(i,j) ≠ s(a,b) →
      Compatible (arcOf p' m' i j) (arcOf p' m' a b) := by
    intro i j a b hij hab hne
    rcases hclass i j hij with ⟨ho,hi,hj,he⟩ | ⟨w,hw,hew,he⟩ <;>
      rcases hclass a b hab with ⟨ho',ha,hb,he'⟩ | ⟨z,hz,hez,he'⟩ <;> rw [he,he']
    · exact shift_compatible (compatible_of_layout h ho ho' hne) _ _
    · exact old_new_compatible (proper_of_layout h ho) (hvisible i j ho)
        ((hneighbor z hz).2 i j ho) (h.2.2.1 i j ho pivot).symm
        (h.2.2.1 i j ho z).symm (hneighbor z hz).1 (hgap z)
    · exact compatible_symm (old_new_compatible (proper_of_layout h ho') (hvisible a b ho')
        ((hneighbor w hw).2 a b ho') (h.2.2.1 a b ho' pivot).symm
        (h.2.2.1 a b ho' w).symm (hneighbor w hw).1 (hgap w))
    · apply new_new_compatible (hgap w) (hgap z)
      intro heq
      have hzw : w = z := h.1 heq
      subst z
      exact hne (hew.trans hez.symm)
  exact ⟨insert_pos_injective h.1 v pivot gap hg,hproper,hno,
      fun i j a b hij hab hne => (hcompat i j a b hij hab hne).1,
      fun i j a b hij hab hne hl => (hcompat i j a b hij hab hne).2.1 hl⟩

/-- The new outer-contour vertex is visible to the upper page. Old contour
vertices outside the interval spanned by the new neighbors remain visible. -/
theorem insertion_preserves_visibility {n : ℕ} (G H : SimpleGraph (Fin n))
    (p : Fin n → ℕ) (m : Sym2 (Fin n) → ℕ) (h : MarkedLayout G p m)
    (v pivot : Fin n) (gap : ℕ) (hgap : ∀ i, p i+2 < gap)
    (hold : ∀ i j, H.Adj i j → i ≠ v → j ≠ v → G.Adj i j)
    (hneighbor : ∀ w, H.Adj v w → p pivot ≤ p w)
    (hvisible : VisibleAt G p m pivot) :
    VisibleAt H (insertPos p v pivot gap) (insertMark p m v pivot gap) v ∧
      ∀ w, w ≠ v → VisibleAt G p m w →
        (∀ x, H.Adj v x → p w ≤ p pivot ∨ p x ≤ p w) →
        VisibleAt H (insertPos p v pivot gap) (insertMark p m v pivot gap) w := by
  have hg : 2 < gap := by have := hgap pivot; omega
  have hclass := classify_inserted_arc G H p m v pivot gap hg hold hneighbor
  constructor
  · intro i j hij
    rcases hclass i j hij with ⟨ho,hi,hj,he⟩ | ⟨x,hx,he,he'⟩
    · rw [he]
      simp only [insertPos,ite_true]
      exact new_visible_old (hvisible i j ho) (h.2.2.1 i j ho pivot).symm hg
    · rw [he']
      simp only [insertPos,ite_true]
      unfold newArc
      split_ifs
      · exact new_visible_first _
      · exact new_visible_outgoing (hgap x)
  · intro w hw hprev houtside i j hij
    rcases hclass i j hij with ⟨ho,hi,hj,he⟩ | ⟨x,hx,he,he'⟩
    · rw [he]
      simp only [insertPos,hw,ite_false]
      exact shift_visible (hprev i j ho) _ _
    · rw [he']
      simp only [insertPos,hw,ite_false]
      unfold newArc
      split_ifs
      · exact survivor_visible_first
      · exact survivor_visible_outgoing (hgap x) (houtside x hx)

end MonotoneBook

namespace MonotoneBook

open OneBendLines

def prefixGraph {n : ℕ} (T : SimpleGraph (Fin n)) (k : ℕ) : SimpleGraph (Fin n) where
  Adj i j := T.Adj i j ∧ i.val ≤ k ∧ j.val ≤ k
  symm := ⟨by
    intro i j h
    exact ⟨h.1.symm,h.2.2,h.2.1⟩⟩
  loopless := ⟨by
    intro i h
    exact h.1.ne rfl⟩

structure ContourState {n : ℕ} (T : SimpleGraph (Fin n)) (k : ℕ) (contour : List (Fin n)) where
  p : Fin n → ℕ
  marks : Sym2 (Fin n) → ℕ
  layout : MarkedLayout (prefixGraph T k) p marks
  active : ∀ x ∈ contour, x.val ≤ k
  ordered : contour.Pairwise (fun a b => p a < p b)
  visible : ∀ x ∈ contour, VisibleAt (prefixGraph T k) p marks x

private theorem prefix_zero_no_edges {n : ℕ} (T : SimpleGraph (Fin n)) (i j : Fin n) :
    ¬ (prefixGraph T 0).Adj i j := by
  rintro ⟨ha,hi,hj⟩
  exact ha.ne (Fin.ext (by omega))

def initialState {n : ℕ} (T : SimpleGraph (Fin n)) (hn : 0 < n) :
    ContourState T 0 [⟨0,hn⟩] := by
  let p : Fin n → ℕ := Fin.val
  let m : Sym2 (Fin n) → ℕ := fun _ => 0
  have hno := prefix_zero_no_edges T
  refine ⟨p,m,⟨Fin.val_injective,?_,?_,?_,?_⟩,?_,List.pairwise_singleton _ _,?_⟩
  · intro i j h
    exact (hno i j h).elim
  · intro i j h
    exact (hno i j h).elim
  · intro i j a b h
    exact (hno i j h).elim
  · intro i j a b h
    exact (hno i j h).elim
  · intro x hx
    simp only [List.mem_singleton] at hx
    simp [hx]
  · intro x hx i j h
    exact (hno i j h).elim

private theorem last_le {n : ℕ} {p : Fin n → ℕ} {L : List (Fin n)} {a w : Fin n}
    (h : (L ++ [a]).Pairwise (fun x y => p x < p y)) (hw : w ∈ L ++ [a]) :
    p w ≤ p a := by
  rcases List.mem_append.mp hw with hw|hw
  · exact ((List.pairwise_append.mp h).2.2 w hw a (by simp)).le
  · simp only [List.mem_singleton] at hw
    rw [hw]

private theorem head_le {n : ℕ} {p : Fin n → ℕ} {R : List (Fin n)} {x w : Fin n}
    (h : R.Pairwise (fun a b => p a < p b)) (hx : x ∈ R.take 1) (hw : w ∈ R) :
    p x ≤ p w := by
  cases R with
  | nil => simp at hx
  | cons y ys =>
    simp only [List.take_succ_cons,List.take_zero,List.mem_singleton] at hx
    subst x
    rcases List.mem_cons.mp hw with he|hm
    · simp [he]
    · exact ((List.pairwise_cons.mp h).1 w hm).le

private theorem prefix_step_old {n k : ℕ} (T : SimpleGraph (Fin n)) (hk : k+1 < n)
    (i j : Fin n) (ha : (prefixGraph T (k+1)).Adj i j)
    (hi : i ≠ ⟨k+1,hk⟩) (hj : j ≠ ⟨k+1,hk⟩) : (prefixGraph T k).Adj i j := by
  have hi' : i.val ≠ k+1 := fun e => hi (Fin.ext e)
  have hj' : j.val ≠ k+1 := fun e => hj (Fin.ext e)
  exact ⟨ha.1,by have := ha.2.1; omega,by have := ha.2.2; omega⟩

/-- Inserting the next vertex in the contour, discarding an open interval of
old contour vertices. Every new neighbor is the pivot, a discarded vertex,
or the first surviving vertex to the right. -/
def contourStep {n : ℕ} (T : SimpleGraph (Fin n)) {k : ℕ} (hk : k+1 < n)
    (L D R : List (Fin n)) (pivot : Fin n)
    (st : ContourState T k ((L ++ [pivot]) ++ (D ++ R)))
    (hn : ∀ w : Fin n, w.val ≤ k → T.Adj ⟨k+1,hk⟩ w →
      w = pivot ∨ w ∈ D ∨ w ∈ R.take 1) :
    ContourState T (k+1) ((L ++ [pivot]) ++ (⟨k+1,hk⟩ :: R)) := by
  classical
  let v : Fin n := ⟨k+1,hk⟩
  let l := L ++ [pivot]
  let g := prefixGraph T k
  let g' := prefixGraph T (k+1)
  let gap := (Finset.univ : Finset (Fin n)).sup st.p + 3
  let p' := insertPos st.p v pivot gap
  let m' := insertMark st.p st.marks v pivot gap
  have hgap (i : Fin n) : st.p i+2 < gap := by
    dsimp [gap]
    have := Finset.le_sup (f := st.p) (Finset.mem_univ i)
    omega
  have hpivot : pivot ∈ l := by simp [l]
  obtain ⟨hl,hrest,hcross⟩ := List.pairwise_append.mp st.ordered
  obtain ⟨hd,hr,hDR⟩ := List.pairwise_append.mp hrest
  have memleft {w : Fin n} (hw : w ∈ l) : w ∈ l ++ (D ++ R) := List.mem_append_left _ hw
  have memrest {w : Fin n} (hw : w ∈ D ++ R) : w ∈ l ++ (D ++ R) := List.mem_append_right _ hw
  have memright {w : Fin n} (hw : w ∈ R) : w ∈ l ++ (D ++ R) := memrest (List.mem_append_right _ hw)
  have memdrop {w : Fin n} (hw : w ∈ D) : w ∈ l ++ (D ++ R) := memrest (List.mem_append_left _ hw)
  have oldNe {w : Fin n} (hw : w ∈ l ++ (D ++ R)) : w ≠ v := by
    intro he
    have := st.active w hw
    rw [he] at this
    dsimp [v] at this
    omega
  have hold : ∀ i j, g'.Adj i j → i ≠ v → j ≠ v → g.Adj i j := prefix_step_old T hk
  have classify {w : Fin n} (h : g'.Adj v w) : w = pivot ∨ w ∈ D ∨ w ∈ R.take 1 := by
    have hneq : w.val ≠ k+1 := fun e => h.1.ne (Fin.ext e.symm)
    have hle : w.val ≤ k := by have := h.2.2; omega
    exact hn w hle h.1
  have hneighbors : ∀ w, g'.Adj v w → st.p pivot ≤ st.p w ∧ VisibleAt g st.p st.marks w := by
    intro w hw
    rcases classify hw with he|hd'|hr'
    · subst w
      exact ⟨le_rfl,st.visible pivot (memleft hpivot)⟩
    · exact ⟨(hcross pivot hpivot w (List.mem_append_left _ hd')).le, st.visible w (memdrop hd')⟩
    · have hm := List.mem_of_mem_take hr'
      exact ⟨(hcross pivot hpivot w (List.mem_append_right _ hm)).le,st.visible w (memright hm)⟩
  have hvpivot := st.visible pivot (memleft hpivot)
  have hlayout := insert_marked_layout g g' st.p st.marks st.layout v pivot gap hgap hold hneighbors hvpivot
  obtain ⟨hvnew,hvold⟩ := insertion_preserves_visibility g g' st.p st.marks st.layout v pivot gap hgap hold
    (fun w hw => (hneighbors w hw).1) hvpivot
  have hleftpos : ∀ w ∈ l, st.p w ≤ st.p pivot := fun w hw => last_le hl hw
  have hrightpos : ∀ w ∈ R, st.p pivot < st.p w :=
    fun w hw => hcross pivot hpivot w (List.mem_append_right _ hw)
  have oldPos {w : Fin n} (hw : w ∈ l ++ (D ++ R)) :
      p' w = shift (st.p pivot) gap (st.p w) := by simp [p',insertPos,oldNe hw]
  have left_new (w : Fin n) (hw : w ∈ l) : p' w < p' v := by
    rw [oldPos (memleft hw)]
    simp [p',insertPos,shift,hleftpos w hw]
    have := hleftpos w hw
    omega
  have new_right (w : Fin n) (hw : w ∈ R) : p' v < p' w := by
    rw [oldPos (memright hw)]
    simp [p',insertPos,shift,Nat.not_le.mpr (hrightpos w hw)]
    have := hrightpos w hw
    omega
  refine ⟨p',m',hlayout,?_,?_,?_⟩
  · intro w hw
    rcases List.mem_append.mp hw with hL|hrest'
    · exact Nat.le_succ_of_le (st.active w (memleft hL))
    · rcases List.mem_cons.mp hrest' with rfl|hR
      · exact le_rfl
      · exact Nat.le_succ_of_le (st.active w (memright hR))
  · apply List.pairwise_append.mpr
    refine ⟨?_,?_,?_⟩
    · apply hl.imp_of_mem
      intro a b ha hb hab
      rw [oldPos (memleft ha),oldPos (memleft hb)]
      exact shift_mono _ _ hab
    · apply List.pairwise_cons.mpr
      refine ⟨new_right,?_⟩
      apply hr.imp_of_mem
      intro a b ha hb hab
      rw [oldPos (memright ha),oldPos (memright hb)]
      exact shift_mono _ _ hab
    · intro a ha b hb
      rcases List.mem_cons.mp hb with rfl|hb'
      · exact left_new a ha
      · rw [oldPos (memleft ha),oldPos (memright hb')]
        exact shift_mono _ _ (hcross a ha b (List.mem_append_right _ hb'))
  · intro w hw
    rcases List.mem_append.mp hw with hL|hrest'
    · exact hvold w (oldNe (memleft hL)) (st.visible w (memleft hL))
        (fun _ _ => Or.inl (hleftpos w hL))
    · rcases List.mem_cons.mp hrest' with rfl|hR
      · exact hvnew
      · refine hvold w (oldNe (memright hR)) (st.visible w (memright hR)) ?_
        intro x hx
        right
        rcases classify hx with rfl|hD'|hR'
        · exact (hrightpos w hR).le
        · exact (hDR x hD' w hR).le
        · exact head_le hr hR' hR

/-- An abstract canonical contour schedule, in the order of the Fin labels.
A step preserves the left prefix and right suffix of the old contour. -/
structure Schedule {n : ℕ} (T : SimpleGraph (Fin n)) where
  nonempty : 0 < n
  contour : ℕ → List (Fin n)
  initial : contour 0 = [⟨0,nonempty⟩]
  step : ∀ k (hk : k+1 < n), ∃ (L D R : List (Fin n)) (a : Fin n),
    contour k = (L ++ [a]) ++ (D ++ R) ∧
    contour (k+1) = (L ++ [a]) ++ (⟨k+1,hk⟩ :: R) ∧
    ∀ w : Fin n, w.val ≤ k → T.Adj ⟨k+1,hk⟩ w →
      w = a ∨ w ∈ D ∨ w ∈ R.take 1

theorem marked_of_schedule {n : ℕ} (T : SimpleGraph (Fin n)) (S : Schedule T) :
    ∃ p m, MarkedLayout T p m := by
  have hstate : ∀ k, k < n → Nonempty (ContourState T k (S.contour k)) := by
    intro k
    induction k with
    | zero =>
      intro hk
      rw [S.initial]
      exact ⟨initialState T S.nonempty⟩
    | succ k ih =>
      intro hk
      obtain ⟨st⟩ := ih (by omega)
      obtain ⟨L,D,R,a,hbefore,hafter,hadj⟩ := S.step k hk
      rw [hbefore] at st
      rw [hafter]
      exact ⟨contourStep T hk L D R a st hadj⟩
  obtain ⟨st⟩ := hstate (n-1) (by have := S.nonempty; omega)
  have hfull : prefixGraph T (n-1) = T := by
    ext i j
    constructor
    · exact fun h => h.1
    · intro h
      exact ⟨h,by have := i.isLt; omega,by have := j.isLt; omega⟩
  have hh := st.layout
  rw [hfull] at hh
  exact ⟨st.p,st.marks,hh⟩

end MonotoneBook

namespace MonotoneBook

open OneBendLines
open Papers.arxiv_2410_12083

def relabelGraph {n m : ℕ} (T : SimpleGraph (Fin n)) (e : Fin m ≃ Fin n) :
    SimpleGraph (Fin m) where
  Adj i j := T.Adj (e i) (e j)
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun _ h => h.ne rfl⟩

private theorem some_mem {α : Type} {l : List α} {i : ℕ} {a : α}
    (h : l[i]? = some a) : a ∈ l := by
  by_cases hi : i < l.length
  · rw [List.getElem?_eq_getElem hi] at h
    have he := Option.some.inj h
    exact he ▸ List.getElem_mem hi
  · have hn : l[i]? = none := List.getElem?_eq_none (Nat.le_of_not_gt hi)
    rw [hn] at h
    contradiction

/-- The contiguous contour-neighbor data of the cited canonical-ordering
formalization gives a schedule for our monotone two-page insertion theorem. -/
def scheduleOfCanonical {n : ℕ} {T : SimpleGraph (Fin n)} (C : CanonicalOrdering T) :
    Schedule (relabelGraph T C.equiv) where
  nonempty := by have := C.hn; omega
  contour k := if k = 0 then [⟨0,by have := C.hn; omega⟩]
    else if k = 1 then [⟨0,by have := C.hn; omega⟩,⟨1,by have := C.hn; omega⟩]
    else C.contour k
  initial := by simp
  step := by
    intro k hk
    have hn := C.hn
    let z : Fin C.n := ⟨0,by omega⟩
    let o : Fin C.n := ⟨1,by omega⟩
    by_cases h0 : k = 0
    · subst k
      refine ⟨[],[],[],z,?_,?_,?_⟩
      · simp [z]
      · simp [z]
      · intro w hw hadj
        exact Or.inl (Fin.ext (by dsimp [z]; omega))
    · by_cases h1 : k = 1
      · subst k
        refine ⟨[],[],[o],z,?_,?_,?_⟩
        · simp [z,o]
        · simp [z,o,C.contour_two]
        · intro w hw hadj
          by_cases he : w.val = 0
          · exact Or.inl (Fin.ext he)
          · right; right
            have he' : w = o := Fin.ext (by dsimp [o]; omega)
            simp [he']
      · have hk2 : 2 ≤ k := by omega
        let cs := C.contour k
        let lo := C.p (k+1)
        let hi := C.q (k+1)
        obtain ⟨hlohi,hhi⟩ := C.pq_bounds k hk2 hk
        have hl : lo < cs.length := by dsimp [lo,hi,cs] at *; omega
        let a : Fin C.n := cs[lo]
        let L := cs.take lo
        let D := (cs.drop (lo+1)).take (hi-(lo+1))
        let R := cs.drop hi
        have htake : cs.take (lo+1) = L ++ [a] := List.take_succ_eq_append_getElem hl
        have hdrop : (cs.drop (lo+1)).drop (hi-(lo+1)) = R := by
          dsimp [R]
          rw [List.drop_drop, Nat.add_sub_of_le (by dsimp [lo,hi]; omega)]
        have hrest : cs.drop (lo+1) = D ++ R := by
          rw [← hdrop]
          exact (List.take_append_drop _ _).symm
        refine ⟨L,D,R,a,?_,?_,?_⟩
        · simp only [h0,h1,ite_false]
          change cs = (L ++ [a]) ++ (D ++ R)
          rw [← htake,← hrest,List.take_append_drop]
        · have h2 : k+1 ≠ 0 := by omega
          have h3 : k+1 ≠ 1 := by omega
          simp only [h2,h3,ite_false]
          rw [C.contour_succ k hk2 hk]
          change cs.take (lo+1) ++ [⟨k+1,hk⟩] ++ R = _
          rw [htake]
          simp [List.append_assoc]
        · intro w hw hadj
          have hn' : w.val < k+1 := by omega
          have hadj' : T.Adj (C.equiv ⟨k+1,hk⟩) (C.equiv w) := hadj
          obtain ⟨j,hj₁,hj₂,hj⟩ := (C.adj_iff_mem_slice (k+1) (by omega) hk w hn').mp hadj'
          have hkj : k+1-1 = k := by omega
          rw [hkj] at hj
          change cs[j]? = some w at hj
          have hj₁' : lo ≤ j := hj₁
          have hj₂' : j ≤ hi := hj₂
          by_cases hp : j = lo
          · subst j
            rw [List.getElem?_eq_getElem hl] at hj
            exact Or.inl (Option.some.inj hj).symm
          · by_cases hq : j = hi
            · subst j
              right; right
              have he : (R.take 1)[0]? = some w := by
                dsimp [R]
                rw [List.getElem?_take, ite_eq_left (by decide : 0 < 1), List.getElem?_drop, Nat.add_zero]
                exact hj
              exact some_mem he
            · right; left
              have hpos : lo+1 ≤ j := by omega
              have hinner : j-(lo+1) < hi-(lo+1) := by omega
              have he : D[j-(lo+1)]? = some w := by
                dsimp [D]
                rw [List.getElem?_take,ite_eq_left hinner,List.getElem?_drop,Nat.add_sub_of_le hpos]
                exact hj
              exact some_mem he

private theorem map_equiv_sym2_injective {n m : ℕ} (e : Fin n ≃ Fin m) :
    Function.Injective (Sym2.map e) := by
  have hinv : Function.LeftInverse (Sym2.map e.symm) (Sym2.map e) := by
    intro s
    induction s using Sym2.ind with
    | h a b => simp [Sym2.map_mk]
  exact hinv.injective

theorem marked_relabel {n m : ℕ} (T : SimpleGraph (Fin n)) (e : Fin m ≃ Fin n)
    (p : Fin m → ℕ) (marks : Sym2 (Fin m) → ℕ) (h : MarkedLayout (relabelGraph T e) p marks) :
    MarkedLayout T (p ∘ e.symm) (marks ∘ Sym2.map e.symm) := by
  have ha (i j : Fin n) (hij : T.Adj i j) : (relabelGraph T e).Adj (e.symm i) (e.symm j) := by
    simpa [relabelGraph] using hij
  have hne (i j u v : Fin n) (hneq : s(i,j) ≠ s(u,v)) :
      s(e.symm i,e.symm j) ≠ s(e.symm u,e.symm v) := by
    intro hh
    apply hneq
    apply map_equiv_sym2_injective e.symm
    simpa [Sym2.map_mk] using hh
  refine ⟨h.1.comp e.symm.injective,?_,?_,?_,?_⟩
  · intro i j hij
    simpa only [Function.comp_apply,Sym2.map_mk] using h.2.1 (e.symm i) (e.symm j) (ha i j hij)
  · intro i j hij k
    simpa only [Function.comp_apply,Sym2.map_mk] using h.2.2.1 (e.symm i) (e.symm j) (ha i j hij) (e.symm k)
  · intro i j u v hij huv hn
    simpa only [Function.comp_apply,Sym2.map_mk] using h.2.2.2.1 (e.symm i) (e.symm j) (e.symm u) (e.symm v) (ha i j hij) (ha u v huv) (hne i j u v hn)
  · intro i j u v hij huv hn hl
    simp only [Function.comp_apply,Sym2.map_mk] at hl ⊢
    exact h.2.2.2.2 (e.symm i) (e.symm j) (e.symm u) (e.symm v) (ha i j hij) (ha u v huv) (hne i j u v hn) hl

theorem marked_canonical {n : ℕ} (T : SimpleGraph (Fin n)) (C : CanonicalOrdering T) :
    ∃ p m, MarkedLayout T p m := by
  obtain ⟨p,m,h⟩ := marked_of_schedule (relabelGraph T C.equiv) (scheduleOfCanonical C)
  exact ⟨_,_,marked_relabel T C.equiv p m h⟩

theorem marked_subgraph {n : ℕ} {G T : SimpleGraph (Fin n)} (hGT : G ≤ T)
    {p : Fin n → ℕ} {m : Sym2 (Fin n) → ℕ} (h : MarkedLayout T p m) : MarkedLayout G p m := by
  exact ⟨h.1,fun i j hij => h.2.1 i j (hGT hij),
    fun i j hij => h.2.2.1 i j (hGT hij),
    fun i j u v hij huv => h.2.2.2.1 i j u v (hGT hij) (hGT huv),
    fun i j u v hij huv => h.2.2.2.2 i j u v (hGT hij) (hGT huv)⟩

end MonotoneBook

namespace MonotoneBook

open OneBendLines
open Papers.arxiv_2410_12083

private def zeroSchedule (G : SimpleGraph (Fin 1)) : Schedule G where
  nonempty := by decide
  contour := fun _ => [0]
  initial := rfl
  step := by intro k hk; omega

private def twoSchedule (G : SimpleGraph (Fin 2)) : Schedule G where
  nonempty := by decide
  contour := fun k => if k = 0 then [0] else [0,1]
  initial := rfl
  step := by
    intro k hk
    have h0 : k = 0 := by omega
    subst k
    refine ⟨[],[],[],0,by simp,by simp,?_⟩
    intro w hw _
    exact Or.inl (Fin.ext (by omega))

theorem marked_small {n : ℕ} (G : SimpleGraph (Fin n)) (hn : n < 3) :
    ∃ p m, MarkedLayout G p m := by
  have hc : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases hc with rfl | rfl | rfl
  · let p : Fin 0 → ℕ := Fin.val
    let m : Sym2 (Fin 0) → ℕ := fun _ => 0
    refine ⟨p,m,⟨Fin.val_injective,?_,?_,?_,?_⟩⟩ <;> intro i <;> exact Fin.elim0 i
  · exact marked_of_schedule G (zeroSchedule G)
  · exact marked_of_schedule G (twoSchedule G)

end MonotoneBook
