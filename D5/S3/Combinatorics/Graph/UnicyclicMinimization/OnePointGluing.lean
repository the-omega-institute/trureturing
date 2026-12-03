/- GID: D5/S3/Combinatorics/Graph/UnicyclicMinimization/OnePointGluing
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: One-point gluing separates the connected sets according to their use of the common vertex. -/

import D5.S3.Combinatorics.Graph.UnicyclicMinimization.GraphBasics

open SimpleGraph

namespace D5.S3.Combinatorics.Graph.UnicyclicMinimization

/-- Two embedded pieces cover the vertex type and meet at exactly their roots. -/
structure OnePoint (A B X : Type*) where
  left : A ↪ X
  right : B ↪ X
  a : A
  b : B
  identify : ∀ x y, left x = right y ↔ x = a ∧ y = b
  cover : ∀ v, v ∈ Set.range left ∨ v ∈ Set.range right

namespace OnePoint

variable {A B X : Type*} (p : OnePoint A B X)
variable (H : SimpleGraph A) (K : SimpleGraph B)

def swap : OnePoint B A X where
  left := p.right
  right := p.left
  a := p.b
  b := p.a
  identify x y := by rw [eq_comm, p.identify, and_comm]
  cover v := (p.cover v).symm

theorem root_eq : p.left p.a = p.right p.b :=
  (p.identify _ _).2 ⟨rfl, rfl⟩

/-- The union of the edges of the two embedded pieces. -/
def graph : SimpleGraph X := H.map p.left ⊔ K.map p.right

theorem swap_graph : p.swap.graph K H = p.graph H K := sup_comm _ _

private theorem left_mem_of_right_mem {v : X} (hl : v ∈ Set.range p.left)
    (hr : v ∈ Set.range p.right) : v = p.left p.a := by
  obtain ⟨x, rfl⟩ := hl
  obtain ⟨y, hy⟩ := hr
  rw [(p.identify x y |>.1 hy.symm).1]

private def leftHom (S : Set X) :
    H.induce (p.left ⁻¹' S) →g (p.graph H K).induce S where
  toFun x := ⟨p.left x, x.property⟩
  map_rel' h := Or.inl (map_adj_apply.mpr h)

private theorem map_reachable {V W : Type*} {G : SimpleGraph V} {F : SimpleGraph W}
    {f : V → W} (step : ∀ ⦃x y⦄, G.Adj x y → F.Reachable (f x) (f y))
    {x y : V} (h : G.Reachable x y) : F.Reachable (f x) (f y) := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact Reachable.rfl
  | cons e _ ih => exact (step e).trans ih

private theorem left_closed {S : Set X} (hr : p.left p.a ∉ S)
    {u v : S} (hu : u.val ∈ Set.range p.left)
    (h : ((p.graph H K).induce S).Reachable u v) : v.val ∈ Set.range p.left := by
  obtain ⟨w⟩ := h
  induction w with
  | nil => exact hu
  | @cons u w v e _ ih =>
    change (H.map p.left).Adj u.val w.val ∨ (K.map p.right).Adj u.val w.val at e
    rcases e with e | e
    · obtain ⟨_, y, _, _, hy⟩ := (map_adj _ _ _ _).mp e
      exact ih ⟨y, hy⟩
    · obtain ⟨x, _, _, hx, _⟩ := (map_adj _ _ _ _).mp e
      exact (hr (p.left_mem_of_right_mem hu ⟨x, hx⟩ ▸ u.property)).elim

/-- A connected induced set meeting both pieces contains the identified root. -/
theorem root_mem_of_connected {S : Set X} (h : ((p.graph H K).induce S).Connected)
    (hl : (p.left ⁻¹' S).Nonempty) (hr : (p.right ⁻¹' S).Nonempty) :
    p.left p.a ∈ S := by
  obtain ⟨x, hx⟩ := hl
  obtain ⟨y, hy⟩ := hr
  by_contra hroot
  have hm := p.left_closed H K hroot ⟨x, rfl⟩ (h ⟨p.left x, hx⟩ ⟨p.right y, hy⟩)
  exact hroot (p.left_mem_of_right_mem hm ⟨y, rfl⟩ ▸ hy)

/-- Restriction to a piece preserves connectedness whenever the restriction is nonempty. -/
theorem connected_left {S : Set X} (h : ((p.graph H K).induce S).Connected)
    (hl : (p.left ⁻¹' S).Nonempty) : (H.induce (p.left ⁻¹' S)).Connected := by
  classical
  let T := p.left ⁻¹' S
  let f (v : S) : T :=
    if hv : v.val ∈ Set.range p.left then
      ⟨hv.choose, show p.left hv.choose ∈ S from hv.choose_spec.symm ▸ v.property⟩
    else
      ⟨p.a, p.root_mem_of_connected H K h hl (by
        obtain ⟨y, hy⟩ := (p.cover v.val).resolve_left hv
        exact ⟨y, show p.right y ∈ S from hy.symm ▸ v.property⟩)⟩
  have f_left (x : T) : f ⟨p.left x, x.property⟩ = x := by
    unfold f
    split
    next hx => exact Subtype.ext (p.left.injective hx.choose_spec)
    next hx => exact (hx ⟨x, rfl⟩).elim
  have f_right (v : S) (hv : v.val ∈ Set.range p.right) : (f v).val = p.a := by
    unfold f
    split
    next hw => exact p.left.injective (hw.choose_spec.trans (p.left_mem_of_right_mem hw hv))
    next _ => rfl
  have step {u v : S} (e : ((p.graph H K).induce S).Adj u v) :
      (H.induce T).Reachable (f u) (f v) := by
    change (H.map p.left).Adj u.val v.val ∨ (K.map p.right).Adj u.val v.val at e
    rcases e with e | e
    · obtain ⟨x, y, hxy, hx, hy⟩ := (map_adj _ _ _ _).mp e
      let xT : T := ⟨x, show p.left x ∈ S from hx.symm ▸ u.property⟩
      let yT : T := ⟨y, show p.left y ∈ S from hy.symm ▸ v.property⟩
      have hu : (⟨p.left xT, xT.property⟩ : S) = u := Subtype.ext hx
      have hv : (⟨p.left yT, yT.property⟩ : S) = v := Subtype.ext hy
      rw [← hu, ← hv, f_left, f_left]
      exact Adj.reachable hxy
    · obtain ⟨x, y, _, hx, hy⟩ := (map_adj _ _ _ _).mp e
      have he : f u = f v := Subtype.ext ((f_right u ⟨x, hx⟩).trans (f_right v ⟨y, hy⟩).symm)
      rw [he]
  refine SimpleGraph.Connected.mk (nonempty := hl.to_subtype) ?_
  intro u v
  simpa only [f_left] using map_reachable (f := f) (fun {_ _} e => step e) (h ⟨p.left u, u.property⟩ ⟨p.left v, v.property⟩)

theorem connected_right {S : Set X} (h : ((p.graph H K).induce S).Connected)
    (hr : (p.right ⁻¹' S).Nonempty) : (K.induce (p.right ⁻¹' S)).Connected :=
  p.swap.connected_left K H (p.swap_graph H K ▸ h) hr

/-- Rooted restrictions combine to a connected induced set. -/
theorem connected_of_root {S : Set X} (hr : p.left p.a ∈ S)
    (hH : (H.induce (p.left ⁻¹' S)).Connected)
    (hK : (K.induce (p.right ⁻¹' S)).Connected) : ((p.graph H K).induce S).Connected := by
  apply (connected_iff_exists_forall_reachable (G := _)).mpr
  refine ⟨⟨p.left p.a, hr⟩, fun ⟨v, hv⟩ => ?_⟩
  rcases p.cover v with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · exact (hH ⟨p.a, hr⟩ ⟨x, hv⟩).map (p.leftHom H K S)
  · rw [← p.swap_graph H K]
    have hr' : p.right p.b ∈ S := p.root_eq ▸ hr
    have h := (hK ⟨p.b, hr'⟩ ⟨y, hv⟩).map (p.swap.leftHom K H S)
    have he : (⟨p.left p.a, hr⟩ : S) = ⟨p.right p.b, hr'⟩ := Subtype.ext p.root_eq
    convert h using 1
    · exact he
    · rfl

/-- The union of the two connected pieces is connected. -/
theorem connected (hH : H.Connected) (hK : K.Connected) : (p.graph H K).Connected := by
  apply ((p.graph H K).induceUnivIso).connected_iff.mp
  exact p.connected_of_root H K (Set.mem_univ _)
    ((H.induceUnivIso).connected_iff.mpr hH)
    ((K.induceUnivIso).connected_iff.mpr hK)

theorem connected_left_only {S : Set X}
    (hH : (H.induce (p.left ⁻¹' S)).Connected)
    (hr : ¬ (p.right ⁻¹' S).Nonempty) : ((p.graph H K).induce S).Connected := by
  apply hH.map (p.leftHom H K S)
  rintro ⟨v, hv⟩
  rcases p.cover v with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · exact ⟨⟨x, hv⟩, rfl⟩
  · exact (hr ⟨y, hv⟩).elim

/-- The complement of a non-root vertex in the left piece has the same
connectedness before and after gluing a connected right piece. -/
theorem connected_delete_left_iff (hK : K.Connected) {v : A} (hv : v ≠ p.a) :
    ((p.graph H K).induce ({p.left v}ᶜ : Set X)).Connected ↔
      (H.induce ({v}ᶜ : Set A)).Connected := by
  let S : Set X := {p.left v}ᶜ
  have hr : p.left p.a ∈ S := by simpa [S] using hv.symm
  have he : p.left ⁻¹' S = ({v}ᶜ : Set A) := by ext w; simp [S]
  have hf : p.right ⁻¹' S = Set.univ := by
    ext w
    simp only [S, Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff, Set.mem_univ,
      iff_true]
    exact fun h => hv ((p.identify v w).mp h.symm).1
  change ((p.graph H K).induce S).Connected ↔ _
  rw [← he]
  exact ⟨fun h => p.connected_left H K h ⟨p.a, hr⟩,
    fun h => p.connected_of_root H K hr h
      (hf.symm ▸ K.induceUnivIso.connected_iff.mpr hK)⟩

/-- Removing the identified root disconnects two pieces with vertices left on
each side. This covers the nonempty-deletion convention of `cutCount`. -/
theorem not_connected_delete_root [Nontrivial A] [Nontrivial B] :
    ¬ ((p.graph H K).induce ({p.left p.a}ᶜ : Set X)).Connected := by
  obtain ⟨x, hx⟩ := exists_ne p.a
  obtain ⟨y, hy⟩ := exists_ne p.b
  intro h
  have hm := p.root_mem_of_connected H K h
    ⟨x, by simpa using hx⟩
    ⟨y, by simpa only [Set.mem_preimage, Set.mem_compl_iff, Set.mem_singleton_iff,
      p.root_eq, p.right.injective.eq_iff] using hy⟩
  exact hm rfl

theorem cut_left_iff [Nontrivial A] [Nontrivial B] (hK : K.Connected) (v : A) :
    (¬ ((p.graph H K).induce ({p.left v}ᶜ : Set X)).Connected) ↔
      (¬ (H.induce ({v}ᶜ : Set A)).Connected) ∨ v = p.a := by
  by_cases hv : v = p.a
  · subst v
    exact ⟨fun _ => Or.inr rfl, fun _ => p.not_connected_delete_root H K⟩
  · simp only [hv, or_false]
    exact not_congr (p.connected_delete_left_iff H K hK hv)

private theorem card_map_edges {V W : Type*} [Finite V] (i : V ↪ W) (G : SimpleGraph V) :
    Nat.card (G.map i).edgeSet = Nat.card G.edgeSet := by
  rw [edgeSet_map]
  exact Nat.card_congr ((Equiv.Set.image _ _ (Sym2.map.injective i.injective)).symm)

theorem edge_card [Finite A] [Finite B] [Finite X] :
    Nat.card (p.graph H K).edgeSet = Nat.card H.edgeSet + Nat.card K.edgeSet := by
  have hd : Disjoint (H.map p.left).edgeSet (K.map p.right).edgeSet := by
    apply Set.disjoint_left.mpr
    intro e hl hr
    induction e using Sym2.ind with
    | h v w =>
      obtain ⟨x, y, hxy, hx, hy⟩ := (map_adj _ _ _ _).mp hl
      obtain ⟨x', y', _, hx', hy'⟩ := (map_adj _ _ _ _).mp hr
      exact hxy.ne (((p.identify x x').mp (hx.trans hx'.symm)).1.trans
        ((p.identify y y').mp (hy.trans hy'.symm)).1.symm)
  change ((H.map p.left ⊔ K.map p.right).edgeSet).ncard = _
  rw [edgeSet_sup, Set.ncard_union_eq hd]
  exact congrArg₂ (· + ·) (card_map_edges p.left H) (card_map_edges p.right K)

/-- Move the right root to a new left vertex, retaining all other labels. -/
noncomputable def move (a' : A) : OnePoint A B X := by
  classical
  let j (y : B) := if y = p.b then p.left a' else p.right y
  have hj : Function.Injective j := by
    intro x y h
    by_cases hx : x = p.b <;> by_cases hy : y = p.b
    · exact hx.trans hy.symm
    · have he : p.left a' = p.right y := by simpa [j, hx, hy] using h
      exact (hy ((p.identify _ _).mp he).2).elim
    · have he : p.left a' = p.right x := by simpa [j, hx, hy] using h.symm
      exact (hx ((p.identify _ _).mp he).2).elim
    · exact p.right.injective (by simpa [j, hx, hy] using h)
  refine ⟨p.left, ⟨j, hj⟩, a', p.b, ?_, ?_⟩
  · intro x y
    by_cases hy : y = p.b
    · simp [j, hy]
    · simp [j, hy, p.identify]
  · intro v
    rcases p.cover v with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · exact Or.inl ⟨x, rfl⟩
    · by_cases hy : y = p.b
      · exact Or.inl ⟨p.a, p.root_eq.trans (congrArg p.right hy.symm)⟩
      · exact Or.inr ⟨y, by simp [j, hy]⟩

@[simp] theorem move_left (a' : A) (x : A) : (p.move a').left x = p.left x := rfl

theorem move_right_of_ne (a' : A) {y : B} (hy : y ≠ p.b) :
    (p.move a').right y = p.right y := by
  classical
  change (if y = p.b then p.left a' else p.right y) = _
  simp [hy]

/-- Moving the right piece between two existing left cut vertices preserves
the cut status of every vertex of the common ambient type. -/
theorem cut_reattach [Nontrivial A] [Nontrivial B]
    (hH : H.Connected) (hK : K.Connected) (a' : A)
    (ha : ¬ (H.induce ({p.a}ᶜ : Set A)).Connected)
    (ha' : ¬ (H.induce ({a'}ᶜ : Set A)).Connected) (v : X) :
    (¬ ((p.graph H K).induce ({v}ᶜ : Set X)).Connected) ↔
      (¬ (((p.move a').graph H K).induce ({v}ᶜ : Set X)).Connected) := by
  rcases p.cover v with ⟨x, rfl⟩ | ⟨y, rfl⟩
  · rw [p.cut_left_iff H K hK x, ← p.move_left a' x,
      (p.move a').cut_left_iff H K hK x]
    exact ⟨fun h => Or.inl (h.elim id (fun e => e.symm ▸ ha)),
      fun h => Or.inl (h.elim id (fun e => e.symm ▸ ha'))⟩
  · by_cases hy : y = p.b
    · rw [hy, ← p.root_eq]
      rw [p.cut_left_iff H K hK p.a, ← p.move_left a' p.a,
        (p.move a').cut_left_iff H K hK p.a]
      exact ⟨fun _ => Or.inl ha, fun _ => Or.inl ha⟩
    · have h₁ := p.swap.connected_delete_left_iff K H hH hy
      have h₂ := (p.move a').swap.connected_delete_left_iff K H hH hy
      have he : (p.move a').swap.left y = p.right y := p.move_right_of_ne a' hy
      rw [swap_graph] at h₁
      change ((p.graph H K).induce ({p.right y}ᶜ : Set X)).Connected ↔ _ at h₁
      rw [swap_graph, he] at h₂
      rw [h₁, h₂]

theorem cutCount_reattach [Nontrivial A] [Nontrivial B]
    (hH : H.Connected) (hK : K.Connected) (a' : A)
    (ha : ¬ (H.induce ({p.a}ᶜ : Set A)).Connected)
    (ha' : ¬ (H.induce ({a'}ᶜ : Set A)).Connected) :
    cutCount (p.graph H K) = cutCount ((p.move a').graph H K) :=
  Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl X) (p.cut_reattach H K hH hK a' ha ha'))

/-- Reattachment on the same vertex type preserves the unicyclic condition. -/
theorem unicyclic_reattach [Finite A] [Finite B] [Finite X] (hH : H.Connected) (hK : K.Connected)
    (a' : A) (h : IsUnicyclic (p.graph H K)) : IsUnicyclic ((p.move a').graph H K) := by
  refine ⟨(p.move a').connected H K hH hK, ?_⟩
  rw [(p.move a').edge_card H K, ← p.edge_card H K]
  exact h.2

end OnePoint
end D5.S3.Combinatorics.Graph.UnicyclicMinimization
