/- GID: D5/S3/Combinatorics/Poset/IntervalCoverPaths
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Poset/IntervalCoverPaths
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Maximal chains of finite order intervals correspond to ascending cover paths. -/
import Mathlib.Order.Preorder.Finite
import Mathlib.Order.Atoms.Finite
import Mathlib.Order.Preorder.Chain
import Mathlib.Data.List.Sort

namespace IntervalCoverPaths

variable {α : Type*} [PartialOrder α]

/-- An ascending cover path with both endpoints specified. -/
inductive SaturatedChain : α → α → Type _
  | nil (x : α) : SaturatedChain x x
  | cons {x y z : α} (cover : x ⋖ y) (tail : SaturatedChain y z) : SaturatedChain x z

theorem SaturatedChain.le {x y : α} (c : SaturatedChain x y) : x ≤ y := by
  induction c with
  | nil => exact le_rfl
  | cons h _ ih => exact h.le.trans ih

theorem eq_nil (x : α) (c : SaturatedChain x x) : c = .nil x := by
  generalize he : x = y at c
  cases c with
  | nil => rfl
  | cons h tail => exact (h.lt.not_ge (he ▸ tail.le)).elim

/-- Maximality by inclusion among chains in the closed interval. -/
def IsIntervalMaxChain (x y : α) (s : Set α) : Prop :=
  s ⊆ Set.Icc x y ∧ IsChain (· ≤ ·) s ∧
    ∀ ⦃t⦄, t ⊆ Set.Icc x y → IsChain (· ≤ ·) t → s ⊆ t → t ⊆ s

private def listing : {x y : α} → SaturatedChain x y → List α
  | _, _, .nil x => [x]
  | x, _, .cons _ t => x :: listing t

/-- The vertices of the cover path, including both endpoints. -/
def chainVertices {x y : α} (c : SaturatedChain x y) : Set α := {v | v ∈ listing c}

private theorem left_mem {x y : α} (c : SaturatedChain x y) : x ∈ chainVertices c := by
  cases c <;> simp [chainVertices, listing]

private theorem vertices_le {x y : α} (c : SaturatedChain x y) :
    chainVertices c ⊆ Set.Icc x y := by
  induction c with
  | nil => simp [chainVertices, listing]
  | cons h tail ih =>
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact ⟨le_rfl, h.le.trans tail.le⟩
    · exact ⟨h.le.trans (ih hv).1, (ih hv).2⟩

private theorem listing_pairwise {x y : α} (c : SaturatedChain x y) :
    (listing c).Pairwise (· < ·) := by
  induction c with
  | nil => simp [listing]
  | cons h _ ih =>
    exact List.pairwise_cons.mpr ⟨fun _ hv => h.lt.trans_le (vertices_le _ hv).1, ih⟩

private theorem listing_injective {x y : α} : Function.Injective (@listing α _ x y) := by
  intro c
  induction c with
  | nil => intro d _; exact (eq_nil _ d).symm
  | @cons x z y h c ih =>
    intro d hd
    cases d with
    | nil => exact (h.lt.not_ge c.le).elim
    | @cons _ w _ hw d =>
      have ht := (List.cons.inj hd).2
      have hzw : z = w := by
        cases c <;> cases d <;> exact (List.cons.inj ht).1
      subst w
      rw [ih ht]

private theorem chainVertices_inj {x y : α} :
    Function.Injective (@chainVertices α _ x y) := by
  intro c d h
  have hc := listing_pairwise c
  have hd := listing_pairwise d
  have hp : List.Perm (listing c) (listing d) :=
    (List.perm_ext_iff_of_nodup (hc.imp fun h => ne_of_lt h)
      (hd.imp fun h => ne_of_lt h)).2 fun v =>
        show v ∈ chainVertices c ↔ v ∈ chainVertices d by rw [h]
  exact listing_injective (hp.eq_of_pairwise'
    (hc.imp fun h => le_of_lt h) (hd.imp fun h => le_of_lt h))

private theorem member_of_comparable {x y v : α} (c : SaturatedChain x y)
    (hv : v ∈ Set.Icc x y) (h : ∀ w ∈ chainVertices c, v ≤ w ∨ w ≤ v) :
    v ∈ chainVertices c := by
  induction c with
  | nil z =>
    change v ∈ [z]
    simp [le_antisymm hv.2 hv.1]
  | @cons x z y hx c ih =>
    change v ∈ x :: listing c
    have hz := h z (List.mem_cons_of_mem _ (left_mem c))
    by_cases hvx : v = x
    · exact List.mem_cons.mpr (Or.inl hvx)
    have hzv : z ≤ v := hz.elim (fun hvz =>
      (hx.eq_or_eq hv.1 hvz).elim (fun he => (hvx he).elim) (fun he => he ▸ le_rfl)) id
    exact List.mem_cons_of_mem _ (ih ⟨hzv, hv.2⟩ fun _ hw => h _ (List.mem_cons_of_mem _ hw))

private theorem maximal_vertices {x y : α} (c : SaturatedChain x y) :
    IsIntervalMaxChain x y (chainVertices c) := by
  have hchain : IsChain (· ≤ ·) (chainVertices c) :=
    ((listing_pairwise c).isChain).isChain_setOfPred_mem.mono_rel fun _ _ h => h.le
  exact ⟨vertices_le c, hchain, fun _ ht hc hsub _ hv =>
    member_of_comparable c (ht hv) fun _ hw => hc.total hv (hsub hw)⟩

private theorem IsIntervalMaxChain.insert_mem {x y v : α} {s : Set α}
    (hs : IsIntervalMaxChain x y s) (hv : v ∈ Set.Icc x y)
    (hc : ∀ z ∈ s, v ≤ z ∨ z ≤ v) : v ∈ s :=
  hs.2.2 (Set.insert_subset_iff.mpr ⟨hv, hs.1⟩) (hs.2.1.insert fun z hz _ => hc z hz)
    (Set.subset_insert _ _) (Set.mem_insert _ _)

private theorem exists_path_in_chain [Finite α] {x y : α} {s : Set α}
    (hxy : x ≤ y) (hs : IsIntervalMaxChain x y s) :
    ∃ c : SaturatedChain x y, chainVertices c ⊆ s := by
  have hx := hs.insert_mem ⟨le_rfl, hxy⟩ fun _ hv => Or.inl (hs.1 hv).1
  have hy := hs.insert_mem ⟨hxy, le_rfl⟩ fun _ hv => Or.inr (hs.1 hv).2
  let finish : s := ⟨y, hy⟩
  let _ : WellFoundedLT s := Finite.wellFounded_of_trans_of_irrefl _
  have supplies (a : s) : ∃ c : SaturatedChain a.val y, chainVertices c ⊆ s := by
    induction a using (Finite.wellFounded_of_trans_of_irrefl (fun a b : s => b < a)).induction with
    | h a ih =>
      have haf : a ≤ finish := (hs.1 a.property).2
      rcases haf.eq_or_lt with rfl | haf
      · exact ⟨.nil y, fun v hv => by
          change v ∈ [y] at hv
          rwa [List.mem_singleton.mp hv]⟩
      obtain ⟨b, hab, _⟩ := haf.exists_covby_le
      have hab' : a.val ⋖ b.val := by
        refine ⟨hab.lt, fun {v} hav hvb => ?_⟩
        have hv := hs.insert_mem ⟨(hs.1 a.property).1.trans hav.le,
          hvb.le.trans (hs.1 b.property).2⟩ fun w hw => by
          rcases hs.2.1.total hw a.property with hwa | haw
          · exact Or.inr (hwa.trans hav.le)
          · rcases haw.eq_or_lt with he | hlt
            · exact Or.inr (he ▸ hav.le)
            · have hbw : b ≤ (⟨w, hw⟩ : s) := by
                rcases hs.2.1.total b.property hw with hbw | hwb
                · exact hbw
                · exact le_of_eq ((hab.eq_or_eq (show a ≤ (⟨w, hw⟩ : s) from haw)
                      (show (⟨w, hw⟩ : s) ≤ b from hwb)).resolve_left (fun he => hlt.ne (congrArg Subtype.val he).symm)).symm
              exact Or.inl (hvb.le.trans hbw)
        exact hab.2 (show a < (⟨v, hv⟩ : s) from hav) (show (⟨v, hv⟩ : s) < b from hvb)
      obtain ⟨tail, ht⟩ := ih b hab.lt
      refine ⟨.cons hab' tail, fun v hv => ?_⟩
      rcases List.mem_cons.mp hv with rfl | hv
      · exact a.property
      · exact ht hv
  exact supplies ⟨x, hx⟩

/-- The exact correspondence between interval maximal chains and saturated paths. -/
theorem intervalMaxChain_iff [Finite α] {x y : α} (hxy : x ≤ y) (s : Set α) :
    IsIntervalMaxChain x y s ↔ ∃! c : SaturatedChain x y, chainVertices c = s := by
  constructor
  · intro hs
    obtain ⟨c, hc⟩ := exists_path_in_chain hxy hs
    have he := Set.Subset.antisymm hc ((maximal_vertices c).2.2 hs.1 hs.2.1 hc)
    exact ⟨c, he, fun d hd => chainVertices_inj (hd.trans he.symm)⟩
  · rintro ⟨c, rfl, _⟩
    exact maximal_vertices c

/-- Read a maximal chain as its unique ascending path and identify a path with its vertices. -/
noncomputable def maxChainEquiv [Finite α] {x y : α} (hxy : x ≤ y) :
    SaturatedChain x y ≃ {s : Set α // IsIntervalMaxChain x y s} := by
  classical
  let path (s : {s : Set α // IsIntervalMaxChain x y s}) :=
    Classical.choose ((intervalMaxChain_iff hxy s.val).mp s.property).exists
  have hpath (s : {s : Set α // IsIntervalMaxChain x y s}) : chainVertices (path s) = s.val :=
    Classical.choose_spec ((intervalMaxChain_iff hxy s.val).mp s.property).exists
  exact
    { toFun := fun c => ⟨chainVertices c, maximal_vertices c⟩
      invFun := path
      left_inv := fun c => chainVertices_inj (hpath ⟨_, maximal_vertices c⟩)
      right_inv := fun s => Subtype.ext (hpath s) }

end IntervalCoverPaths
