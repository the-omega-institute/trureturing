/- GID: D5/S3/Topology/GraphChains/MinimumSimplicialCycleSupport
   generality: G
   mirror-B: D5/B/S3/Topology/GraphChains/MinimumSimplicialCycleSupport
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Data.Finset.Powerset]
   utility: none
   digest: Minimum simplex supports with covered facets are boundaries of simplices. -/

import Mathlib.Data.Finset.Powerset
import Lean.Elab.Tactic.Omega

/-!
# Minimum support of a finite simplicial cycle

The combinatorial premise is a nonempty finite family `s` of finite vertex sets,
all of cardinality `r`. For every `q ∈ s` and every `x ∈ q`, the face `q.erase x`
is contained in a member of `s` different from `q`.

Under this premise, `s.card ≥ r + 1`. If `r ≥ 2` and equality holds, `s` is
exactly the family of all `r`-element subsets of one `(r + 1)`-element set.
The vertex type can be infinite. The lower bound holds at every rank.
The tetrahedral case supplies the support argument for four-term triangle links
in the nine-cube weight-33 reduction.
-/

namespace D5.S3.Topology.GraphChains.MinimumSimplicialCycleSupport

variable {V : Type*} [DecidableEq V]

/-- Every one-vertex deletion of a member is contained in a different member.
For a uniform family of `r`-sets these are precisely its codimension-one faces. -/
def CodimensionOneCovered (s : Finset (Finset V)) : Prop :=
  ∀ q ∈ s, ∀ x ∈ q, ∃ t ∈ s, t ≠ q ∧ q.erase x ⊆ t

/-- A different set of the same size containing `q.erase x` replaces `x` by
exactly one vertex outside `q`. -/
private lemma exists_external_vertex {q t : Finset V} {x : V}
    (hx : x ∈ q) (hcard : t.card = q.card) (hne : t ≠ q)
    (hface : q.erase x ⊆ t) :
    ∃ a, a ∉ q ∧ t = insert a (q.erase x) := by
  have hnot : ¬ t ⊆ q := by
    intro hsub
    exact hne (Finset.eq_of_subset_of_card_le hsub hcard.symm.le)
  obtain ⟨a, hat, haq⟩ := Finset.not_subset.mp hnot
  have haerase : a ∉ q.erase x := by
    intro h
    exact haq (Finset.mem_of_mem_erase h)
  have hsub : insert a (q.erase x) ⊆ t :=
    Finset.insert_subset_iff.mpr ⟨hat, hface⟩
  have hinsert : (insert a (q.erase x)).card = q.card := by
    rw [Finset.card_insert_of_notMem haerase]
    exact Finset.card_erase_add_one hx
  refine ⟨a, haq, ?_⟩
  exact (Finset.eq_of_subset_of_card_le hsub (hcard.trans hinsert.symm).le).symm

/-- Neighbours of a fixed base, indexed by their omitted base vertex. -/
private def replacement {q : Finset V} (a : q → V) (x : q) : Finset V :=
  insert (a x) (q.erase (x : V))

private lemma omitted_vertex_not_mem {q : Finset V} {a : q → V}
    (ha : ∀ x, a x ∉ q) (x : q) :
    (x : V) ∉ replacement a x := by
  intro hx
  change (x : V) ∈ insert (a x) (q.erase (x : V)) at hx
  rcases Finset.mem_insert.mp hx with hxa | hxerase
  · exact ha x (hxa ▸ x.property)
  · exact (Finset.mem_erase.mp hxerase).1 rfl

private lemma replacement_ne_base {q : Finset V} {a : q → V}
    (ha : ∀ x, a x ∉ q) (x : q) :
    replacement a x ≠ q := by
  intro h
  apply omitted_vertex_not_mem ha x
  rw [h]
  exact x.property

private lemma replacement_injective {q : Finset V} {a : q → V}
    (ha : ∀ x, a x ∉ q) : Function.Injective (replacement a) := by
  intro x y h
  apply Subtype.ext
  by_contra hxy
  have hx : (x : V) ∈ replacement a y :=
    Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hxy, x.property⟩)
  exact omitted_vertex_not_mem ha x (h.symm ▸ hx)

/-- Choose one neighbour for each face of the base, and put it in replacement
form. The function `a` is defined only on the vertices of `q`. -/
private lemma exists_base_fan {s : Finset (Finset V)} {q : Finset V} {r : ℕ}
    (hq : q ∈ s) (huniform : ∀ t ∈ s, t.card = r)
    (hcover : CodimensionOneCovered s) :
    ∃ a : q → V, (∀ x, a x ∉ q) ∧ (∀ x, replacement a x ∈ s) := by
  classical
  have hex : ∀ x : q, ∃ b, b ∉ q ∧ insert b (q.erase (x : V)) ∈ s := by
    intro x
    obtain ⟨t, ht, htq, hface⟩ := hcover q hq (x : V) x.property
    obtain ⟨b, hb, htb⟩ := exists_external_vertex x.property
      ((huniform t ht).trans (huniform q hq).symm) htq hface
    exact ⟨b, hb, htb ▸ ht⟩
  let a : q → V := fun x => Classical.choose (hex x)
  refine ⟨a, ?_, ?_⟩
  · intro x
    exact (Classical.choose_spec (hex x)).1
  · intro x
    exact (Classical.choose_spec (hex x)).2

private lemma base_fan_subset {s : Finset (Finset V)} {q : Finset V}
    {a : q → V} (hq : q ∈ s) (hmem : ∀ x, replacement a x ∈ s) :
    insert q (q.attach.image (replacement a)) ⊆ s := by
  refine Finset.insert_subset_iff.mpr ⟨hq, ?_⟩
  intro t ht
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp ht
  exact hmem x

private lemma card_base_fan {q : Finset V} {a : q → V}
    (ha : ∀ x, a x ∉ q) :
    (insert q (q.attach.image (replacement a))).card = q.card + 1 := by
  have hq : q ∉ q.attach.image (replacement a) := by
    intro h
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp h
    exact replacement_ne_base ha x hx
  rw [Finset.card_insert_of_notMem hq,
    Finset.card_image_of_injective q.attach (replacement_injective ha),
    Finset.card_attach]

/-- A nonempty uniform family with every codimension-one face covered by a
*different* member has at least `r + 1` members. No lower bound on `r` is needed. -/
theorem card_ge_rank_add_one {s : Finset (Finset V)} {r : ℕ}
    (hs : s.Nonempty) (huniform : ∀ q ∈ s, q.card = r)
    (hcover : CodimensionOneCovered s) : r + 1 ≤ s.card := by
  obtain ⟨q, hq⟩ := hs
  obtain ⟨a, ha, hmem⟩ := exists_base_fan hq huniform hcover
  have hbound := Finset.card_le_card (base_fan_subset hq hmem)
  rw [card_base_fan ha, huniform q hq] at hbound
  exact hbound

/-- Once the base and its chosen neighbours exhaust the family, covering a
face of a neighbour forces all the external replacement vertices to agree. -/
private lemma external_vertices_eq {s : Finset (Finset V)} {q : Finset V}
    {a : q → V} (ha : ∀ x, a x ∉ q)
    (hmem : ∀ x, replacement a x ∈ s)
    (hfull : insert q (q.attach.image (replacement a)) = s)
    (hcover : CodimensionOneCovered s) :
    ∀ x y : q, a x = a y := by
  intro x y
  by_cases hxy : x = y
  · exact congrArg a hxy
  have hxyval : (x : V) ≠ (y : V) := fun h => hxy (Subtype.ext h)
  have hy : (y : V) ∈ replacement a x :=
    Finset.mem_insert_of_mem
      (Finset.mem_erase.mpr ⟨Ne.symm hxyval, y.property⟩)
  -- Cover a face of the replacement at x.
  obtain ⟨t, ht, htne, hface⟩ :=
    hcover (replacement a x) (hmem x) (y : V) hy
  have haxy : a x ≠ (y : V) := by
    intro h
    apply ha x
    rw [h]
    exact y.property
  have haxt : a x ∈ t :=
    hface (Finset.mem_erase.mpr ⟨haxy, Finset.mem_insert_self _ _⟩)
  -- The other member contains a_x outside q, so it cannot be the base.
  have htq : t ≠ q := by
    intro h
    exact ha x (h ▸ haxt)
  have htfull : t ∈ insert q (q.attach.image (replacement a)) := by
    rw [hfull]
    exact ht
  have htimage : t ∈ q.attach.image (replacement a) :=
    (Finset.mem_insert.mp htfull).resolve_left htq
  obtain ⟨z, _, hzt⟩ := Finset.mem_image.mp htimage
  have hzx : z ≠ x := by
    intro h
    apply htne
    rw [← hzt, h]
  -- Every base vertex other than x and y is still in the covered face.
  -- If z were a third vertex, it would lie in f_z, which omits z.
  have hzy : z = y := by
    apply Subtype.ext
    by_contra hzyval
    have hzxval : (z : V) ≠ (x : V) := fun h => hzx (Subtype.ext h)
    have hzface : (z : V) ∈ (replacement a x).erase (y : V) :=
      Finset.mem_erase.mpr ⟨hzyval,
        Finset.mem_insert_of_mem
          (Finset.mem_erase.mpr ⟨hzxval, z.property⟩)⟩
    have hztmem : (z : V) ∈ t := hface hzface
    apply omitted_vertex_not_mem ha z
    rw [hzt]
    exact hztmem
  -- Thus t = f_y. Its only vertex outside q is a_y.
  rw [← hzt, hzy] at haxt
  change a x ∈ insert (a y) (q.erase (y : V)) at haxt
  rcases Finset.mem_insert.mp haxt with h | h
  · exact h
  · exact False.elim (ha x (Finset.mem_of_mem_erase h))

/-- At the minimum cardinality, a covered uniform family of `r`-sets, `r ≥ 2`,
is exactly the `r`-element subsets of an `(r + 1)`-element vertex set. -/
theorem eq_powersetCard_of_card_eq_rank_add_one
    {s : Finset (Finset V)} {r : ℕ} (hr : 2 ≤ r)
    (hs : s.Nonempty) (huniform : ∀ q ∈ s, q.card = r)
    (hcover : CodimensionOneCovered s) (hsize : s.card = r + 1) :
    ∃ u : Finset V, u.card = r + 1 ∧ s = u.powersetCard r := by
  obtain ⟨q, hq⟩ := hs
  obtain ⟨a, ha, hmem⟩ := exists_base_fan hq huniform hcover
  have hsubset := base_fan_subset hq hmem
  -- The r distinct neighbours and the base now account for every member.
  have hfull : insert q (q.attach.image (replacement a)) = s :=
    Finset.eq_of_subset_of_card_le hsubset (by
      rw [hsize, card_base_fan ha, huniform q hq])
  have hapex := external_vertices_eq ha hmem hfull hcover
  have hqnonempty : q.Nonempty := by
    apply Finset.card_pos.mp
    rw [huniform q hq]
    omega
  obtain ⟨v, hv⟩ := hqnonempty
  let x₀ : q := ⟨v, hv⟩
  let b : V := a x₀
  let u : Finset V := insert b q
  have hb : b ∉ q := ha x₀
  have hasame : ∀ x : q, a x = b := fun x => hapex x x₀
  have hucard : u.card = r + 1 := by
    change (insert b q).card = r + 1
    rw [Finset.card_insert_of_notMem hb, huniform q hq]
  have hsubpowerset : s ⊆ u.powersetCard r := by
    intro t ht
    refine Finset.mem_powersetCard.mpr ⟨?_, huniform t ht⟩
    have htfull : t ∈ insert q (q.attach.image (replacement a)) := by
      rw [hfull]
      exact ht
    rcases Finset.mem_insert.mp htfull with htq | htimage
    · rw [htq]
      exact Finset.subset_insert b q
    · obtain ⟨x, _, hxt⟩ := Finset.mem_image.mp htimage
      rw [← hxt]
      change insert (a x) (q.erase (x : V)) ⊆ insert b q
      rw [hasame x]
      exact Finset.insert_subset_insert b (Finset.erase_subset _ _)
  refine ⟨u, hucard, Finset.eq_of_subset_of_card_le hsubpowerset ?_⟩
  -- Generic binomial cardinality, with no enumeration of vertex subsets.
  rw [Finset.card_powersetCard, hucard, Nat.choose_succ_self_right, hsize]

end D5.S3.Topology.GraphChains.MinimumSimplicialCycleSupport
