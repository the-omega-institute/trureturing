/- GID: D5/S3/Combinatorics/Graph/EdgeColouring/OddLexCycle/ProductColoring
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/EdgeColouring/OddLexCycle/ProductColoring
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A cyclic palette construction for odd-cycle fibers over a bipartite base. -/

import D5.S3.Combinatorics.Graph.EdgeColouring.OddLexCycle.CycleTemplate

namespace OddLexCycle

open SimpleGraph Finset
open scoped BigOperators

variable {V W α : Type*}

section PaletteConstruction

open Classical

set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false

abbrev Palette (d k : ℕ) := Fin 4 ⊕ (Fin d × Fin (N k))

def blockColor {d k : ℕ} (special t : Fin d) (i j : Fin (N k)) : Palette d k :=
  if t = special ∧ i = j then Sum.inl (missingColor i.val) else Sum.inr (t,i+j)

theorem blockColor_symm {d k : ℕ} (special t : Fin d) (i j : Fin (N k)) :
    blockColor special t i j = blockColor special t j i := by
  by_cases h : i = j
  · rw [h]
  · simp [blockColor, h, Ne.symm h, add_comm]

theorem blockColor_A {d k : ℕ} (special t : Fin d) (i : Fin (N k)) (a : Fin 4) :
    Sum.inl a ∈ Set.range (blockColor special t i) ↔
      t = special ∧ a = missingColor i.val := by
  constructor
  · rintro ⟨j, h⟩
    unfold blockColor at h
    split at h
    · exact ⟨by tauto, (Sum.inl.inj h).symm⟩
    · contradiction
  · rintro ⟨rfl,rfl⟩
    exact ⟨i, by simp [blockColor]⟩

theorem blockColor_B {d k : ℕ} (special t s : Fin d) (i j : Fin (N k)) :
    Sum.inr (s,j) ∈ Set.range (blockColor special t i) ↔
      t = s ∧ (t ≠ special ∨ j ≠ i+i) := by
  constructor
  · rintro ⟨l, h⟩
    unfold blockColor at h
    split at h
    · contradiction
    · obtain ⟨ht,hj⟩ := Prod.mk.inj (Sum.inr.inj h)
      refine ⟨ht, ?_⟩
      by_contra! hn
      have : l = i := add_left_cancel (hj.trans hn.2)
      tauto
  · rintro ⟨rfl, h⟩
    by_cases ht : t = special
    · have hj : j ∈ ({i+i}ᶜ : Set (Fin (N k))) :=
        h.elim (fun hne => (hne ht).elim) id
      rw [← cyclic_deleted_col i] at hj
      obtain ⟨l, hl, he⟩ := hj
      have hn : ¬ (t = special ∧ i = l) := fun hdiag => hl hdiag.2.symm
      exact ⟨l, by simp [blockColor, hn, add_comm i l, he]⟩
    · have hj : j ∈ Set.range (fun l => i+l) := by
        rw [cyclic_full_row i]
        exact Set.mem_univ _
      obtain ⟨l, hl⟩ := hj
      exact ⟨l, by simp [blockColor, ht, hl]⟩

def localVertex {d k : ℕ} (special : Fin d) (left : Bool) (i : Fin (N k)) : Palette d k :=
  if left then Sum.inl (vertexColor i.val) else Sum.inr (special,i+i)

def internalColor {d k : ℕ} (special : Fin d) (left matched : Bool)
    (i j : Fin (N k)) : Palette d k :=
  if left && !matched then Sum.inr (special, if j = i+1 then i else j)
  else Sum.inl (cycleEdge i j)

theorem internalColor_symm_on_cycle {d k : ℕ} (special : Fin d) (left matched : Bool)
    {i j : Fin (N k)} (h : (cycleGraph (N k)).Adj i j) :
    internalColor special left matched i j = internalColor special left matched j i := by
  have f (i : Fin (N k)) : ¬ (i = (i+1)+1) := by
    intro hi
    exact cyclic_prev_ne_next i (sub_eq_iff_eq_add.mpr hi)
  rcases cycleAdj.mp h with rfl | rfl
  · simp [internalColor, f, cycleEdge_symm]
  · simp [internalColor, f, cycleEdge_symm]

noncomputable def localColors {d k : ℕ} (special : Fin d) (tags : Set (Fin d))
    (left : Bool) (i : Fin (N k)) : Set (Palette d k) := by
  classical
  let matched : Bool := decide (special ∈ tags)
  exact {localVertex special left i,
    internalColor special left matched i (i-1),
    internalColor special left matched i (i+1)} ∪
    ⋃ t ∈ tags, Set.range (blockColor special t i)

def AColors {d k : ℕ} (S : Set (Palette d k)) : Set (Fin 4) :=
  Sum.inl ⁻¹' S

def BColors {d k : ℕ} (t : Fin d) (S : Set (Palette d k)) : Set (Fin (N k)) :=
  (fun j => Sum.inr (t,j)) ⁻¹' S

theorem localColors_A {d k : ℕ} (special : Fin d) (tags : Set (Fin d))
    (left : Bool) (i : Fin (N k)) :
    AColors (localColors special tags left i) =
      if left then (if special ∈ tags then Set.univ else {vertexColor i.val})
      else (if special ∈ tags then {vertexColor i.val}ᶜ
        else {forwardColor (i-1).val, forwardColor i.val}) := by
  classical
  have hTemplate := template_colors i
  dsimp only at hTemplate
  ext a
  have ht : (∃ t, t ∈ tags ∧ t = special ∧ a = missingColor i.val) ↔
      special ∈ tags ∧ a = missingColor i.val := by aesop
  have h₁ := Set.ext_iff.mp hTemplate.2.2.2.1 a
  have h₂ := Set.ext_iff.mp hTemplate.2.2.2.2 a
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_compl_iff] at h₁ h₂
  cases left <;> by_cases hm : special ∈ tags
  all_goals
    simp only [AColors, Set.mem_preimage, localColors, localVertex, internalColor,
      hm, decide_true, decide_false, Bool.false_and, Bool.not_true, Bool.not_false,
      Bool.true_and, Bool.false_eq_true, ite_false, ite_true, cycleEdge_prev, cycleEdge_next,
      cyclic_prev_ne_next, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_iUnion,
      Sum.inl.injEq, Sum.inl_ne_inr, false_or, blockColor_A, ht, true_and, false_and,
      Set.mem_univ, Set.mem_compl_iff]
    simp only [exists_prop, ht, hm]; tauto

theorem localColors_B {d k : ℕ} (special : Fin d) (tags : Set (Fin d))
    (left : Bool) (i : Fin (N k)) :
    BColors special (localColors special tags left i) =
      if left then (if special ∈ tags then {i+i}ᶜ else {i-1,i})
      else (if special ∈ tags then Set.univ else {i+i}) := by
  classical
  ext a
  have ht : (∃ t, t ∈ tags ∧ t = special ∧ (t ≠ special ∨ a ≠ i+i)) ↔
      special ∈ tags ∧ a ≠ i+i := by grind
  cases left <;> by_cases hm : special ∈ tags <;>
    simp only [BColors, Set.mem_preimage, localColors, localVertex, internalColor,
      hm, decide_true, decide_false, Bool.false_and, Bool.not_true, Bool.not_false,
      Bool.true_and, Bool.false_eq_true, ite_false, ite_true, cyclic_prev_ne_next,
      Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_iUnion,
      Sum.inr.injEq, Sum.inr_ne_inl, Prod.mk.injEq, true_and, false_and, false_or,
      blockColor_B, exists_prop, ht, Set.mem_univ, Set.mem_compl_iff] <;> tauto

theorem vertexColor_ne_missing {k : ℕ} (i : Fin (N k)) :
    vertexColor i.val ≠ missingColor i.val := by
  have h := (template_colors i).2.2.2.1
  have hm : vertexColor i.val ∈ ({missingColor i.val} : Set (Fin 4))ᶜ := by
    rw [← h]
    exact Or.inl rfl
  exact hm

theorem cycleEdge_ne_missing {k : ℕ} {i j : Fin (N k)} (h : (cycleGraph (N k)).Adj i j) :
    cycleEdge i j ≠ missingColor i.val := by
  have ht := (template_colors i).2.2.2.1
  have hj : j ∈ (cycleGraph (N k)).neighborSet i := h
  rw [cycleNeighbors] at hj
  have hm : cycleEdge i j ∈ ({missingColor i.val} : Set (Fin 4))ᶜ := by
    rw [← ht]
    rcases hj with rfl | rfl
    · rw [cycleEdge_prev]
      exact Or.inr (Or.inl rfl)
    · rw [cycleEdge_next]
      exact Or.inr (Or.inr rfl)
  exact hm

theorem blockColor_inj {d k : ℕ} (special : Fin d) (i : Fin (N k))
    {t s : Fin d} {j l : Fin (N k)} (h : blockColor special t i j = blockColor special s i l) :
    t = s ∧ j = l := by
  unfold blockColor at h
  split at h <;> split at h
  · rename_i h₁ h₂
    exact ⟨h₁.1.trans h₂.1.symm, h₁.2.symm.trans h₂.2⟩
  · contradiction
  · contradiction
  · obtain ⟨h₁,h₂⟩ := Prod.mk.inj (Sum.inr.inj h)
    exact ⟨h₁, add_left_cancel h₂⟩

section Product

variable {d k : ℕ} {G : SimpleGraph V}
variable (c : G.lineGraph.Coloring (Fin d)) (special : Fin d)
variable (left : V → Bool)

def incidentTags (x : V) : Set (Fin d) :=
  { t | ∃ (y : V) (h : G.Adj x y), c (edgeOf h) = t }

noncomputable def productEdge (x y : V × Fin (N k)) : Palette d k :=
  if h : G.Adj x.1 y.1 then blockColor special (c (edgeOf h)) x.2 y.2
  else internalColor special (left x.1) (decide (special ∈ incidentTags c x.1)) x.2 y.2

theorem productEdge_external {x y : V × Fin (N k)} (h : G.Adj x.1 y.1) :
    productEdge c special left x y = blockColor special (c (edgeOf h)) x.2 y.2 := by
  simp [productEdge, h]

theorem productEdge_internal (x : V) (i j : Fin (N k)) :
    productEdge c special left (x,i) (x,j) =
      internalColor special (left x) (decide (special ∈ incidentTags c x)) i j := by
  simp [productEdge]

theorem productEdge_symm_on_adj {x y : V × Fin (N k)}
    (h : (lex G (cycleGraph (N k))).Adj x y) :
    productEdge c special left x y = productEdge c special left y x := by
  rcases x with ⟨x,i⟩
  rcases y with ⟨y,j⟩
  rcases h with h | ⟨rfl,h⟩
  · rw [productEdge_external _ _ _ h, productEdge_external _ _ _ h.symm, edgeOf_symm]
    exact blockColor_symm _ _ _ _
  · rw [productEdge_internal, productEdge_internal]
    exact internalColor_symm_on_cycle _ _ _ h

noncomputable def productEdgeSymm (x y : V × Fin (N k)) : Palette d k :=
  if (lex G (cycleGraph (N k))).Adj x y then productEdge c special left x y else Sum.inl 0

theorem productEdgeSymm_eq {x y : V × Fin (N k)} (h : (lex G (cycleGraph (N k))).Adj x y) :
    productEdgeSymm c special left x y = productEdge c special left x y := by
  simp [productEdgeSymm,h]

theorem productEdgeSymm_symm (x y : V × Fin (N k)) :
    productEdgeSymm c special left x y = productEdgeSymm c special left y x := by
  by_cases h : (lex G (cycleGraph (N k))).Adj x y
  · rw [productEdgeSymm_eq _ _ _ h, productEdgeSymm_eq _ _ _ h.symm]
    exact productEdge_symm_on_adj c special left h
  · have hs : ¬ (lex G (cycleGraph (N k))).Adj y x := fun hs => h hs.symm
    simp [productEdgeSymm,h,hs]

theorem product_incident_colors (x : V) (i : Fin (N k)) :
    insert (localVertex special (left x) i)
      (productEdgeSymm c special left (x,i) '' (lex G (cycleGraph (N k))).neighborSet (x,i))
      = localColors special (incidentTags c x) (left x) i := by
  classical
  ext a
  simp only [Set.mem_insert_iff, Set.mem_image, localColors, Set.mem_union, Set.mem_iUnion,
    Set.mem_singleton_iff]
  constructor
  · rintro (hv | ⟨⟨y,j⟩, hj, ha⟩)
    · exact Or.inl (Or.inl hv)
    have hadj : (lex G (cycleGraph (N k))).Adj (x,i) (y,j) := hj
    rw [productEdgeSymm_eq _ _ _ hadj] at ha
    rcases hadj with hb | ⟨rfl,hj⟩
    · rw [productEdge_external _ _ _ hb] at ha
      exact Or.inr ⟨c (edgeOf hb), ⟨y,hb,rfl⟩, j, ha⟩
    · rw [productEdge_internal] at ha
      have hmem : j ∈ (cycleGraph (N k)).neighborSet i := hj
      rw [cycleNeighbors] at hmem
      rcases hmem with rfl | rfl
      · exact Or.inl (Or.inr (Or.inl ha.symm))
      · exact Or.inl (Or.inr (Or.inr ha.symm))
  · rintro ((hv | hp | hn) | ⟨t,⟨y,hy,rfl⟩,j,ha⟩)
    · exact Or.inl hv
    · have h : (lex G (cycleGraph (N k))).Adj (x,i) (x,i-1) :=
        Or.inr ⟨rfl, cycleAdj.mpr (Or.inr (by simp))⟩
      exact Or.inr ⟨(x,i-1),h, by rw [productEdgeSymm_eq _ _ _ h, productEdge_internal, hp]⟩
    · have h : (lex G (cycleGraph (N k))).Adj (x,i) (x,i+1) :=
        Or.inr ⟨rfl, cycleAdj.mpr (Or.inl rfl)⟩
      exact Or.inr ⟨(x,i+1),h, by rw [productEdgeSymm_eq _ _ _ h, productEdge_internal, hn]⟩
    · have h : (lex G (cycleGraph (N k))).Adj (x,i) (y,j) := Or.inl hy
      exact Or.inr ⟨(y,j),h, by rwa [productEdgeSymm_eq _ _ _ h, productEdge_external _ _ _ hy]⟩

theorem internalColor_inj (x : V) (i : Fin (N k)) :
    Set.InjOn (internalColor special (left x) (decide (special ∈ incidentTags c x)) i)
      ((cycleGraph (N k)).neighborSet i) := by
  intro j hj l hl he
  cases hside : left x
  · apply cycleEdge_inj i hj hl
    simpa [internalColor, hside] using he
  · by_cases hm : special ∈ incidentTags c x
    · apply cycleEdge_inj i hj hl
      simpa [internalColor, hside, hm] using he
    · have hi : i-1 ≠ i := by
        intro hn
        have h : (cycleGraph (N k)).Adj i (i-1) := cycleAdj.mpr (Or.inr (by simp))
        exact h.ne hn.symm
      rw [cycleNeighbors] at hj hl
      rcases hj with rfl | rfl <;> rcases hl with rfl | rfl
      · rfl
      · exact (hi (by simpa only [internalColor, hside, hm, decide_false, Bool.not_false,
          Bool.true_and, ite_true, cyclic_prev_ne_next, ite_false, Sum.inr.injEq,
          Prod.mk.injEq, true_and] using he)).elim
      · have he' := he.symm
        simp [internalColor, hside, hm, cyclic_prev_ne_next] at he'

      · rfl

theorem internal_external_ne (x : V) (i : Fin (N k)) {j l : Fin (N k)}
    (hj : (cycleGraph (N k)).Adj i j) {t : Fin d} (ht : t ∈ incidentTags c x) :
    internalColor special (left x) (decide (special ∈ incidentTags c x)) i j ≠
      blockColor special t i l := by
  unfold internalColor blockColor
  split
  · rename_i hb
    have hn : special ∉ incidentTags c x := by
      intro hh
      simp [hh] at hb
    have hne : t ≠ special := fun he => hn (he ▸ ht)
    simp [hne, Ne.symm hne]
  · split
    · simpa using cycleEdge_ne_missing hj
    · simp

theorem productEdgeSymm_inj (x : V × Fin (N k)) :
    Set.InjOn (productEdgeSymm c special left x) ((lex G (cycleGraph (N k))).neighborSet x) := by
  rintro ⟨y,j⟩ hy ⟨z,l⟩ hz he
  rcases x with ⟨x,i⟩
  have hy' : (lex G (cycleGraph (N k))).Adj (x,i) (y,j) := hy
  have hz' : (lex G (cycleGraph (N k))).Adj (x,i) (z,l) := hz
  rw [productEdgeSymm_eq _ _ _ hy', productEdgeSymm_eq _ _ _ hz'] at he
  rcases hy' with hy' | ⟨rfl,hy'⟩ <;> rcases hz' with hz' | ⟨rfl,hz'⟩
  · rw [productEdge_external _ _ _ hy', productEdge_external _ _ _ hz'] at he
    obtain ⟨ht,rfl⟩ := blockColor_inj special i he
    congr 1
    by_contra hn
    exact c.valid (lineGraph_adj_iff_exists.mpr
      ⟨fun h => hn (edgeOf_injective hy' hz' h), x, by simp [edgeOf], by simp [edgeOf]⟩) ht
  · rw [productEdge_external _ _ _ hy', productEdge_internal] at he
    exact (internal_external_ne c special left x i hz' ⟨y,hy',rfl⟩ he.symm).elim
  · rw [productEdge_internal, productEdge_external _ _ _ hz'] at he
    exact (internal_external_ne c special left x i hy' ⟨z,hz',rfl⟩ he).elim
  · rw [productEdge_internal, productEdge_internal] at he
    exact congrArg (x, ·) (internalColor_inj c special left x i hy' hz' he)

theorem productVertex_valid (bip : ∀ {x y : V}, G.Adj x y → left x ≠ left y)
    {x y : V × Fin (N k)} (h : (lex G (cycleGraph (N k))).Adj x y) :
    localVertex special (left x.1) x.2 ≠ localVertex special (left y.1) y.2 := by
  rcases x with ⟨x,i⟩
  rcases y with ⟨y,j⟩
  rcases h with hx | ⟨rfl,h⟩
  · have hne := bip hx
    cases hx₁ : left x <;> cases hy₁ : left y <;> simp [localVertex, hx₁, hy₁] at *
  · cases hside : left x
    · simpa [localVertex, hside, Fin.ext_iff] using
        (show i+i ≠ j+j from fun he => h.ne (cyclic_double_injective he))
    · have hv := (cycleVertices k).valid h
      change vertexColor i.val ≠ vertexColor j.val at hv
      simpa [localVertex, hside] using hv

theorem product_incident_ne (x y : V × Fin (N k))
    (h : (lex G (cycleGraph (N k))).Adj x y) :
    localVertex special (left x.1) x.2 ≠ productEdgeSymm c special left x y := by
  rcases x with ⟨x,i⟩
  rcases y with ⟨y,j⟩
  rw [productEdgeSymm_eq _ _ _ h]
  rcases h with hb | ⟨rfl,hc⟩
  · rw [productEdge_external _ _ _ hb]
    cases hside : left x
    · unfold blockColor
      split
      · simp [localVertex,hside]
      · rename_i hn
        intro he
        obtain ⟨ht,hi⟩ := Prod.mk.inj (Sum.inr.inj he)
        exact hn ⟨ht.symm, (add_left_cancel hi)⟩
    · unfold blockColor
      split
      · simpa [localVertex,hside] using vertexColor_ne_missing i
      · simp [localVertex,hside]
  · rw [productEdge_internal]
    cases hside : left x
    · simp [localVertex, internalColor, hside]
    · by_cases ht : special ∈ incidentTags c x
      · have hv := cycleEdge_inc hc
        change vertexColor i.val ≠ cycleEdge i j at hv
        simpa [localVertex, internalColor, hside, ht] using hv
      · simp [localVertex, internalColor, hside, ht]

noncomputable def productTotal (bip : ∀ {x y : V}, G.Adj x y → left x ≠ left y) :
    Total (lex G (cycleGraph (N k))) (Palette d k) :=
  Total.ofNeighbors _ (Coloring.mk (fun x => localVertex special (left x.1) x.2)
    (productVertex_valid special left bip))
    (productEdgeSymm c special left) (productEdgeSymm_symm c special left)
    (productEdgeSymm_inj c special left) (fun h => product_incident_ne c special left _ _ h)

theorem productTotal_colors (bip : ∀ {x y : V}, G.Adj x y → left x ≠ left y)
    (x : V) (i : Fin (N k)) :
    (productTotal c special left bip).colors (x,i) =
      localColors special (incidentTags c x) (left x) i := by
  unfold productTotal
  erw [Total.colors_ofNeighbors]
  exact product_incident_colors c special left x i

end Product


private theorem localColors_internal_avd {d k : ℕ} (special : Fin d) (tags : Set (Fin d))
    (side : Bool) {i j : Fin (N k)} (h : (cycleGraph (N k)).Adj i j) :
    localColors special tags side i ≠ localColors special tags side j := by
  intro he
  have hB := congrArg (BColors special) he
  have hA := congrArg AColors he
  rw [localColors_B, localColors_B] at hB
  rw [localColors_A, localColors_A] at hA
  have hv : vertexColor i.val ≠ vertexColor j.val := (cycleVertices k).valid h
  have hd : i+i ≠ j+j := fun he => h.ne (cyclic_double_injective he)
  cases side <;> by_cases hm : special ∈ tags <;> simp only [hm, ite_true, ite_false,
    Bool.false_eq_true] at hB hA
  · exact hv (Set.singleton_injective (compl_injective hA))
  · exact hd (Set.singleton_injective hB)
  · exact hd (Set.singleton_injective (compl_injective hB))
  · exact hv (Set.singleton_injective hA)

private theorem localColors_external_avd {d k : ℕ} (special : Fin d)
    (tagsX tagsY : Set (Fin d)) (i j : Fin (N k)) :
    localColors special tagsX true i ≠ localColors special tagsY false j := by
  intro he
  have h := congrArg AColors he
  rw [localColors_A, localColors_A] at h
  have hp := (template_colors j).2.1
  have hq := (template_colors j).1
  by_cases hx : special ∈ tagsX
  · have hmem : vertexColor j.val ∈ AColors (localColors special tagsY false j) := by
      rw [← congrArg AColors he, localColors_A]
      simp [hx]
    rw [localColors_A] at hmem
    by_cases hy : special ∈ tagsY <;> simp [hy, hp, hq] at hmem
  · have hm (a : Fin 4) (ha : a = forwardColor (j-1).val ∨ a = forwardColor j.val) :
        a ∈ AColors (localColors special tagsY false j) := by
      rw [localColors_A]
      by_cases hy : special ∈ tagsY
      · simp only [Bool.false_eq_true, ite_false, hy, ite_true, Set.mem_compl_iff,
          Set.mem_singleton_iff]
        exact ha.elim (fun he => he.symm ▸ hq.symm) (fun he => he.symm ▸ hp.symm)
      · simpa [hy] using ha
    have eqV (a : Fin 4) (ha : a = forwardColor (j-1).val ∨ a = forwardColor j.val) :
        a = vertexColor i.val := by
      have ha' := hm a ha
      rw [← congrArg AColors he, localColors_A] at ha'
      simpa [hx] using ha'
    exact (template_colors j).2.2.1 ((eqV _ (Or.inl rfl)).trans (eqV _ (Or.inr rfl)).symm)

theorem productTotal_avd {V : Type*} {d k : ℕ} {G : SimpleGraph V}
    (c : G.lineGraph.Coloring (Fin d)) (special : Fin d) (left : V → Bool)
    (bip : ∀ {x y : V}, G.Adj x y → left x ≠ left y) :
    (productTotal (k := k) c special left bip).AVD := by
  intro x y h
  rcases x with ⟨x,i⟩
  rcases y with ⟨y,j⟩
  rw [productTotal_colors, productTotal_colors]
  rcases h with h | ⟨rfl,h⟩
  · have hs := bip h
    cases hx : left x <;> cases hy : left y
    · exact (hs (hx.trans hy.symm)).elim
    · exact (localColors_external_avd special _ _ j i).symm
    · exact localColors_external_avd special _ _ i j
    · exact (hs (hx.trans hy.symm)).elim
  · exact localColors_internal_avd special _ _ h

def Total.recolor {G : SimpleGraph V} {β : Type*} (c : Total G α) (f : α ↪ β) : Total G β where
  vertex := Coloring.mk (fun x => f (c.vertex x)) (fun h => fun he => c.vertex.valid h (f.injective he))
  edge := Coloring.mk (fun x => f (c.edge x)) (fun h => fun he => c.edge.valid h (f.injective he))
  incident := fun h he => c.incident h (f.injective he)

theorem Total.recolor_colors {G : SimpleGraph V} {β : Type*} (c : Total G α) (f : α ↪ β) (x : V) :
    (c.recolor f).colors x = f '' c.colors x := by
  ext a
  constructor
  · rintro ⟨i, he⟩
    exact ⟨c.atVertex x i, ⟨i,rfl⟩, (show f (c.atVertex x i) = a by cases i <;> exact he)⟩
  · rintro ⟨_, ⟨i, rfl⟩, he⟩
    exact ⟨i, by cases i <;> exact he⟩

theorem Total.recolor_avd {G : SimpleGraph V} {β : Type*} (c : Total G α) (f : α ↪ β)
    (hc : c.AVD) : (c.recolor f).AVD := by
  intro u v h he
  rw [Total.recolor_colors, Total.recolor_colors] at he
  exact hc h (Set.image_injective.mpr f.injective he)

theorem avdColorable_mono {G : SimpleGraph V} {a b : ℕ} (h : a ≤ b)
    (hc : AVDColorable G a) : AVDColorable G b := by
  obtain ⟨c,hc⟩ := hc
  let f : Fin a ↪ Fin b := ⟨Fin.castLE h, Fin.castLE_injective h⟩
  exact ⟨c.recolor f, c.recolor_avd f hc⟩

theorem lex_odd_cycle_upper [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.IsBipartite) (hd : 0 < G.maxDegree) (k : ℕ) :
    AVDColorable (lex G (cycleGraph (N k))) (N k * G.maxDegree + 4) := by
  obtain ⟨c⟩ := bipartite_lineGraph_colorable G hG
  obtain ⟨b⟩ := hG
  let left (x : V) : Bool := decide (b x = 0)
  have hb {x y : V} (h : G.Adj x y) : left x ≠ left y := by
    have hne := b.valid h
    have hx : (b x).val < 2 := (b x).isLt
    have hy : (b y).val < 2 := (b y).isLt
    simp only [left, ne_eq, decide_eq_decide, Fin.ext_iff, Fin.val_zero] at *
    omega
  let special : Fin G.maxDegree := ⟨0,hd⟩
  let pal : Palette G.maxDegree k ≃ Fin (N k * G.maxDegree + 4) :=
    Fintype.equivOfCardEq (by simp [Nat.mul_comm, Nat.add_comm])
  exact ⟨(productTotal c special left hb).recolor pal.toEmbedding,
    (productTotal c special left hb).recolor_avd _ (productTotal_avd c special left hb)⟩

theorem lex_odd_cycle_exact [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.IsBipartite) (hd : 0 < G.maxDegree)
    (k q : ℕ) :
    AVDColorable (lex G (cycleGraph (N k))) q ↔ N k * G.maxDegree + 4 ≤ q := by
  constructor
  · exact lex_cycle_lower_bound G (2*k)
  · intro h
    exact avdColorable_mono h (lex_odd_cycle_upper G hG hd k)


end PaletteConstruction

end OddLexCycle
