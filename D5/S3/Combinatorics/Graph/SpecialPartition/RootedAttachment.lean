/- GID: D5/S3/Combinatorics/Graph/SpecialPartition/RootedAttachment
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/SpecialPartition/RootedAttachment
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Rooted attachments preserve core and fiber distances and separate distant tips from vertices outside their fiber. -/

import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum

set_option autoImplicit false

open scoped ENat
open SimpleGraph

namespace SimpleGraph.RootedAttachment

variable {V I : Type*} {W : I → Type*}

abbrev Vertex (V : Type*) (W : I → Type*) (root : ∀ i, W i) :=
  V ⊕ (Σ i, {x : W i // x ≠ root i})

variable (site : I ↪ V) (root : ∀ i, W i)

noncomputable instance [Fintype V] [Fintype I] [∀ i, Fintype (W i)] :
    Fintype (Vertex V W root) := by
  classical
  unfold Vertex
  infer_instance

/-- The root of a gadget is identified with its selected core vertex. -/
noncomputable def fiber (i : I) (x : W i) : Vertex V W root := by
  classical
  exact if h : x = root i then .inl (site i) else .inr ⟨i, ⟨x, h⟩⟩

@[simp] theorem fiber_root (i : I) : fiber site root i (root i) = .inl (site i) := by
  classical
  simp [fiber]

theorem fiber_injective (i : I) : Function.Injective (fiber site root i) := by
  classical
  intro x y h
  by_cases hx : x = root i <;> by_cases hy : y = root i
  · exact hx.trans hy.symm
  · simp [fiber, hx, hy] at h
  · simp [fiber, hx, hy] at h
  · simpa [fiber, hx, hy] using h

/-- Collapse each gadget to its selected core vertex. -/
def coreRetract : Vertex V W root → V
  | .inl x => x
  | .inr p => site p.1

@[simp] theorem coreRetract_fiber (i : I) (x : W i) :
    coreRetract site root (fiber site root i x) = site i := by
  classical
  by_cases h : x = root i <;> simp [fiber, h, coreRetract]

theorem mem_range_fiber_iff (i : I) (z : Vertex V W root) :
    z ∈ Set.range (fiber site root i) ↔ coreRetract site root z = site i := by
  classical
  constructor
  · rintro ⟨x, rfl⟩
    exact coreRetract_fiber site root i x
  · rcases z with x | ⟨j, x, hx⟩
    · intro h
      exact ⟨root i, (fiber_root site root i).trans (congrArg Sum.inl h.symm)⟩
    · intro h
      have hij : j = i := site.injective h
      subst j
      exact ⟨x, by simp [fiber, hx]⟩

/-- Retain the vertex in the selected gadget and send all exterior vertices to its root. -/
noncomputable def fiberRetract (i : I) (z : Vertex V W root) : W i := by
  classical
  exact if h : z ∈ Set.range (fiber site root i) then h.choose else root i

@[simp] theorem fiberRetract_fiber (i : I) (x : W i) :
    fiberRetract site root i (fiber site root i x) = x := by
  classical
  unfold fiberRetract
  rw [dite_eq_left (Set.mem_range_self x)]
  exact fiber_injective site root i (Exists.choose_spec (Set.mem_range_self x))

private theorem fiberRetract_of_outside (i : I) {z : Vertex V W root}
    (hz : z ∉ Set.range (fiber site root i)) : fiberRetract site root i z = root i := by
  classical
  simp [fiberRetract, hz]

@[simp] theorem fiberRetract_core (i : I) (x : V) :
    fiberRetract site root i (.inl x) = root i := by
  classical
  by_cases h : x = site i
  · subst x
    rw [← fiber_root site root i, fiberRetract_fiber]
  · exact fiberRetract_of_outside site root i ((mem_range_fiber_iff site root i _).not.mpr h)

variable (C : SimpleGraph V) (G : ∀ i, SimpleGraph (W i))

/-- The ambient edges are exactly the core edges and the images of gadget edges. -/
noncomputable def graph : SimpleGraph (Vertex V W root) :=
  C.map Sum.inl ⊔ ⨆ i, (G i).map (fiber site root i)

theorem adj_iff {x y : Vertex V W root} :
    (graph site root C G).Adj x y ↔
      (∃ a b, C.Adj a b ∧ Sum.inl a = x ∧ Sum.inl b = y) ∨
      ∃ i a b, (G i).Adj a b ∧ fiber site root i a = x ∧ fiber site root i b = y := by
  rw [graph, sup_adj, iSup_adj]
  exact or_congr
    (map_adj (⟨Sum.inl, Sum.inl_injective⟩ : V ↪ Vertex V W root) C x y)
    (exists_congr fun i => map_adj ⟨fiber site root i, fiber_injective site root i⟩ (G i) x y)

private def coreHom : C →g graph site root C G where
  toFun := Sum.inl
  map_rel' h := (adj_iff site root C G).mpr (.inl ⟨_, _, h, rfl, rfl⟩)

private noncomputable def fiberHom (i : I) : G i →g graph site root C G where
  toFun := fiber site root i
  map_rel' h := (adj_iff site root C G).mpr (.inr ⟨i, _, _, h, rfl, rfl⟩)

private theorem coreRetract_step {x y : Vertex V W root} (h : (graph site root C G).Adj x y) :
    coreRetract site root x = coreRetract site root y ∨
      C.Adj (coreRetract site root x) (coreRetract site root y) := by
  rcases (adj_iff site root C G).mp h with ⟨a, b, hab, rfl, rfl⟩ | ⟨i, a, b, _, rfl, rfl⟩
  · exact .inr hab
  · exact .inl (by simp)

private theorem fiberRetract_step (i : I) {x y : Vertex V W root} (h : (graph site root C G).Adj x y) :
    fiberRetract site root i x = fiberRetract site root i y ∨
      (G i).Adj (fiberRetract site root i x) (fiberRetract site root i y) := by
  classical
  rcases (adj_iff site root C G).mp h with ⟨a, b, _, rfl, rfl⟩ | ⟨j, a, b, hab, rfl, rfl⟩
  · exact .inl (by simp)
  · by_cases hji : j = i
    · subst j
      exact .inr (by simpa using hab)
    · have outside (z : W j) : fiber site root j z ∉ Set.range (fiber site root i) := by
        rw [mem_range_fiber_iff, coreRetract_fiber]
        exact fun h => hji (site.injective h)
      exact .inl (by rw [fiberRetract_of_outside site root i (outside a),
        fiberRetract_of_outside site root i (outside b)])

private theorem shorten_walk {A B : Type*} {F : SimpleGraph A} {H : SimpleGraph B}
    (f : A → B) (step : ∀ {x y}, F.Adj x y → f x = f y ∨ H.Adj (f x) (f y))
    {x y : A} (p : F.Walk x y) :
    ∃ q : H.Walk (f x) (f y), q.length ≤ p.length := by
  induction p with
  | nil => exact ⟨.nil, le_rfl⟩
  | cons h p ih =>
    obtain ⟨q, hq⟩ := ih
    rcases step h with he | ha
    · exact ⟨q.copy he.symm rfl, by simpa using hq.trans (Nat.le_succ _)⟩
    · exact ⟨.cons ha q, Nat.succ_le_succ hq⟩

private theorem edist_le_of_shorten {A B : Type*} {F : SimpleGraph A} {H : SimpleGraph B}
    (f : A → B) (step : ∀ {x y}, F.Adj x y → f x = f y ∨ H.Adj (f x) (f y))
    (x y : A) : H.edist (f x) (f y) ≤ F.edist x y := by
  apply le_iInf
  intro p
  obtain ⟨q, hq⟩ := shorten_walk f step p
  exact q.edist_le.trans (ENat.natCast_le_natCast.mpr hq)

theorem edist_core (x y : V) :
    (graph site root C G).edist (.inl x) (.inl y) = C.edist x y := by
  apply le_antisymm
  · exact edist_le_of_shorten (coreHom site root C G)
      (fun h => .inr ((coreHom site root C G).map_adj h)) x y
  · exact edist_le_of_shorten (coreRetract site root) (coreRetract_step site root C G) (.inl x) (.inl y)

theorem edist_fiber (i : I) (x y : W i) :
    (graph site root C G).edist (fiber site root i x) (fiber site root i y) = (G i).edist x y := by
  apply le_antisymm
  · exact edist_le_of_shorten (fiberHom site root C G i)
      (fun h => .inr ((fiberHom site root C G i).map_adj h)) x y
  · simpa using edist_le_of_shorten (fiberRetract site root i)
      (fiberRetract_step site root C G i) (fiber site root i x) (fiber site root i y)

private theorem eq_root_of_adj_outside (i : I) {x y : Vertex V W root}
    (h : (graph site root C G).Adj x y)
    (hx : x ∈ Set.range (fiber site root i)) (hy : y ∉ Set.range (fiber site root i)) :
    x = fiber site root i (root i) := by
  rcases (adj_iff site root C G).mp h with ⟨a, b, _, rfl, rfl⟩ | ⟨j, a, b, _, rfl, rfl⟩
  · rw [mem_range_fiber_iff] at hx
    rw [fiber_root]
    exact congrArg Sum.inl hx
  · rw [mem_range_fiber_iff, coreRetract_fiber] at hx
    have hj := site.injective hx
    subst j
    exact (hy (Set.mem_range_self b)).elim

/-- A walk to the exterior has a strictly shorter prefix ending at the gadget root. -/
private theorem walk_prefix_to_root (i : I) {x y : Vertex V W root}
    (p : (graph site root C G).Walk x y)
    (hx : x ∈ Set.range (fiber site root i)) (hy : y ∉ Set.range (fiber site root i)) :
    ∃ q : (graph site root C G).Walk x (fiber site root i (root i)),
      ∃ r : (graph site root C G).Walk (fiber site root i (root i)) y,
        q.append r = p ∧ 0 < r.length := by
  classical
  induction p with
  | nil => exact (hy hx).elim
  | @cons a b c h p ih =>
    by_cases hb : b ∈ Set.range (fiber site root i)
    · obtain ⟨q, r, hsplit, hr⟩ := ih hb hy
      exact ⟨.cons h q, r, by rw [Walk.cons_append, hsplit], hr⟩
    · have ha := eq_root_of_adj_outside site root C G i h hx hb
      generalize fiber site root i (root i) = v at ha ⊢
      subst v
      exact ⟨.nil, .cons h p, rfl, Nat.zero_lt_succ _⟩

theorem lt_edist_outside (i : I) (tip : W i) {z : Vertex V W root} {d : ℕ}
    (hd : (G i).edist tip (root i) = d) (hz : z ∉ Set.range (fiber site root i)) :
    (d : ℕ∞) < (graph site root C G).edist (fiber site root i tip) z := by
  by_cases h : (graph site root C G).Reachable (fiber site root i tip) z
  · obtain ⟨p, hp⟩ := h.exists_walk_length_eq_edist
    obtain ⟨q, r, rfl, hr⟩ := walk_prefix_to_root site root C G i p (Set.mem_range_self tip) hz
    have hq : q.length < (q.append r).length := by
      rw [Walk.length_append]
      exact Nat.lt_add_of_pos_right hr
    rw [← hp]
    have hbound := q.edist_le
    rw [edist_fiber, hd] at hbound
    exact hbound.trans_lt (ENat.natCast_lt_natCast.mpr hq)
  · rw [edist_eq_top_of_not_reachable h]
    exact ENat.natCast_lt_top d

end SimpleGraph.RootedAttachment
