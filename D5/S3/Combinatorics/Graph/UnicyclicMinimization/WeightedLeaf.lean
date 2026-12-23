/- GID: D5/S3/Combinatorics/Graph/UnicyclicMinimization/WeightedLeaf
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Counts connected vertex sets after attaching leaves or extending a path. -/

import D5.S3.Combinatorics.Graph.UnicyclicMinimization.Score
import Mathlib.Data.Finset.Option

open Finset SimpleGraph

namespace D5.S3.Combinatorics.Graph.UnicyclicMinimization.Score

/-- Add a new vertex, `none`, joined only to `some r`. -/
def addLeaf {V : Type*} (G : SimpleGraph V) (r : V) : SimpleGraph (Option V) where
  Adj x y := match x, y with
    | none, none => False
    | none, some y => y = r
    | some x, none => x = r
    | some x, some y => G.Adj x y
  symm := ⟨by intro x y; cases x <;> cases y <;> simp [adj_comm]⟩
  loopless := ⟨by intro x; cases x <;> simp⟩

section

variable {V : Type*} (G : SimpleGraph V) (r : V)

private theorem root_mem_of_leaf {S : Set (Option V)} (h : ((addLeaf G r).induce S).Connected)
    (hn : none ∈ S) {v : V} (hv : some v ∈ S) : some r ∈ S := by
  obtain ⟨p⟩ := h ⟨none, hn⟩ ⟨some v, hv⟩
  have hne : (⟨none, hn⟩ : S) ≠ ⟨some v, hv⟩ := by simp [Subtype.ext_iff]
  have ha := p.adj_snd (Walk.not_nil_of_ne hne)
  generalize p.snd = w at ha
  rcases w with ⟨_ | w, hw⟩
  · exact False.elim ha
  · change w = r at ha
    exact ha ▸ hw

private theorem connected_of_old_reachable {S : Set (Option V)}
    (h : ((addLeaf G r).induce S).Connected) {v : V} (hv : some v ∈ S) :
    (G.induce (Option.some ⁻¹' S)).Connected := by
  let T := Option.some ⁻¹' S
  let f : S → T := fun x => match x with
    | ⟨some w, hw⟩ => ⟨w, hw⟩
    | ⟨none, hw⟩ => ⟨r, root_mem_of_leaf G r h hw hv⟩
  have mapStep {x y : S} (a : ((addLeaf G r).induce S).Adj x y) :
      (G.induce T).Reachable (f x) (f y) := by
    rcases x with ⟨_ | x, hx⟩ <;> rcases y with ⟨_ | y, hy⟩
    · exact False.elim a
    · change y = r at a
      subst y
      exact Reachable.rfl
    · change x = r at a
      subst x
      exact Reachable.rfl
    · exact Adj.reachable a
  have mapWalk {x y : S} (p : ((addLeaf G r).induce S).Walk x y) :
      (G.induce T).Reachable (f x) (f y) := by
    induction p with
    | nil => exact Reachable.rfl
    | cons a _ ih => exact (mapStep a).trans ih
  refine (connected_iff_exists_forall_reachable (G := _)).2 ⟨⟨v, hv⟩, ?_⟩
  rintro ⟨w, hw⟩
  obtain ⟨p⟩ := h ⟨some v, hv⟩ ⟨some w, hw⟩
  exact mapWalk p

private theorem old_connected_lift {S : Set (Option V)} {v : V} (hv : some v ∈ S)
    (h : (G.induce (Option.some ⁻¹' S)).Connected)
    (hr : none ∈ S → some r ∈ S) : ((addLeaf G r).induce S).Connected := by
  let e : G.induce (Option.some ⁻¹' S) →g (addLeaf G r).induce S :=
    ⟨fun w => ⟨some w.val, w.property⟩, fun a => a⟩
  refine (connected_iff_exists_forall_reachable (G := _)).2 ⟨⟨some v, hv⟩, ?_⟩
  rintro ⟨_ | w, hw⟩
  · exact ((h ⟨v, hv⟩ ⟨r, hr hw⟩).map e).trans (Adj.reachable rfl)
  · exact (h ⟨v, hv⟩ ⟨w, hw⟩).map e

/-- A cut vertex is one whose deletion leaves a graph which is disconnected. -/
def IsCut (v : V) : Prop := ¬ (G.induce ({v}ᶜ : Set V)).Connected

theorem addLeaf_connected (h : G.Connected) : (addLeaf G r).Connected := by
  let e : G →g addLeaf G r := ⟨some, fun a => a⟩
  refine (connected_iff_exists_forall_reachable (G := _)).2 ⟨some r, ?_⟩
  rintro (_ | v)
  · exact Adj.reachable rfl
  · exact (h r v).map e

theorem addLeaf_isCut_none (h : G.Connected) : ¬ IsCut (addLeaf G r) none := by
  let e : G →g (addLeaf G r).induce ({none}ᶜ : Set (Option V)) :=
    ⟨fun v => ⟨some v, by simp⟩, fun a => a⟩
  apply not_not_intro
  apply h.map e
  rintro ⟨_ | v, hv⟩
  · exact False.elim (hv rfl)
  · exact ⟨v, rfl⟩

theorem addLeaf_isCut_some [Nontrivial V] (v : V) :
    IsCut (addLeaf G r) (some v) ↔ IsCut G v ∨ v = r := by
  classical
  let S : Set (Option V) := {some v}ᶜ
  have hn : none ∈ S := by simp [S]
  have he : Option.some ⁻¹' S = ({v}ᶜ : Set V) := by ext x; simp [S]
  obtain ⟨w, hw⟩ := exists_ne v
  have hw' : some w ∈ S := by simpa [S] using hw
  unfold IsCut
  change ¬ ((addLeaf G r).induce S).Connected ↔ _
  constructor
  · intro h
    by_contra hn'
    push Not at hn'
    exact h (old_connected_lift G r hw' (he.symm ▸ hn'.1) (fun _ => by
      simpa [S, ne_comm] using hn'.2))
  · intro hc h
    rcases hc with hc | rfl
    · exact hc (he ▸ connected_of_old_reachable G r h hw')
    · exact (root_mem_of_leaf G v h hn hw') rfl

end

section Weighted

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

/-- Finite vertex sets inducing connected graphs. -/
noncomputable def supports : Finset (Finset V) := by
  classical exact univ.filter fun s => (G.induce (s : Set V)).Connected

@[simp] theorem mem_supports {s : Finset V} :
    s ∈ supports G ↔ (G.induce (s : Set V)).Connected := by
  classical simp [supports]

noncomputable def weighted (w : V → ℕ) : ℕ :=
  ∑ s ∈ supports G, ∏ i ∈ s, w i

noncomputable def rooted (w : V → ℕ) (r : V) : ℕ :=
  ∑ s ∈ (supports G).filter (fun s => r ∈ s), ∏ i ∈ s, w i

/-- Extend a weight assignment to the fresh leaf. -/
def extend (w : V → ℕ) (b : ℕ) : Option V → ℕ := fun o => o.elim b w

private theorem mem_supports_map_some (r : V) {s : Finset V} :
    s.map Function.Embedding.some ∈ supports (addLeaf G r) ↔ s ∈ supports G := by
  simp only [mem_supports]
  rw [← show ((s.map Function.Embedding.some).eraseNone : Set V) = (s : Set V) by simp]
  rw [coe_eraseNone]
  constructor
  · intro h
    obtain ⟨⟨_ | v, hv⟩⟩ := h.nonempty
    · simp at hv
    · exact connected_of_old_reachable G r h hv
  · intro h
    obtain ⟨v, hv⟩ := h.nonempty
    exact old_connected_lift G r hv h (by simp)

private theorem mem_supports_insertNone (r : V) {s : Finset V} (hs : s.Nonempty) :
    s.insertNone ∈ supports (addLeaf G r) ↔ s ∈ supports G ∧ r ∈ s := by
  simp only [mem_supports]
  have he : Option.some ⁻¹' (s.insertNone : Set (Option V)) = (s : Set V) := by
    rw [← coe_eraseNone, eraseNone_insertNone]
  obtain ⟨v, hv⟩ := hs
  have hv' : some v ∈ (s.insertNone : Set (Option V)) := by simpa using hv
  have hn : none ∈ (s.insertNone : Set (Option V)) := by simp
  constructor
  · intro h
    have hr := root_mem_of_leaf G r h hn hv'
    exact ⟨he ▸ connected_of_old_reachable G r h hv', by simpa using hr⟩
  · rintro ⟨h, hr⟩
    exact old_connected_lift G r hv' (he.symm ▸ h) (by simpa using hr)

private theorem supports_with_leaf (r : V) :
    (supports (addLeaf G r)).filter (fun s => none ∈ s) =
      insert {none} (((supports G).filter (fun s => r ∈ s)).map (insertNone (α := V)).toEmbedding) := by
  classical
  ext s
  simp only [mem_filter, mem_insert, mem_map]
  constructor
  · rintro ⟨hs, hn⟩
    have he : s.eraseNone.insertNone = s := by
      rw [insertNone_eraseNone, insert_eq_of_mem hn]
    by_cases h : s.eraseNone.Nonempty
    · have hs' : s.eraseNone.insertNone ∈ supports (addLeaf G r) := by rw [he]; exact hs
      exact Or.inr ⟨_, (mem_supports_insertNone G r h).mp hs', he⟩
    · left
      rw [← he, not_nonempty_iff_eq_empty.mp h]
      ext (_ | v) <;> simp
  · rintro (rfl | ⟨t, ht, rfl⟩)
    · refine ⟨(mem_supports _).2 ?_, by simp⟩
      exact (connected_iff_exists_forall_reachable (G := _)).mpr
        ⟨⟨none, by simp⟩, fun ⟨v, hv⟩ => by
          have : v = none := by simpa using hv
          subst v
          exact Reachable.rfl⟩
    · exact ⟨(mem_supports_insertNone G r ⟨_, ht.2⟩).2 ht, by simp⟩

private theorem supports_without_leaf (r : V) :
    (supports (addLeaf G r)).filter (fun s => none ∉ s) =
      (supports G).map (mapEmbedding Function.Embedding.some).toEmbedding := by
  classical
  ext s
  simp only [mem_filter, mem_map]
  constructor
  · rintro ⟨hs, hn⟩
    have he : s.eraseNone.map Function.Embedding.some = s := by
      rw [map_some_eraseNone, erase_eq_of_notMem hn]
    have hs' : s.eraseNone.map Function.Embedding.some ∈ supports (addLeaf G r) := by
      rw [he]
      exact hs
    exact ⟨_, (mem_supports_map_some G r).mp hs', he⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨(mem_supports_map_some G r).mpr ht, by simp⟩

theorem rooted_addLeaf (r : V) (w : V → ℕ) (b : ℕ) :
    rooted (addLeaf G r) (extend w b) none = b * (1 + rooted G w r) := by
  classical
  unfold rooted
  rw [supports_with_leaf]
  have hn : ({none} : Finset (Option V)) ∉
      ((supports G).filter (fun s => r ∈ s)).map (insertNone (α := V)).toEmbedding := by
    simp only [mem_map, mem_filter, not_exists, not_and]
    rintro t ⟨_, hr⟩ he
    change t.insertNone = {none} at he
    have : (some r : Option V) ∈ ({none} : Finset (Option V)) := by rw [← he]; simpa
    simp at this
  rw [sum_insert hn, sum_map, mul_add, mul_one, mul_sum]
  simp only [prod_singleton, extend, Option.elim_none, add_right_inj]
  apply sum_congr rfl
  intro s _
  have he : s.insertNone = insert none (s.map Function.Embedding.some) := by
    ext (_ | v) <;> simp
  change (∏ i ∈ s.insertNone, i.elim b w) = _
  rw [he, prod_insert (by simp), prod_map]
  rfl

theorem weighted_addLeaf (r : V) (w : V → ℕ) (b : ℕ) :
    weighted (addLeaf G r) (extend w b) = weighted G w + b * (1 + rooted G w r) := by
  classical
  have h := sum_filter_add_sum_filter_not (s := supports (addLeaf G r))
    (p := fun s => none ∈ s) (f := fun s => ∏ i ∈ s, extend w b i)
  rw [show (∑ s ∈ (supports (addLeaf G r)).filter (fun s => none ∈ s),
      ∏ i ∈ s, extend w b i) = b * (1 + rooted G w r) from rooted_addLeaf G r w b,
    supports_without_leaf, sum_map] at h
  change b * (1 + rooted G w r) +
      ∑ s ∈ supports G, ∏ i ∈ s.map Function.Embedding.some, extend w b i = _ at h
  simpa [weighted, extend, prod_map, add_comm] using h.symm

end Weighted

end D5.S3.Combinatorics.Graph.UnicyclicMinimization.Score
