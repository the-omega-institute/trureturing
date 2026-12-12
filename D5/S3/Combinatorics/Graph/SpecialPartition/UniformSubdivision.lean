/- GID: D5/S3/Combinatorics/Graph/SpecialPartition/UniformSubdivision
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/SpecialPartition/UniformSubdivision
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Uniform edge subdivision preserves connectivity and scales extended distances between old vertices. -/

import Lean.Elab.Tactic.Omega
import Mathlib.Combinatorics.SimpleGraph.Metric

set_option autoImplicit false

open scoped ENat
open SimpleGraph

namespace D5.S3.Combinatorics.Graph.SpecialPartition.UniformSubdivision

universe u v w

/-- An edge index has a chosen orientation. The two orientations together present adjacency. -/
structure EdgePresentation {V : Type u} (F : SimpleGraph V) (E : Type v) where
  left : E → V
  right : E → V
  adj : ∀ e, F.Adj (left e) (right e)
  covers : ∀ {x y}, F.Adj x y →
    ∃ e, (left e = x ∧ right e = y) ∨ (left e = y ∧ right e = x)

abbrev Vertex (V : Type u) (E : Type v) (d : ℕ) := V ⊕ (E × Fin (d - 1))

variable {V : Type u} {E : Type v} {F : SimpleGraph V} (P : EdgePresentation F E)

def old (d : ℕ) (x : V) : Vertex V E d := .inl x

namespace EdgePresentation

/-- Index zero is the first interior vertex after the left endpoint. -/
def Arc (d : ℕ) : Vertex V E d → Vertex V E d → Prop
  | .inl x, .inr (e, i) => x = P.left e ∧ i.val = 0
  | .inr (e, i), .inl x => x = P.right e ∧ i.val + 1 = d - 1
  | .inr (e, i), .inr (f, j) => e = f ∧ i.val + 1 = j.val
  | .inl _, .inl _ => False

def graph (d : ℕ) : SimpleGraph (Vertex V E d) where
  Adj x y := P.Arc d x y ∨ P.Arc d y x
  symm.symm _ _ h := h.symm
  loopless.irrefl x h := by
    have h' := h.elim id id
    rcases x with x | ⟨e, i⟩
    · exact h'
    · simp [Arc] at h'

end EdgePresentation

/-- Successive positions of an indexed chain give a walk of the index difference. -/
private theorem indexed_walk {W : Type w} {G : SimpleGraph W} {n : ℕ}
    (f : Fin (n + 1) → W)
    (step : ∀ k (hk : k < n),
      G.Adj (f ⟨k, by omega⟩) (f ⟨k + 1, by omega⟩))
    (i j : Fin (n + 1)) (hij : i.val ≤ j.val) :
    ∃ p : G.Walk (f i) (f j), p.length = j.val - i.val := by
  obtain ⟨j, hj⟩ := j
  change i.val ≤ j at hij
  change ∃ p : G.Walk (f i) (f ⟨j, hj⟩), p.length = j - i.val
  induction j with
  | zero =>
    have hi : i = ⟨0, hj⟩ := Fin.ext (by simpa using hij)
    subst i
    exact ⟨.nil, rfl⟩
  | succ j ih =>
    by_cases he : i.val = j + 1
    · have hi : i = ⟨j + 1, hj⟩ := Fin.ext he
      subst i
      exact ⟨.nil, by simp⟩
    · obtain ⟨p, hp⟩ := ih (by omega) (by omega)
      exact ⟨p.concat (step j (by omega)), by rw [Walk.length_concat, hp]; omega⟩

namespace EdgePresentation

/-- Positions zero and `d` are the old endpoints. -/
private def pathVertex {d : ℕ} (hd : 2 ≤ d) (e : E) (i : Fin (d + 1)) : Vertex V E d :=
  if h0 : i.val = 0 then .inl (P.left e)
  else if hL : i.val = d then .inl (P.right e)
  else .inr (e, ⟨i.val - 1, by have := i.isLt; omega⟩)

private theorem pathVertex_step {d : ℕ} (hd : 2 ≤ d) (e : E) (k : ℕ) (hk : k < d) :
    P.Arc d (P.pathVertex hd e ⟨k, by omega⟩) (P.pathVertex hd e ⟨k + 1, by omega⟩) := by
  unfold pathVertex
  dsimp
  split_ifs <;> simp_all [Arc] <;> omega

private theorem edge_walk {d : ℕ} (hd : 2 ≤ d) (e : E) :
    ∃ p : (P.graph d).Walk (old d (P.left e)) (old d (P.right e)), p.length = d := by
  have hend : P.pathVertex hd e (Fin.last d) = old d (P.right e) := by
    unfold pathVertex
    rw [dite_eq_right (show (Fin.last d).val ≠ 0 by change d ≠ 0; omega)]
    simp [old]
  have hstart : P.pathVertex hd e 0 = old d (P.left e) := by simp [pathVertex, old]
  have hwalk := indexed_walk (G := P.graph d) (P.pathVertex hd e)
    (fun k hk => Or.inl (P.pathVertex_step hd e k hk)) 0 (Fin.last d) (by simp)
  rw [hstart, hend] at hwalk
  simpa using hwalk

private theorem lift_adj {d : ℕ} (hd : 2 ≤ d) {x y : V} (h : F.Adj x y) :
    ∃ p : (P.graph d).Walk (old d x) (old d y), p.length = d := by
  obtain ⟨e, ⟨hx, hy⟩ | ⟨hy, hx⟩⟩ := P.covers h
  · rw [← hx, ← hy]
    exact P.edge_walk hd e
  · rw [← hx, ← hy]
    obtain ⟨q, hq⟩ := P.edge_walk hd e
    exact ⟨q.reverse, by simpa using hq⟩

private theorem lift_walk {d : ℕ} (hd : 2 ≤ d) {x y : V} (p : F.Walk x y) :
    ∃ q : (P.graph d).Walk (old d x) (old d y), q.length = d * p.length := by
  induction p with
  | nil => exact ⟨.nil, by simp⟩
  | cons h p ih =>
    obtain ⟨q, hq⟩ := ih
    obtain ⟨r, hr⟩ := P.lift_adj hd h
    exact ⟨r.append q, by simp [Walk.length_append, hq, hr, Nat.mul_add, Nat.add_comm]⟩

private def project (d : ℕ) : Vertex V E d → V
  | .inl x => x
  | .inr (e, _) => P.left e

private theorem project_arc {d : ℕ} {x y : Vertex V E d} (h : P.Arc d x y) :
    P.project d x = P.project d y ∨ F.Adj (P.project d x) (P.project d y) := by
  rcases x with x | ⟨e, i⟩ <;> rcases y with y | ⟨f, j⟩
  · exact False.elim h
  · exact Or.inl h.1
  · exact Or.inr (h.1.symm ▸ P.adj e)
  · exact Or.inl (congrArg P.left h.1)

private theorem project_reachable {d : ℕ} {x y : Vertex V E d} (h : (P.graph d).Reachable x y) :
    F.Reachable (P.project d x) (P.project d y) := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact .rfl
  | cons h _ ih =>
    have ha : ∀ {a b : Vertex V E d}, P.Arc d a b →
        F.Reachable (P.project d a) (P.project d b) := by
      intro a b hab
      rcases P.project_arc hab with he | he
      · exact he ▸ Reachable.rfl
      · exact he.reachable
    exact (h.elim (fun h => ha h) (fun h => (ha h).symm)).trans ih

/-- Interpolate using the minimum of the labels propagated from the two endpoints. -/
private def interpolate (d a b p : ℕ) : ℕ :=
  min (d * a + p) (d * b + (d - p))

private theorem interpolate_zero {d a b : ℕ} (h : a ≤ b + 1) :
    interpolate d a b 0 = d * a := by
  have hm := Nat.mul_le_mul_left d h
  rw [Nat.mul_succ] at hm
  simpa [interpolate] using min_eq_left hm

private theorem interpolate_end {d a b : ℕ} (h : b ≤ a + 1) :
    interpolate d a b d = d * b := by
  have hm := Nat.mul_le_mul_left d h
  rw [Nat.mul_succ] at hm
  simpa [interpolate] using min_eq_right hm

private theorem interpolate_step (d a b p : ℕ) :
    interpolate d a b (p + 1) ≤ interpolate d a b p + 1 ∧
      interpolate d a b p ≤ interpolate d a b (p + 1) + 1 := by
  unfold interpolate
  omega

private noncomputable def label (d : ℕ) (s : V) : Vertex V E d → ℕ
  | .inl x => d * F.dist s x
  | .inr (e, i) => interpolate d (F.dist s (P.left e)) (F.dist s (P.right e)) (i.val + 1)

private theorem label_arc {d : ℕ} (s : V) {x y : Vertex V E d} (h : P.Arc d x y) :
    P.label d s y ≤ P.label d s x + 1 ∧ P.label d s x ≤ P.label d s y + 1 := by
  rcases x with x | ⟨e, i⟩ <;> rcases y with y | ⟨f, j⟩
  · exact False.elim h
  · obtain ⟨rfl, hj⟩ := h
    have hb := (P.adj f).symm.diff_dist_adj (u := s)
    have hz := interpolate_zero (d := d) (a := F.dist s (P.left f))
      (b := F.dist s (P.right f)) (by omega)
    simpa [label, hj, hz] using
      interpolate_step d (F.dist s (P.left f)) (F.dist s (P.right f)) 0
  · obtain ⟨rfl, hi⟩ := h
    have hib := i.isLt
    have hd : i.val + 1 + 1 = d := by omega
    have hb := (P.adj e).diff_dist_adj (u := s)
    have hz := interpolate_end (d := d) (a := F.dist s (P.left e))
      (b := F.dist s (P.right e)) (by omega)
    simpa [label, hd, hz] using
      interpolate_step d (F.dist s (P.left e)) (F.dist s (P.right e)) (i.val + 1)
  · obtain ⟨rfl, hij⟩ := h
    simpa [label, ← hij] using
      interpolate_step d (F.dist s (P.left e)) (F.dist s (P.right e)) (i.val + 1)

private theorem label_walk {d : ℕ} (s : V) {x y : Vertex V E d} (p : (P.graph d).Walk x y) :
    P.label d s y ≤ P.label d s x + p.length := by
  induction p with
  | nil => simp
  | cons h p ih =>
    have hstep := h.elim (fun h => (P.label_arc s h).1) (fun h => (P.label_arc s h).2)
    simp only [Walk.length_cons]
    omega

/-- Uniform subdivision multiplies extended distance between old vertices by the chain length. -/
theorem subdivision_edist_old {d : ℕ} (hd : 2 ≤ d) (x y : V) :
    (P.graph d).edist (old d x) (old d y) = (d : ℕ∞) * F.edist x y := by
  by_cases h : F.Reachable x y
  · obtain ⟨p, hp⟩ := h.exists_walk_length_eq_edist
    obtain ⟨q, hq⟩ := P.lift_walk hd p
    obtain ⟨r, hr⟩ := q.reachable.exists_walk_length_eq_edist
    apply le_antisymm
    · simpa [hq, Nat.cast_mul, hp] using q.edist_le
    · have hn : d * F.dist x y ≤ r.length := by
        simpa [old, label] using P.label_walk x r
      rw [← h.coe_dist_eq_edist, ← Nat.cast_mul, ← hr]
      exact ENat.natCast_le_natCast.mpr hn
  · have hs : ¬ (P.graph d).Reachable (old d x) (old d y) :=
      fun hr => h (P.project_reachable hr)
    rw [edist_eq_top_of_not_reachable hs, edist_eq_top_of_not_reachable h]
    simp [show d ≠ 0 by omega]

theorem connected {d : ℕ} (hd : 2 ≤ d) (hF : F.Connected) : (P.graph d).Connected := by
  let _ : Nonempty V := hF.nonempty
  have toOld (x : Vertex V E d) : ∃ v : V, (P.graph d).Reachable (old d v) x := by
    rcases x with v | ⟨e, i⟩
    · exact ⟨v, .rfl⟩
    · let j : Fin (d + 1) := ⟨i.val + 1, by have := i.isLt; omega⟩
      obtain ⟨p, _⟩ := indexed_walk (G := P.graph d) (P.pathVertex hd e)
        (fun n hn => Or.inl (P.pathVertex_step hd e n hn)) 0 j (Nat.zero_le _)
      have hstart : P.pathVertex hd e 0 = old d (P.left e) := by simp [EdgePresentation.pathVertex, old]
      have hend : P.pathVertex hd e j = Sum.inr (e, i) := by
        have hi := i.isLt
        simp [EdgePresentation.pathVertex, j, show i.val + 1 ≠ d by omega]
      rw [hstart, hend] at p
      exact ⟨P.left e, p.reachable⟩
  refine SimpleGraph.Connected.mk ?_
  intro x y
  obtain ⟨u, hu⟩ := toOld x
  obtain ⟨v, hv⟩ := toOld y
  obtain ⟨p⟩ := hF.preconnected u v
  obtain ⟨q, _⟩ := P.lift_walk hd p
  exact hu.symm.trans (q.reachable.trans hv)

end EdgePresentation

/-- On an ordered vertex type, each unordered edge has a unique increasing pair. -/
abbrev OrderedEdge (F : SimpleGraph V) [LinearOrder V] :=
  {p : V × V // p.1 < p.2 ∧ F.Adj p.1 p.2}

def orderedPresentation (F : SimpleGraph V) [LinearOrder V] :
    EdgePresentation F (OrderedEdge F) where
  left e := e.val.1
  right e := e.val.2
  adj e := e.property.2
  covers := by
    intro x y h
    rcases lt_or_gt_of_ne h.ne with hlt | hgt
    · exact ⟨⟨(x, y), hlt, h⟩, Or.inl ⟨rfl, rfl⟩⟩
    · exact ⟨⟨(y, x), hgt, h.symm⟩, Or.inr ⟨rfl, rfl⟩⟩

end D5.S3.Combinatorics.Graph.SpecialPartition.UniformSubdivision
