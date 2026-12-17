/- GID: D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Variance/WordSupport
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Variance/WordSupport
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Acyclic]
   utility: none
   digest: Connected edge support for words with nonzero matrix trace. -/

import D5.S3.Combinatorics.SpectralGraph.JadavCliqueBounds.Moments.EdgeTraces
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-! Connected edge support for words with nonzero matrix trace. -/

open Matrix
open scoped BigOperators

set_option autoImplicit false

namespace Jadav42427
noncomputable section

variable {V : Type*} [Fintype V] [DecidableEq V]

def EdgeSupported (M : Edge V → Matrix V V ℝ) : Prop :=
  ∀ e i j, M e i j ≠ 0 → i ∈ e.val ∧ j ∈ e.val

omit [Fintype V] in
theorem adjEdge_supported : EdgeSupported (V := V) adjEdge := by
  intro e i j h
  by_cases he : i ≠ j ∧ s(i,j) = e.val
  · rw [← he.2]
    simp
  · simp [adjEdge, he] at h

theorem lapEdge_supported : EdgeSupported (V := V) lapEdge := by
  intro e i j h
  by_cases hij : i = j
  · subst j
    suffices hi : i ∈ e.val by exact ⟨hi, hi⟩
    apply Classical.byContradiction
    intro hi
    have hz (a : V) : adjEdge e i a = 0 := by
      by_contra hn
      exact hi ((adjEdge_supported e i a hn).1)
    simp [lapEdge, lapFromAdj, hz] at h
  · apply adjEdge_supported e i j
    simpa [lapEdge, lapFromAdj, diagonal_apply_ne _ hij] using h

theorem wordMatrix_nonzero_indices (M : Edge V → Matrix V V ℝ) :
    ∀ {k : ℕ} (w : Fin k → Edge V) (i j : V), wordMatrix M w i j ≠ 0 →
      ∃ v : Fin (k+1) → V, v 0 = i ∧ v (Fin.last k) = j ∧
        ∀ t : Fin k, M (w t) (v t.castSucc) (v t.succ) ≠ 0 := by
  intro k
  induction k with
  | zero =>
    intro w i j h
    have hij : i = j := by
      by_contra hn
      simp [wordMatrix, hn] at h
    exact ⟨fun _ ↦ i, rfl, hij, fun t ↦ Fin.elim0 t⟩
  | succ k ih =>
    intro w i j h
    rw [wordMatrix, Matrix.mul_apply] at h
    obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    obtain ⟨v, hv0, hvlast, hv⟩ :=
      ih (fun t ↦ w t.succ) a j (right_ne_zero_of_mul ha)
    refine ⟨Fin.cons i v, by simp, ?_, ?_⟩
    · simpa only [← Fin.succ_last, Fin.cons_succ] using hvlast
    · intro t
      refine Fin.cases ?_ (fun u ↦ ?_) t
      · simpa [hv0] using left_ne_zero_of_mul ha
      · have hs : u.succ.castSucc = u.castSucc.succ := rfl
        simpa only [hs, Fin.cons_succ] using hv u

theorem trace_word_nonzero_indices (M : Edge V → Matrix V V ℝ) {k : ℕ}
    (w : Fin k → Edge V) (h : trace (wordMatrix M w) ≠ 0) :
    ∃ v : Fin (k+1) → V, v (Fin.last k) = v 0 ∧
      ∀ t : Fin k, M (w t) (v t.castSucc) (v t.succ) ≠ 0 := by
  obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨v, h0, hl, hv⟩ := wordMatrix_nonzero_indices M w i i hi
  exact ⟨v, hl.trans h0.symm, hv⟩

def edgeVertices (S : Finset (Edge V)) : Finset V :=
  S.biUnion fun e ↦ e.val.toFinset

omit [Fintype V] in
theorem mem_edgeVertices {S : Finset (Edge V)} {i : V} :
    i ∈ edgeVertices S ↔ ∃ e ∈ S, i ∈ e.val := by
  simp [edgeVertices, Sym2.mem_toFinset]

def supportGraph (S : Finset (Edge V)) : SimpleGraph (edgeVertices S) :=
  (SimpleGraph.fromEdgeSet (Subtype.val '' (↑S : Set (Edge V)))).induce _

omit [Fintype V] in
theorem endpoints_reachable (S : Finset (Edge V)) (i j : edgeVertices S)
    (e : Edge V) (he : e ∈ S) (hi : i.val ∈ e.val) (hj : j.val ∈ e.val) :
    (supportGraph S).Reachable i j := by
  by_cases hij : i = j
  · subst j
    exact SimpleGraph.Reachable.rfl
  · have hval : i.val ≠ j.val := fun h ↦ hij (Subtype.ext h)
    apply SimpleGraph.Adj.reachable
    change (SimpleGraph.fromEdgeSet _).Adj i.val j.val
    rw [SimpleGraph.fromEdgeSet_adj]
    exact ⟨⟨e, he, (Sym2.mem_and_mem_iff hval).mp ⟨hi, hj⟩⟩, hval⟩

omit [Fintype V] in
theorem supportGraph_vertex_bound (S : Finset (Edge V))
    (h : (supportGraph S).Connected) :
    (edgeVertices S).card ≤ S.card + 1 := by
  classical
  have hinj : Function.Injective
      (Sym2.map (Subtype.val : edgeVertices S → V)) :=
    Sym2.map.injective Subtype.val_injective
  let f : (supportGraph S).edgeSet → S := fun e ↦
    ⟨⟨e.val.map Subtype.val, by
        obtain ⟨⟨i, j⟩, hij⟩ := Sym2.mk_surjective e.val
        change s(i,j) = e.val at hij
        have ha : (supportGraph S).Adj i j :=
          (SimpleGraph.mem_edgeSet _).1 (hij ▸ e.property)
        change ¬ (e.val.map Subtype.val).IsDiag
        rw [← hij, Sym2.map_mk, Sym2.mk_isDiag_iff]
        exact fun he ↦ ha.ne (Subtype.ext he)⟩, by
      obtain ⟨⟨i, j⟩, hij⟩ := Sym2.mk_surjective e.val
      change s(i,j) = e.val at hij
      have ha : (supportGraph S).Adj i j :=
        (SimpleGraph.mem_edgeSet _).1 (hij ▸ e.property)
      change (SimpleGraph.fromEdgeSet _).Adj i.val j.val at ha
      obtain ⟨g, hg, hg'⟩ := ((SimpleGraph.fromEdgeSet_adj _).1 ha).1
      have heq : g.val = e.val.map (Subtype.val : edgeVertices S → V) := by
        rw [← hij, Sym2.map_mk]
        exact hg'
      exact (show g = ⟨e.val.map Subtype.val, _⟩ from Subtype.ext heq) ▸ hg⟩
  have hf : Function.Injective f := by
    intro a b hab
    exact Subtype.ext (hinj (congrArg (fun e : S ↦ e.val.val) hab))
  have hcard := Nat.card_le_card_of_injective f hf
  simp only [Nat.card_eq_fintype_card, Fintype.card_coe] at hcard
  have hconn := h.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_eq_fintype_card, Fintype.card_coe, Nat.card_eq_fintype_card] at hconn
  exact hconn.trans (Nat.add_le_add_right hcard 1)

theorem word_vertices_reachable (M : Edge V → Matrix V V ℝ) (hM : EdgeSupported M)
    {k : ℕ} (hk : 0 < k) (w : Fin k → Edge V) (S : Finset (Edge V))
    (hw : ∀ t, w t ∈ S) (ht : trace (wordMatrix M w) ≠ 0) :
    ∃ root : edgeVertices S, ∀ (t : Fin k) (i : edgeVertices S),
      i.val ∈ (w t).val → (supportGraph S).Reachable root i := by
  obtain ⟨v, hc, hv⟩ := trace_word_nonzero_indices M w ht
  have hm (t : Fin k) := hM (w t) _ _ (hv t)
  have hmem (j : Fin (k+1)) : v j ∈ edgeVertices S := by
    refine Fin.lastCases ?_ (fun t ↦ ?_) j
    · rw [hc]
      exact mem_edgeVertices.mpr ⟨w ⟨0, hk⟩, hw _, (hm ⟨0, hk⟩).1⟩
    · exact mem_edgeVertices.mpr ⟨w t, hw t, (hm t).1⟩
  let u (j : Fin (k+1)) : edgeVertices S := ⟨v j, hmem j⟩
  have hr (j : Fin (k+1)) : (supportGraph S).Reachable (u 0) (u j) := by
    induction j using Fin.induction with
    | zero => exact SimpleGraph.Reachable.rfl
    | succ t ih =>
      exact ih.trans (endpoints_reachable S _ _ (w t) (hw t) (hm t).1 (hm t).2)
  exact ⟨u 0, fun t i hi ↦ (hr t.castSucc).trans
    (endpoints_reachable S _ _ (w t) (hw t) (hm t).1 hi)⟩

def pairEdges {k : ℕ} (w z : Fin k → Edge V) : Finset (Edge V) :=
  Finset.univ.image w ∪ Finset.univ.image z

theorem pair_support_connected (M : Edge V → Matrix V V ℝ) (hM : EdgeSupported M)
    {k : ℕ} (w z : Fin k → Edge V) (hw : trace (wordMatrix M w) ≠ 0)
    (hz : trace (wordMatrix M z) ≠ 0) (hshare : ∃ a b, w a = z b) :
    (supportGraph (pairEdges w z)).Connected := by
  obtain ⟨a, b, hab⟩ := hshare
  let S := pairEdges w z
  have mw (t) : w t ∈ S := by simp [S, pairEdges]
  have mz (t) : z t ∈ S := by simp [S, pairEdges]
  obtain ⟨u, hu⟩ := word_vertices_reachable M hM (Nat.zero_lt_of_lt a.isLt) w S mw hw
  obtain ⟨v, hv⟩ := word_vertices_reachable M hM (Nat.zero_lt_of_lt b.isLt) z S mz hz
  let x : edgeVertices S := ⟨(w a).val.out.1,
    mem_edgeVertices.mpr ⟨w a, mw a, Sym2.out_fst_mem _⟩⟩
  have hux := hu a x (Sym2.out_fst_mem _)
  have hvx := hv b x (by rw [← hab]; exact Sym2.out_fst_mem _)
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨x, ?_⟩
  intro i
  obtain ⟨e, he, hi⟩ := mem_edgeVertices.mp i.property
  simp only [pairEdges, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and] at he
  rcases he with ⟨t, rfl⟩ | ⟨t, rfl⟩
  · exact hux.symm.trans (hu t i hi)
  · exact hvx.symm.trans (hv t i hi)

end
end Jadav42427
