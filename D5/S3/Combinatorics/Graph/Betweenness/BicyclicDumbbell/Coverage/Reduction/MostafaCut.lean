/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Reduction/MostafaCut
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Orbits/MostafaOrbitUse
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Exclude endpoint arrays admitting a disconnecting cut. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Reduction.MostafaChunks

open SimpleGraph MostafaSubdivision
open scoped Sym2

namespace MostafaLeaf

private def color {k m : ℕ} (c : Code k m) (side : Fin k → Bool) : c.Vertex → Bool
  | .inl v => side v
  | .inr ⟨i, _⟩ => side (c.left i)

private theorem color_trace {k m : ℕ} (c : Code k m) (side : Fin k → Bool)
    (i : Fin m) (hside : side (c.left i) = side (c.right i))
    (v : c.Vertex) (hv : v ∈ c.trace i) : color c side v = side (c.left i) := by
  simp only [Code.trace, List.mem_cons, List.mem_append, List.not_mem_nil, or_false,
    List.mem_ofFn] at hv
  rcases hv with (rfl | ⟨j,rfl⟩) | rfl
  · rfl
  · rfl
  · exact hside.symm

private theorem zip_colors {V : Type*} (side : V → Bool) (b : Bool)
    {xs ys : List V} (hx : ∀ x ∈ xs, side x = b) (hy : ∀ y ∈ ys, side y = b)
    {x y : V} (h : s(x,y) ∈ xs.zipWith (fun u v => s(u,v)) ys) : side x = side y := by
  induction xs generalizing ys with
  | nil => simp at h
  | cons u us ih =>
    cases ys with
    | nil => simp at h
    | cons v vs =>
      simp only [List.zipWith_cons_cons, List.mem_cons] at h
      rcases h with h | h
      · obtain h | h := Sym2.eq_iff.mp h
        · rw [h.1, h.2, hx u (by simp), hy v (by simp)]
        · rw [h.1, h.2, hx u (by simp), hy v (by simp)]
      · exact ih (fun w hw => hx w (List.mem_cons_of_mem _ hw))
          (fun w hw => hy w (List.mem_cons_of_mem _ hw)) h

theorem graph_not_connected_of_cut {k m : ℕ} (c : Code k m) (side : Fin k → Bool)
    (hside : ∀ i, side (c.left i) = side (c.right i))
    (u v : Fin k) (huv : side u ≠ side v) : ¬ c.graph.Connected := by
  have hadj {x y : c.Vertex} (h : c.graph.Adj x y) : color c side x = color c side y := by
    obtain ⟨_,i,hi⟩ := h
    exact zip_colors (color c side) (side (c.left i)) (color_trace c side i (hside i))
      (fun w hw => color_trace c side i (hside i) w (List.mem_of_mem_tail hw)) hi
  have hwalk {x y : c.Vertex} (p : c.graph.Walk x y) : color c side x = color c side y := by
    induction p with
    | nil => rfl
    | cons h _ ih => exact (hadj h).trans ih
  intro h
  obtain ⟨p⟩ := h.preconnected (.inl u) (.inl v)
  exact huv (hwalk p)

/-- A cut of the core labels separates the expanded graph for every length array. -/
def hasCoreCut {k m : ℕ} (a : Fin m → Endpoints k) : Bool :=
  (List.range (2^k)).any fun mask =>
    let side (i : Fin k) := mask.testBit i.val
    (List.finRange k).any side &&
      (List.finRange k).any (fun i => !side i) &&
      (List.finRange m).all (fun i => side (a i).1 == side (a i).2)

theorem fastCheckCode_of_coreCut {k : ℕ} (c : Code k (k+1))
    (h : hasCoreCut (endpointTuple c) = true) : fastCheckCode c = true := by
  unfold hasCoreCut at h
  obtain ⟨mask, _, hm⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, List.any_eq_true, List.all_eq_true, Bool.not_eq_true',
    beq_iff_eq] at hm
  obtain ⟨⟨⟨u, _, hu⟩, ⟨v, _, hv⟩⟩, hside⟩ := hm
  have hn := graph_not_connected_of_cut c (fun i => mask.testBit i.val)
    (fun i => hside i (List.mem_finRange i)) u v (by simp [hu,hv])
  have hg : ¬ finiteGuard c := fun hf => hn (finiteGuard_iff_candidate.mp hf).1
  rw [fastCheckCode_eq]
  simp [checkCode,hg]

/-- The cover with every endpoint tuple having a nontrivial cut removed. -/
def connectedCoreCover (k : ℕ) : List (Code k (k+1)) :=
  (endpointArrays (k+1) fixedDegree 0).flatMap fun a =>
    if hasCoreCut a then [] else
      ((residualBudgets k).filter fun extra => decide (lengthCompatible a extra)).map fun extra =>
        ⟨fun i => (a i).1, fun i => (a i).2, extra⟩

theorem connectedCoreCover_eq_filter (k : ℕ) :
    connectedCoreCover k = (cover k).filter (fun c => !hasCoreCut (endpointTuple c)) := by
  unfold connectedCoreCover cover
  rw [List.filter_flatMap]
  congr 1
  funext a
  rw [List.filter_map]
  have he (extra : Fin (k+1) → ℕ) :
      endpointTuple (⟨fun i => (a i).1, fun i => (a i).2, extra⟩ : Code k (k+1)) = a := by
    funext i
    exact Prod.eta _
  cases h : hasCoreCut a <;> simp [he, h]

theorem all_connectedCoreCover (k : ℕ) :
    (connectedCoreCover k).all fastCheckCode = (cover k).all fastCheckCode := by
  rw [connectedCoreCover_eq_filter]
  apply Bool.eq_iff_iff.mpr
  rw [List.all_eq_true, List.all_eq_true]
  constructor
  · intro h c hc
    cases hcut : hasCoreCut (endpointTuple c)
    · exact h c (List.mem_filter.mpr ⟨hc, by simp [hcut]⟩)
    · exact fastCheckCode_of_coreCut c hcut
  · exact fun h c hc => h c (List.mem_filter.mp hc).1

def connectedCoreSlice (k start count : ℕ) : Bool :=
  (((connectedCoreCover k).drop start).take count).all fastCheckCode

end MostafaLeaf
