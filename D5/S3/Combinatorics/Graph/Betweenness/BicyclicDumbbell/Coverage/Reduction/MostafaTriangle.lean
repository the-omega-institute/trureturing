/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Reduction/MostafaTriangle
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/ScoreTransfer
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Use triangle counts to exclude impossible residual codes. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Reduction.MostafaCut

open SimpleGraph Finset MostafaSubdivision MostafaUnicyclic
open scoped BigOperators Sym2

namespace MostafaLeaf

open private count_core from D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Subdivision.MostafaBudgets

private theorem zero_of_degree_two_triangle {V : Type*} [Fintype V] [LinearOrder V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    {v a b : V} (hd : G.degree v = 2)
    (ha : G.Adj v a) (hb : G.Adj v b) (hab : G.Adj a b) :
    MostafaSpearmanGraph.betweenness G v = 0 := by
  have hset : G.neighborFinset v = {a,b} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact (G.mem_neighborFinset v _).mpr ha
      · exact (G.mem_neighborFinset v _).mpr hb
    · rw [G.card_neighborFinset_eq_degree, hd]
      simp [hab.ne]
  rw [MostafaSpearmanGraph.betweenness_eq_ordered,
    MostafaGeometry.betweenness_eq_zero_iff_neighbors_pairwise hG]
  intro x y hx hy hxy
  have hx' := (G.mem_neighborFinset v x).mpr hx
  have hy' := (G.mem_neighborFinset v y).mpr hy
  rw [hset] at hx' hy'
  simp only [mem_insert, mem_singleton] at hx' hy'
  rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
  · exact (hxy rfl).elim
  · exact hab
  · exact hab.symm
  · exact (hxy rfl).elim

private def inner {k m : ℕ} (c : Code k m) (i : Fin m) (j : ℕ)
    (h : j < c.extra i) : c.Vertex :=
  .inr ⟨i,⟨j,h⟩⟩

private theorem edgeList_one {k m : ℕ} (c : Code k m) (i : Fin m) (h : c.extra i = 1) :
    c.edgeList i =
      [s(Sum.inl (c.left i), inner c i 0 (by omega)),
       s(inner c i 0 (by omega), Sum.inl (c.right i))] := by
  let xs := List.ofFn (fun j : Fin (c.extra i) => (Sum.inr ⟨i,j⟩ : c.Vertex))
  have hxs : xs = [inner c i 0 (by omega)] := by
    apply List.ext_getElem
    · simp [xs,h]
    · intro n hn hn'
      have hn0 : n = 0 := by simpa using hn'
      subst n
      simp [xs, inner]
  change (Sum.inl (c.left i) :: xs ++ [Sum.inl (c.right i)]).zipWith _ _ = _
  unfold Code.trace
  change (Sum.inl (c.left i) :: xs ++ [Sum.inl (c.right i)]).zipWith _
    (Sum.inl (c.left i) :: xs ++ [Sum.inl (c.right i)]).tail = _
  rw [hxs]
  rfl

private theorem edgeList_two {k m : ℕ} (c : Code k m) (i : Fin m) (h : c.extra i = 2) :
    c.edgeList i =
      [s(Sum.inl (c.left i), inner c i 0 (by omega)),
       s(inner c i 0 (by omega), inner c i 1 (by omega)),
       s(inner c i 1 (by omega), Sum.inl (c.right i))] := by
  let xs := List.ofFn (fun j : Fin (c.extra i) => (Sum.inr ⟨i,j⟩ : c.Vertex))
  have hxs : xs = [inner c i 0 (by omega), inner c i 1 (by omega)] := by
    apply List.ext_getElem
    · simp [xs,h]
    · intro n hn hn'
      have hn' : n < 2 := hn'
      interval_cases n <;> simp [xs,inner]
  change (Sum.inl (c.left i) :: xs ++ [Sum.inl (c.right i)]).zipWith _
    (Sum.inl (c.left i) :: xs ++ [Sum.inl (c.right i)]).tail = _
  rw [hxs]
  rfl

private def bareParallel {k m : ℕ} (c : Code k m) (i : Fin m) : Bool :=
  (List.finRange m).any fun j =>
    c.extra j == 0 && c.left j == c.left i && c.right j == c.right i

/-- Every private vertex on one of these traces lies in a triangle. -/
def triangleTrace {k m : ℕ} (c : Code k m) (i : Fin m) : Bool :=
  (c.extra i == 2 && c.left i == c.right i) ||
    (c.extra i == 1 && !(c.left i == c.right i) && bareParallel c i)

private theorem zero_of_triangleTrace {k : ℕ} (c : Code k (k+1)) (hc : Candidate c)
    (i : Fin (k+1)) (hi : triangleTrace c i = true) (j : Fin (c.extra i)) :
    MostafaSpearmanGraph.betweenness c.graph (.inr ⟨i,j⟩) = 0 := by
  let := codeOrder c
  have hd := hc.2.2.2.2.2.1 i j
  simp only [triangleTrace, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq,
    Bool.not_eq_true', beq_eq_false_iff_ne] at hi
  rcases hi with ⟨h2,hloop⟩ | ⟨⟨h1,hn⟩,hpar⟩
  · let a : c.Vertex := .inl (c.left i)
    let u := inner c i 0 (by omega)
    let v := inner c i 1 (by omega)
    have hlist : c.edgeList i = [s(a,u),s(u,v),s(v,a)] := by
      simpa only [a, u, v, hloop] using edgeList_two c i h2
    have hau : c.graph.Adj a u := ⟨by simp [a,u,inner],i, by simp [hlist]⟩
    have huv : c.graph.Adj u v := ⟨by
      intro he
      have hv := congrArg (fun w : c.Vertex => match w with
        | .inl _ => 0
        | .inr x => x.2.val) he
      exact (by decide : (0 : ℕ) ≠ 1) hv,i,by simp [hlist]⟩
    have hva : c.graph.Adj v a := ⟨by simp [a,v,inner],i, by simp [hlist]⟩
    have hj : j.val = 0 ∨ j.val = 1 := by omega
    rcases hj with hj | hj
    · have h : j = ⟨0,by omega⟩ := Fin.ext hj
      rw [h] at hd ⊢
      exact zero_of_degree_two_triangle hc.1 hd hau.symm huv hva.symm
    · have h : j = ⟨1,by omega⟩ := Fin.ext hj
      rw [h] at hd ⊢
      exact zero_of_degree_two_triangle hc.1 hd huv.symm hva hau.symm
  · let a : c.Vertex := .inl (c.left i)
    let b : c.Vertex := .inl (c.right i)
    let u := inner c i 0 (by omega)
    have hlist : c.edgeList i = [s(a,u),s(u,b)] := edgeList_one c i h1
    have hau : c.graph.Adj a u := ⟨by simp [a,u,inner],i, by simp [hlist]⟩
    have hub : c.graph.Adj u b := ⟨by simp [b,u,inner],i, by simp [hlist]⟩
    obtain ⟨l,_,hl⟩ := List.any_eq_true.mp hpar
    simp only [Bool.and_eq_true,beq_iff_eq] at hl
    obtain ⟨⟨h0,hl⟩,hr⟩ := hl
    have hab : c.graph.Adj a b := ⟨by simpa [a,b] using hn,l,by
      rw [edgeList_zero c l h0,hl,hr]
      simp [a,b]⟩
    have hj : j = ⟨0,by omega⟩ := Fin.ext (by omega)
    rw [hj] at hd ⊢
    exact zero_of_degree_two_triangle hc.1 hd hau.symm hub hab

private def triangles {k : ℕ} (c : Code k (k+1)) : Finset c.Vertex :=
  (univ.sigma fun i : Fin (k+1) =>
    if triangleTrace c i then (univ : Finset (Fin (c.extra i))) else ∅).map
      (Function.Embedding.inr : (Σ i : Fin (k+1), Fin (c.extra i)) ↪ c.Vertex)

def triangleCount {k : ℕ} (c : Code k (k+1)) : ℕ :=
  ∑ i, if triangleTrace c i then c.extra i else 0

private theorem triangleCount_eq {k : ℕ} (c : Code k (k+1)) :
    triangleCount c = (triangles c).card := by
  rw [triangles, card_map, card_sigma]
  unfold triangleCount
  apply sum_congr rfl
  intro i _
  split <;> simp_all

def passesTriangleGuard {k : ℕ} (c : Code k (k+1)) : Bool :=
  let n := k + ∑ i, c.extra i
  let L := if k ≤ 4 then 1 else 2
  let K := if k = 3 ∨ k = 5 then 1 else 0
  decide (Residual n L (k - L) K (triangleCount c))

set_option maxHeartbeats 1500000 in
theorem fastCheckCode_of_triangleGuard {k : ℕ} (c : Code k (k+1))
    (h : passesTriangleGuard c = false) : fastCheckCode c = true := by
  rw [fastCheckCode_eq]
  have hg : ¬ finiteGuard c := by
    intro hf
    have hc := finiteGuard_iff_candidate.mp hf
    let := codeOrder c
    let d := fun v => c.graph.degree v
    let b := MostafaSpearmanGraph.betweenness c.graph
    have hsub : triangles c ⊆ zeroTwos d b := by
      intro v hv
      obtain ⟨⟨i,j⟩, hmem, rfl⟩ := mem_map.mp hv
      have hi : triangleTrace c i = true := by
        by_contra hf
        simp only [mem_sigma, ite_eq_right hf, notMem_empty, and_false] at hmem
      exact mem_zeroTwos.mpr ⟨hc.2.2.2.2.2.1 i j,
        zero_of_triangleTrace c hc i hi j⟩
    have hZ := Finset.card_le_card hsub
    rw [← triangleCount_eq] at hZ
    have hp := candidate_sizeProfile hc
    have hi := hc.2.2.2.2.2.1
    have hl := count_core c (· = 1) (by decide) hi
    have hh := count_core c (3 ≤ ·) (by decide) hi
    have hk := count_core c (4 ≤ ·) (by decide) hi
    have hr := hc.2.2.2.2.2.2.2.2.2
    change Residual _ (leaves d).card (hubs d).card (exceptionalHubs d).card
      (zeroTwos d b).card at hr
    unfold leaves hubs exceptionalHubs at hr
    rw [hl,hh,hk] at hr
    unfold passesTriangleGuard at h
    rw [decide_eq_false_iff_not, ← code_card c] at h
    apply h
    generalize Fintype.card c.Vertex = n at hr ⊢
    unfold sizeProfile at hp
    rcases hp with hp | hp | hp | hp
    all_goals
      obtain ⟨h₁,h₂,h₃,h₄,_⟩ := hp
      norm_num [h₁]
      rw [h₂,h₃,h₄] at hr
      unfold Residual at hr ⊢
      omega
  simp [checkCode,hg]

end MostafaLeaf
