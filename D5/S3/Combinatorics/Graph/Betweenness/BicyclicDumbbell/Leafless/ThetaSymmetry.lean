/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Leafless/ThetaSymmetry
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Leafless/LeaflessIsomorphism
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Transport theta graph geodesics by branch reversal. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Leafless.TwoBranches

open SimpleGraph Finset MostafaTwoBranches
open scoped Sym2

namespace MostafaTheta

variable {V : Type*} {G : SimpleGraph V} {u v : V}

theorem getVert_ne_start_of_index {p : G.Walk u v} (hp : p.IsPath)
    {i : ℕ} (hi : 0 < i) (hil : i ≤ p.length) : p.getVert i ≠ u := by
  intro h
  have h0 := hp.getVert_injOn hil (Nat.zero_le p.length) (by simpa using h)
  omega

theorem getVert_ne_end_of_index {p : G.Walk u v} (hp : p.IsPath)
    {i : ℕ} (hil : i < p.length) : p.getVert i ≠ v := by
  intro h
  have h0 := hp.getVert_injOn hil.le (le_refl p.length) (by simpa using h)
  omega

private theorem reflect_index_agree {p q : G.Path u v}
    (hmeet : ∀ x, x ∈ p.val.support → x ∈ q.val.support → x = u ∨ x = v)
    {i j : ℕ} (hi : i ≤ p.val.length) (hj : j ≤ q.val.length)
    (he : p.val.getVert i = q.val.getVert j) :
    p.val.getVert (p.val.length - i) = q.val.getVert (q.val.length - j) := by
  have hm := hmeet _ (p.val.getVert_mem_support i) (he ▸ q.val.getVert_mem_support j)
  rcases hm with h | h
  · have h0 : i = 0 := p.property.getVert_injOn hi (Nat.zero_le _) (by simpa using h)
    have h1 : j = 0 :=
      q.property.getVert_injOn hj (Nat.zero_le _) (by simpa using he.symm.trans h)
    simp [h0, h1]
  · have h0 : i = p.val.length := p.property.getVert_injOn hi (Nat.le_refl _) (by simpa using h)
    have h1 : j = q.val.length :=
      q.property.getVert_injOn hj (Nat.le_refl _) (by simpa using he.symm.trans h)
    simp [h0, h1]

theorem vertex_on_path_family {I : Type*} (P : I → G.Path u v)
    (hcover : ∀ e ∈ G.edgeSet, ∃ k, e ∈ (P k).val.edgeSet)
    (hG : G.Connected) (huv : u ≠ v) (x : V) :
    ∃ (k : I) (i : ℕ), i ≤ (P k).val.length ∧ (P k).val.getVert i = x := by
  classical
  have hnb : ∃ y, G.Adj x y := by
    let z := if _ : x = u then v else u
    have hxz : x ≠ z := by
      dsimp [z]
      split_ifs with h
      · rwa [h]
      · exact h
    obtain ⟨p⟩ := hG x z
    exact ⟨p.snd, p.adj_snd (Walk.not_nil_of_ne hxz)⟩
  obtain ⟨y, hxy⟩ := hnb
  obtain ⟨k, hk⟩ := hcover s(x, y) hxy
  obtain ⟨i, hi, hil⟩ := Walk.mem_support_iff_exists_getVert.mp
    ((P k).val.fst_mem_support_of_mem_edges (show s(x, y) ∈ (P k).val.edges from hk))
  exact ⟨k, i, hil, hi⟩

/-- Reflect a family of paths with no shared interior and covering all edges. -/
theorem exists_path_family_reflection {I : Type*} (P : I → G.Path u v)
    (hmeet : ∀ k l, k ≠ l → ∀ x, x ∈ (P k).val.support → x ∈ (P l).val.support →
      x = u ∨ x = v)
    (hcover : ∀ e ∈ G.edgeSet, ∃ k, e ∈ (P k).val.edgeSet)
    (hG : G.Connected) (huv : u ≠ v) :
    ∃ e : G ≃g G, ∀ k i, i ≤ (P k).val.length →
      e ((P k).val.getVert i) = (P k).val.getVert ((P k).val.length - i) := by
  classical
  choose k i hi hx using vertex_on_path_family P hcover hG huv
  let f (x : V) := (P (k x)).val.getVert ((P (k x)).val.length - i x)
  have hf (l : I) (j : ℕ) (hj : j ≤ (P l).val.length) :
      f ((P l).val.getVert j) = (P l).val.getVert ((P l).val.length - j) := by
    let x := (P l).val.getVert j
    change (P (k x)).val.getVert ((P (k x)).val.length - i x) = _
    by_cases hk : k x = l
    · have hil : i x ≤ (P l).val.length := by simpa only [hk] using hi x
      have hxl : (P l).val.getVert (i x) = (P l).val.getVert j :=
        by simpa only [hk] using hx x
      have hij := (P l).property.getVert_injOn hil hj hxl
      simp only [hk, hij]
    · exact reflect_index_agree (hmeet _ _ hk) (hi x) hj (hx x)
  have hinv : Function.Involutive f := by
    intro x
    have h := hf (k x) (i x) (hi x)
    rw [hx] at h
    rw [h, hf _ _ (Nat.sub_le _ _), Nat.sub_sub_self (hi x), hx]
  have hadj {x y} (h : G.Adj x y) : G.Adj (f x) (f y) := by
    obtain ⟨l, hl⟩ := hcover s(x, y) h
    let p := (P l).val
    obtain ⟨j, hj, he⟩ := p.mk_mem_edges_iff_exists.mp
      (show s(x, y) ∈ p.edges from hl)
    have hedge := p.adj_getVert_succ (i := p.length - (j + 1)) (by omega)
    have hidx : p.length - (j + 1) + 1 = p.length - j := by omega
    rw [hidx] at hedge
    have hfx := hf l j hj.le
    have hfy := hf l (j + 1) (Nat.succ_le_of_lt hj)
    change f (p.getVert j) = _ at hfx
    change f (p.getVert (j + 1)) = _ at hfy
    rw [← hfx, ← hfy] at hedge
    rcases Sym2.eq_iff.mp he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2] at hedge
      exact hedge.symm
    · rw [h1, h2] at hedge
      exact hedge
  refine ⟨⟨hinv.toPerm f, ?_⟩, hf⟩
  intro x y
  change G.Adj (f x) (f y) ↔ G.Adj x y
  exact ⟨fun h => by simpa only [hinv x, hinv y] using hadj h, hadj⟩

/-- The three-path witnesses in the checked classifier, indexed by `Fin 3`. -/
theorem exists_theta_path_family (hθ : ThetaPaths G u v) :
    ∃ P : Fin 3 → G.Path u v,
      (∀ k l, k ≠ l → ∀ x, x ∈ (P k).val.support → x ∈ (P l).val.support →
        x = u ∨ x = v) ∧
      (∀ k l, k ≠ l → Disjoint (P k).val.edgeSet (P l).val.edgeSet) ∧
      (∀ e ∈ G.edgeSet, ∃ k, e ∈ (P k).val.edgeSet) := by
  obtain ⟨p, q, r, hpq, hpr, hqr, hpqe, hpre, hqre, hcover⟩ := hθ
  let P : Fin 3 → G.Path u v := fun k => if k = 0 then p else if k = 1 then q else r
  refine ⟨P, ?_, ?_, ?_⟩
  · intro k l hkl x hk hl
    fin_cases k <;> fin_cases l <;> first
    | contradiction
    | exact hpq x hk hl
    | exact hpq x hl hk
    | exact hpr x hk hl
    | exact hpr x hl hk
    | exact hqr x hk hl
    | exact hqr x hl hk
  · intro k l hkl
    fin_cases k <;> fin_cases l <;> first
    | contradiction
    | exact hpqe
    | exact hpqe.symm
    | exact hpre
    | exact hpre.symm
    | exact hqre
    | exact hqre.symm
  · intro e he
    rw [← hcover] at he
    rcases he with (hp | hq) | hr
    · exact ⟨0, hp⟩
    · exact ⟨1, hq⟩
    · exact ⟨2, hr⟩

end MostafaTheta
