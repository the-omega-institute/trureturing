/- GID: D5/S3/Topology/QuantitativeFillings/Canonicalization
   generality: G
   mirror-B: D5/B/S3/Topology/QuantitativeFillings/Canonicalization
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [D5/L/Topology/diksteinoppenheimvalentinerbranth2026cosystolic]
   utility: none
   digest: Source loops canonicalize to indexed nerve lifts at cost at most three R per edge. -/

module
public import D5.S3.Topology.QuantitativeFillings.IndexedCover
import Lean.Elab.Tactic.Omega

/-! Canonicalization uses one short member loop per source edge and two per
member transition. Covering actual edges includes singleton edges, hence
also covers vertices. It uses no global connectedness or finiteness. -/
@[expose] public section
namespace D5.S3.Topology.QuantitativeFillings
open BarycentricGraphDistance (Vertex)
open Quiver
set_option autoImplicit false
noncomputable section
local instance canonicalizationDecidableEq (V : Type*) : DecidableEq V := Classical.decEq V
variable {V I : Type*} {K : PreAbstractSimplicialComplex V}
variable {Y : I → PreAbstractSimplicialComplex V} {D1 D2 R : ℕ}

/-- An indexed member containing the given source vertex is a nerve vertex. -/
def memberVertex (i : I) (u : Vertex K) (hu : ({u.val} : Finset V) ∈ Y i) :
    Vertex (nerve (K := K) Y) :=
  ⟨i, ⟨Finset.singleton_nonempty _, u, by simpa using hu⟩⟩

/-- A shared source vertex supplies an actual nerve edge, including a stutter. -/
def nerveEdge {i j : Vertex (nerve (K := K) Y)} (u : Vertex K)
    (hi : ({u.val} : Finset V) ∈ Y i.val) (hj : ({u.val} : Finset V) ∈ Y j.val) :
    i ⟶ j := ⟨⟨Finset.insert_nonempty _ _, u, by
      intro k hk
      rcases Finset.mem_insert.mp hk with rfl | hk
      · exact hi
      · simpa only [Finset.mem_singleton] using (Finset.mem_singleton.mp hk ▸ hj)⟩⟩

namespace CoverData
variable (G : CoverData (K := K) Y D1 D2 R)

/-- A transition through any intersection vertex costs at most two R. -/
theorem transition {i j : Vertex (nerve (K := K) Y)} (e : i ⟶ j)
    (u : Vertex K) (hi : ({u.val} : Finset V) ∈ Y i.val)
    (hj : ({u.val} : Finset V) ∈ Y j.val) :
    ∃ n, n ≤ 2 * R ∧ Deformation
      ((G.basePath i.val u hi).comp (G.basePath j.val u hj).reverse) (G.edgeLift e) n := by
  obtain ⟨q, hqi, hqj, lq⟩ := G.intersectionPaths i.val j.val u (pairPoint e)
    hi hj (pairPoint_left e) (pairPoint_right e)
  let pi := G.basePath i.val u hi
  let pj := G.basePath j.val u hj
  let wi := G.basePath i.val (pairPoint e) (pairPoint_left e)
  let wj := G.basePath j.val (pairPoint e) (pairPoint_right e)
  obtain ⟨ni, hni, ci⟩ := G.shortFillings i.val ((pi.comp q).comp wi.reverse)
    (((G.basePath_supported _ _ _).comp hqi).comp (G.basePath_supported _ _ _).reverse)
    (by dsimp [pi, wi]; simp only [Path.length_comp, length_reverse]
        have h1 := G.basePath_length i.val u hi
        have h2 := G.basePath_length i.val (pairPoint e) (pairPoint_left e)
        omega)
  obtain ⟨nj, hnj, cj⟩ := G.shortFillings j.val
    ((q.reverse.comp pj.reverse).comp wj.reverse.reverse)
    ((hqj.reverse.comp (G.basePath_supported _ _ _).reverse).comp
      (G.basePath_supported _ _ _).reverse.reverse)
    (by dsimp [pj, wj]; simp only [Path.length_comp, length_reverse]
        have h1 := G.basePath_length j.val u hj
        have h2 := G.basePath_length j.val (pairPoint e) (pairPoint_right e)
        omega)
  have ins := (Deformation.cancel q).symm.context pi pj.reverse
  have out := ci.replace.append cj.replace
  have ins' : Deformation (pi.comp pj.reverse)
      ((pi.comp q).comp (q.reverse.comp pj.reverse)) 0 := by
    simpa only [Path.comp_nil, Path.comp_assoc] using ins
  refine ⟨ni + nj, by omega, ?_⟩
  simpa only [pi, pj, wi, wj, edgeLift, Nat.zero_add] using ins'.trans out

/-- The same transition, with the last member path retained on the right. -/
theorem center_transition {i j : Vertex (nerve (K := K) Y)} (e : i ⟶ j)
    (u : Vertex K) (hi : ({u.val} : Finset V) ∈ Y i.val)
    (hj : ({u.val} : Finset V) ∈ Y j.val) :
    ∃ n, n ≤ 2 * R ∧ Deformation (G.basePath i.val u hi)
      ((G.edgeLift e).comp (G.basePath j.val u hj)) n := by
  obtain ⟨n, hn, h⟩ := G.transition e u hi hj
  have ins := (Deformation.cancel_reverse (G.basePath j.val u hj)).symm.append_left
    (G.basePath i.val u hi)
  have out := h.append_right (G.basePath j.val u hj)
  have out' : Deformation
      ((G.basePath i.val u hi).comp
        ((G.basePath j.val u hj).reverse.comp (G.basePath j.val u hj)))
      ((G.edgeLift e).comp (G.basePath j.val u hj)) n := by
    simpa only [Path.comp_assoc] using out
  exact ⟨n, hn, by simpa only [Path.comp_nil, Nat.zero_add] using ins.trans out'⟩

/-- One source edge is replaced inside a single actual covering member. -/
theorem member_edge (i : I) {x y : Vertex K} (e : x ⟶ y)
    (he : ({x.val, y.val} : Finset V) ∈ Y i) :
    let hx : ({x.val} : Finset V) ∈ Y i :=
      (Y i).isRelLowerSet_faces he |>.2
        (by intro a ha; simp only [Finset.mem_singleton] at ha; subst a; simp)
        (Finset.singleton_nonempty _)
    let hy : ({y.val} : Finset V) ∈ Y i :=
      (Y i).isRelLowerSet_faces he |>.2
        (by intro a ha; simp only [Finset.mem_singleton] at ha; subst a; simp)
        (Finset.singleton_nonempty _)
    ∃ n, n ≤ R ∧ Deformation ((G.basePath i x hx).comp e.toPath) (G.basePath i y hy) n := by
  dsimp only
  let hx : ({x.val} : Finset V) ∈ Y i :=
    (Y i).isRelLowerSet_faces he |>.2
      (by intro a ha; simp only [Finset.mem_singleton] at ha; subst a; simp)
      (Finset.singleton_nonempty _)
  let hy : ({y.val} : Finset V) ∈ Y i :=
    (Y i).isRelLowerSet_faces he |>.2
      (by intro a ha; simp only [Finset.mem_singleton] at ha; subst a; simp)
      (Finset.singleton_nonempty _)
  obtain ⟨n, hn, h⟩ := G.shortFillings i
    (((G.basePath i x hx).comp e.toPath).comp (G.basePath i y hy).reverse)
    (((G.basePath_supported _ _ _).comp
      (show Supported (Y i) e.toPath by
        simpa only [Hom.toPath, Supported] using And.intro hx he)).comp
      (G.basePath_supported _ _ _).reverse)
    (by simp only [Path.length_comp, Path.length_toPath, length_reverse]
        have h1 := G.basePath_length i x hx
        have h2 := G.basePath_length i y hy
        omega)
  exact ⟨n, hn, h.replace⟩

/-- The open-path induction retains prescribed endpoint members. -/
theorem canonical_path
    (edgeCover : ∀ {x y : Vertex K} (_e : x ⟶ y), ∃ i, ({x.val, y.val} : Finset V) ∈ Y i)
    (i : Vertex (nerve (K := K) Y)) {x y : Vertex K} (p : FacePath K x y)
    (hi : ({x.val} : Finset V) ∈ Y i.val) :
    ∀ (j : Vertex (nerve (K := K) Y)) (hj : ({y.val} : Finset V) ∈ Y j.val),
    ∃ (Q : FacePath (nerve (K := K) Y) i j) (n : ℕ),
      Q.length ≤ p.length + 1 ∧ n ≤ 3 * R * p.length + 2 * R ∧
      Deformation ((G.basePath i.val x hi).comp p)
        ((G.lift Q).comp (G.basePath j.val y hj)) n := by
  induction p with
  | nil =>
    intro j hj
    let e := nerveEdge x hi hj
    obtain ⟨n, hn, h⟩ := G.center_transition e x hi hj
    exact ⟨e.toPath, n, by simp, by simpa using hn, by
      simpa only [lift, Hom.toPath, Path.comp_nil, Path.nil_comp] using h⟩
  | @cons y z p e ih =>
    intro j hj
    obtain ⟨k, hk⟩ := edgeCover e
    have hy : ({y.val} : Finset V) ∈ Y k :=
      (Y k).isRelLowerSet_faces hk |>.2
        (by intro a ha; simp only [Finset.mem_singleton] at ha; subst a; simp)
        (Finset.singleton_nonempty _)
    have hz : ({z.val} : Finset V) ∈ Y k :=
      (Y k).isRelLowerSet_faces hk |>.2
        (by intro a ha; simp only [Finset.mem_singleton] at ha; subst a; simp)
        (Finset.singleton_nonempty _)
    let kv := memberVertex k y hy
    obtain ⟨Q, n, lQ, hn, h⟩ := ih kv hy
    obtain ⟨ne, hne, he⟩ := G.member_edge k e hk
    let f : kv ⟶ j := nerveEdge z hz hj
    obtain ⟨nt, hnt, ht⟩ := G.center_transition f z hz hj
    have h' := (h.append_right e.toPath).trans (he.append_left (G.lift Q))
    have ht' := ht.append_left (G.lift Q)
    have h'' : Deformation ((G.basePath i.val x hi).comp (p.cons e))
        ((G.lift Q).comp (G.basePath k z hz)) (n + ne) := by
      simpa only [kv, memberVertex, Path.comp_assoc,
        Path.comp_toPath_eq_cons, Path.comp_cons] using h'
    refine ⟨Q.cons f, n + ne + nt, by simpa only [Path.length_cons] using Nat.add_le_add_right lQ 1,
      ?_, ?_⟩
    · simp only [Path.length_cons, Nat.mul_add, Nat.mul_one]
      omega
    · simpa only [lift, Path.comp_assoc] using h''.trans ht'

/-- Every source loop has a particular nerve loop of no greater length and a
relative canonicalization of cost at most 3 R n, including the constant loop. -/
theorem canonical_loop
    (edgeCover : ∀ {x y : Vertex K} (_e : x ⟶ y), ∃ i, ({x.val, y.val} : Finset V) ∈ Y i)
    {x : Vertex K} (p : FacePath K x x) :
    ∃ (i : Vertex (nerve (K := K) Y)) (Q : FacePath (nerve (K := K) Y) i i)
      (C : FacePath K x (G.center i.val)) (n : ℕ),
      Q.length ≤ p.length ∧ n ≤ 3 * R * p.length ∧
      Deformation p ((C.comp (G.lift Q)).comp C.reverse) n := by
  by_cases hp : p.length = 0
  · have hp' := Path.eq_nil_of_length_zero p hp
    subst p
    obtain ⟨i, hi⟩ := edgeCover (stay x)
    have hi : ({x.val} : Finset V) ∈ Y i := by simpa only [Finset.pair_eq_singleton] using hi
    let iv := memberVertex i x hi
    refine ⟨iv, .nil, (G.basePath i x hi).reverse, 0, by simp, by simp, ?_⟩
    simpa only [lift, iv, memberVertex, Path.comp_nil, Path.reverse_reverse] using
      (Deformation.cancel_reverse (G.basePath i x hi)).symm
  · obtain ⟨y, e, q, hlen, heq⟩ := Path.eq_toPath_comp_of_length_eq_succ p
      (n := p.length - 1) (by omega)
    obtain ⟨i, he⟩ := edgeCover e
    have hx : ({x.val} : Finset V) ∈ Y i :=
      (Y i).isRelLowerSet_faces he |>.2
        (by intro a ha; simp only [Finset.mem_singleton] at ha; subst a; simp)
        (Finset.singleton_nonempty _)
    have hy : ({y.val} : Finset V) ∈ Y i :=
      (Y i).isRelLowerSet_faces he |>.2
        (by intro a ha; simp only [Finset.mem_singleton] at ha; subst a; simp)
        (Finset.singleton_nonempty _)
    let iv := memberVertex i x hx
    obtain ⟨Q, m, lQ, hm, hq⟩ := G.canonical_path edgeCover iv q hy iv hx
    obtain ⟨ne, hne, hc⟩ := G.member_edge i e he
    have h := (hc.append_right q).trans hq
    let P := G.basePath i x hx
    have ins := (Deformation.cancel_reverse P).symm.append_right p
    have h' := h.append_left P.reverse
    have out : Deformation ((P.reverse.comp P).comp p)
        ((P.reverse.comp (G.lift Q)).comp P) (ne + m) := by
      simpa only [P, iv, memberVertex, heq, Path.comp_assoc] using h'
    refine ⟨iv, Q, P.reverse, ne + m, by omega, ?_, ?_⟩
    · have plen : p.length = q.length + 1 := by
        simp only [heq, Path.length_comp, Path.length_toPath]
        omega
      rw [plen, Nat.mul_add, Nat.mul_one]
      omega
    · simpa only [P, iv, memberVertex, Path.nil_comp,
        Path.reverse_reverse, Nat.zero_add] using ins.trans out

#print axioms canonical_loop
end CoverData
end
end D5.S3.Topology.QuantitativeFillings
