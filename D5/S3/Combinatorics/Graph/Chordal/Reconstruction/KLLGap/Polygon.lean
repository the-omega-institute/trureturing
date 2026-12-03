/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/KLLGap/Polygon
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Rooted chordal triangulations preserve the ordered boundary darts. -/
import D5.S3.Combinatorics.Graph.Chordal.EliminationForest

/-! # Rooted triangulations of chordal polygons -/

namespace KLLChordalGap

open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- A triangulation with one edge as root and an ordered list of exterior darts.
A leaf is an exterior edge and a branch fills a triangle. -/
inductive PolygonTree (G : SimpleGraph V) : V → V → List G.Dart → Type _
  | leaf {a b : V} (h : G.Adj a b) : PolygonTree G a b [⟨(a, b), h⟩]
  | branch {a b c : V} {l r : List G.Dart} (h : G.Adj a c) :
      PolygonTree G a b l → PolygonTree G b c r → PolygonTree G a c (l ++ r)

private theorem endpoints_ne_of_pos {a b : V} {p : G.Walk a b}
    (hp : p.IsPath) (hlen : 0 < p.length) : a ≠ b := by
  intro he
  have h := hp.getVert_injOn (show 0 ∈ Set.Iic p.length by simp)
    (show p.length ∈ Set.Iic p.length by simp) (by simpa using he)
  omega

private noncomputable def graftLeaf {a b : V} {es : List G.Dart}
    (T : PolygonTree G a b es) (split : G.Dart → List G.Dart)
    (H : ∀ e : G.Dart, PolygonTree G e.fst e.snd (split e)) :
    PolygonTree G a b (es.flatMap split) := by
  induction T with
  | @leaf a b h => simpa using H ⟨(a, b), h⟩
  | @branch a b c l r h L R ihL ihR =>
    simpa only [List.flatMap_append] using PolygonTree.branch h ihL ihR

/-- A path in a finite chordal graph with adjacent endpoints has a rooted
triangulation whose leaves are its original darts in path order. -/
theorem exists_polygon_tree [Finite V] (hG : G.IsChordal)
    {a b : V} (p : G.Walk a b) (hab : G.Adj a b) (hp : p.IsPath) :
    Nonempty (PolygonTree G a b p.darts) := by
  classical
  induction hl : p.length using Nat.strong_induction_on generalizing a b with
  | h n ih =>
    by_cases hlen : 1 < p.length
    · obtain ⟨z, hz, hs⟩ := hG.exists_simplicial_in_finset p.support.toFinset
        ⟨a, by simp⟩
      have hsupp (x y : V) (hx : x ∈ p.support) (hy : y ∈ p.support)
          (hzx : G.Adj z x) (hzy : G.Adj z y) (hxy : x ≠ y) : G.Adj x y :=
        hs x (by simpa using hx) y (by simpa using hy) hzx hzy hxy
      obtain ⟨L, R, _, _, he⟩ := hp.mem_support_iff_exists_append.mp
        (show z ∈ p.support by simpa using hz)
      cases R with
      | nil =>
        cases L with
        | nil => simp [he] at hlen
        | cons hL L =>
          obtain ⟨u, L', huz, hL⟩ := Walk.exists_cons_eq_concat hL L
          have he' : p = L'.concat huz := by simpa using he.trans (congrArg (·.append .nil) hL)
          have hp' : L'.IsPath := (Walk.isPath_concat huz).mp (he' ▸ hp) |>.1
          have hu : u ∈ p.support := by rw [he', Walk.support_concat]; simp
          have hne : a ≠ u := endpoints_ne_of_pos hp' (by rw [he', Walk.length_concat] at hlen; omega)
          have hchord := hsupp a u p.start_mem_support hu hab.symm huz.symm hne
          have hl' : L'.length < n := by rw [← hl, he', Walk.length_concat]; omega
          obtain ⟨T⟩ := ih _ hl' L' hchord hp' rfl
          rw [he', Walk.darts_concat, List.concat_eq_append]
          exact ⟨PolygonTree.branch hab T (PolygonTree.leaf huz)⟩
      | @cons z v b hzv R =>
        cases L with
        | nil =>
          have he' : p = Walk.cons hzv R := by simpa using he
          have hp' : R.IsPath := Walk.IsPath.of_cons (he' ▸ hp)
          have hv : v ∈ p.support := by rw [he', Walk.support_cons]; simp
          have hne : v ≠ b := endpoints_ne_of_pos hp' (by rw [he', Walk.length_cons] at hlen; omega)
          have hchord := hsupp v b hv p.end_mem_support hzv hab hne
          have hl' : R.length < n := by rw [← hl, he', Walk.length_cons]; omega
          obtain ⟨T⟩ := ih _ hl' R hchord hp' rfl
          rw [he', Walk.darts_cons]
          exact ⟨PolygonTree.branch hab (PolygonTree.leaf hzv) T⟩
        | @cons a u' z hau' L =>
          obtain ⟨u, L', huz, hL⟩ := Walk.exists_cons_eq_concat hau' L
          rw [hL] at he
          have hshort : (L'.concat huz).append (Walk.cons hzv R) =
              L'.append (Walk.cons huz (Walk.cons hzv R)) := Walk.concat_append ..
          rw [hshort] at he
          have hu : u ∈ p.support := by
            rw [he, Walk.support_append_eq_support_dropLast_append]
            simp
          have hv : v ∈ p.support := by
            rw [he, Walk.support_append_eq_support_dropLast_append]
            simp
          have huv : u ≠ v := by
            have hh : (Walk.cons huz (Walk.cons hzv R)).IsPath := by
              rw [he] at hp
              exact hp.of_append_right
            intro h
            simp [Walk.isPath_def, h] at hh
          have hchord : G.Adj u v :=
            hsupp u v hu hv huz.symm hzv huv
          let p' := L'.append (Walk.cons hchord R)
          have hp' : p'.IsPath := by
            rw [Walk.isPath_def] at hp ⊢
            rw [he, Walk.support_append_eq_support_dropLast_append] at hp
            have hh := hp.sublist (show p'.support.Sublist (L'.support.dropLast ++
                (Walk.cons huz (Walk.cons hzv R)).support) by
              unfold p'
              rw [Walk.support_append_eq_support_dropLast_append]
              simp only [Walk.support_cons]
              exact (List.Sublist.cons_cons _
                (List.Sublist.cons _ (List.Sublist.refl R.support))).append_left _)
            exact hh
          have hlen' : p'.length < n := by
            dsimp [p']
            rw [← hl, he]
            simp
          obtain ⟨T⟩ := ih _ hlen' p' hab hp' rfl
          let e : G.Dart := ⟨(u, v), hchord⟩
          let split := fun x : G.Dart => if x = e then [⟨(u, z), huz⟩, ⟨(z, v), hzv⟩] else [x]
          have ht (x : G.Dart) : PolygonTree G x.fst x.snd (split x) := by
            by_cases h : x = e
            · subst x
              simpa [split, e] using
                PolygonTree.branch hchord (PolygonTree.leaf huz) (PolygonTree.leaf hzv)
            · simpa only [split, ite_eq_right h] using PolygonTree.leaf x.adj
          have hnot (x : G.Dart) (hx : x ∈ L'.darts ++ R.darts) : x ≠ e := by
            intro hx'
            subst x
            have hnod : p'.darts.Nodup := Walk.darts_nodup_of_support_nodup hp'.support_nodup
            have hdl : p'.darts = L'.darts ++ e :: R.darts := by simp [p', e]
            rw [hdl, List.nodup_append'] at hnod
            rcases List.mem_append.mp hx with hx | hx
            · exact List.disjoint_left.mp hnod.2.2 hx (by simp)
            · exact (List.nodup_cons.mp hnod.2.1).1 hx
          have hleft : L'.darts.flatMap split = L'.darts := by
            calc
              _ = L'.darts.flatMap (fun x => [x]) := List.flatMap_congr
                (fun x hx => ite_eq_right (hnot x (List.mem_append_left _ hx)))
              _ = _ := by simp
          have hright : R.darts.flatMap split = R.darts := by
            calc
              _ = R.darts.flatMap (fun x => [x]) := List.flatMap_congr
                (fun x hx => ite_eq_right (hnot x (List.mem_append_right _ hx)))
              _ = _ := by simp
          have hcert := graftLeaf T split ht
          have hb : p'.darts.flatMap split = p.darts := by
            rw [he]
            simp [p', split, e, hleft, hright, List.flatMap_append]
          exact ⟨hb ▸ hcert⟩
    · have hpos : 0 < p.length := Walk.not_nil_iff_lt_length.mp (fun h => hab.ne h.eq)
      have hone : p.length = 1 := by omega
      cases p with
      | nil => simp at hone
      | cons h p =>
        cases p with
        | nil => exact ⟨PolygonTree.leaf h⟩
        | cons h' p => simp at hone

end KLLChordalGap
