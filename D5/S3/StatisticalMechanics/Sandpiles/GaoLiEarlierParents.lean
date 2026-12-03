/- GID: D5/S3/StatisticalMechanics/Sandpiles/GaoLiEarlierParents
   generality: G
   mirror-B: D5/B/S3/StatisticalMechanics/Sandpiles/GaoLiEarlierParents
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [D5/S3/Combinatorics/Graph/DirectedAllMinorsMatrixTree]
   utility: none
   digest: Earlier-parent assignments inject into rooted forests. -/
import D5.S3.StatisticalMechanics.Sandpiles.GaoLiStrongPathBridge
import D5.S3.Combinatorics.Graph.DirectedAllMinorsMatrixTree

open scoped BigOperators Matrix
open Finset Matrix

namespace GaoLiStrongPath

section Forest

variable {N : ℕ}

/-- Edges are oriented away from the root. -/
def forestGraph (F : Finset (Fin N × Fin N)) : SimpleGraph (Fin N) :=
  SimpleGraph.fromRel (fun x y => (x, y) ∈ F)

/-- The single-root specialization of the directed matrix-tree forest. -/
abbrev RootedForest (root : Fin N) :=
  {F : Finset (Fin N × Fin N) //
    (∀ e ∈ F, e.1 ≠ e.2) ∧
    (forestGraph F).IsAcyclic ∧
    (∀ v, (forestGraph F).Reachable root v) ∧
    (∀ a b, (a, b) ∈ F → (forestGraph F).dist root a < (forestGraph F).dist root b)}

private theorem symEdge_surjective (F : Finset (Fin N × Fin N))
    (hne : ∀ e ∈ F, e.1 ≠ e.2) :
    Function.Surjective (fun e : F =>
      (⟨s(e.val.1, e.val.2), ⟨hne e.val e.property, Or.inl e.property⟩⟩ :
        (forestGraph F).edgeSet)) := by
  rintro ⟨edge, he⟩
  induction edge using Sym2.inductionOn with
  | _ a b =>
    change a ≠ b ∧ ((a, b) ∈ F ∨ (b, a) ∈ F) at he
    rcases he.2 with h | h
    · exact ⟨⟨(a, b), h⟩, rfl⟩
    · exact ⟨⟨(b, a), h⟩, Subtype.ext (Sym2.eq_swap)⟩

theorem rootedForest_card {root : Fin N} (F : RootedForest root) :
    F.val.card + 1 = N := by
  let G := forestGraph F.val
  let : Nonempty (Fin N) := ⟨root⟩
  have hc : G.Connected := ⟨fun x y => (F.property.2.2.1 x).symm.trans
    (F.property.2.2.1 y)⟩
  have ht : G.IsTree := ⟨hc, F.property.2.1⟩
  let edge (e : F.val) : G.edgeSet :=
    ⟨s(e.val.1, e.val.2), ⟨F.property.1 e.val e.property, Or.inl e.property⟩⟩
  have he : Function.Injective edge := by
    intro a b h
    have he : s(a.val.1, a.val.2) = s(b.val.1, b.val.2) := congrArg Subtype.val h
    rcases Sym2.mk_eq_mk_iff.mp he with h | h
    · exact Subtype.ext h
    · have h₁ := F.property.2.2.2 _ _ a.property
      have h₂ := F.property.2.2.2 _ _ b.property
      have ha := congrArg Prod.fst h
      have hb := congrArg Prod.snd h
      change a.val.1 = b.val.2 at ha
      change a.val.2 = b.val.1 at hb
      change (forestGraph F.val).dist root a.val.1 <
        (forestGraph F.val).dist root a.val.2 at h₁
      rw [ha, hb] at h₁
      exact (Nat.lt_asymm h₁ h₂).elim
  have hc := Nat.card_congr (Equiv.ofBijective edge ⟨he, symEdge_surjective F.val F.property.1⟩)
  have htree := (SimpleGraph.isTree_iff_connected_and_card.mp ht).2
  rw [← hc, Nat.card_eq_fintype_card, Fintype.card_coe, Nat.card_fin] at htree
  exact htree

variable (root : Fin N)

/-- A parent assignment decreases the vertex label at each step toward the root. -/
abbrev EarlierAssignment (G : SimpleGraph (Fin N)) :=
  ∀ v : {v : Fin N // v ≠ root}, {p : Fin N // p < v.val ∧ G.Adj p v.val}

noncomputable def assignmentEdges {G : SimpleGraph (Fin N)}
    (p : EarlierAssignment root G) : Finset (Fin N × Fin N) :=
  Finset.univ.image fun v => ((p v).val, v.val)

private theorem assignmentEdges_card {G : SimpleGraph (Fin N)}
    (p : EarlierAssignment root G) :
    (assignmentEdges root p).card + 1 = N := by
  classical
  rw [assignmentEdges, Finset.card_image_of_injective _ (fun a b h => Subtype.ext
    (congrArg Prod.snd h)), Finset.card_univ, Fintype.card_subtype_compl (· = root)]
  simp
  have := root.isLt
  omega

theorem assignmentEdges_le {G : SimpleGraph (Fin N)}
    (p : EarlierAssignment root G) (x y : Fin N) (h : (x, y) ∈ assignmentEdges root p) :
    x < y ∧ G.Adj x y := by
  obtain ⟨v, _, he⟩ := Finset.mem_image.mp h
  cases he
  exact (p v).property

/-- Earlier-parent choices give acyclic rooted forests with increasing root distance. -/
noncomputable def assignmentForest {G : SimpleGraph (Fin N)}
    (p : EarlierAssignment root G) : RootedForest root := by
  classical
  let F := assignmentEdges root p
  let T := forestGraph F
  have hne (e : Fin N × Fin N) (he : e ∈ F) : e.1 ≠ e.2 :=
    (assignmentEdges_le root p _ _ he).1.ne
  have parent_adj (v : {v : Fin N // v ≠ root}) : T.Adj (p v).val v.val :=
    ⟨(p v).property.1.ne, Or.inl (Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩)⟩
  have rootPath (v : Fin N) : ∃ w : T.Walk root v, w.IsPath ∧ ∀ x ∈ w.support, x ≤ v := by
    suffices h : ∀ k : ℕ, ∀ v : Fin N, v.val = k →
        ∃ w : T.Walk root v, w.IsPath ∧ ∀ x ∈ w.support, x ≤ v from h _ v rfl
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro v hv
      by_cases hroot : v = root
      · subst v
        exact ⟨.nil, by simp, by simp⟩
      · let child : {v : Fin N // v ≠ root} := ⟨v, hroot⟩
        have hlt := (p child).property.1
        obtain ⟨w, hw, hsupport⟩ := ih (p child).val.val (by
          rw [← hv]
          exact hlt) (p child).val rfl
        refine ⟨w.concat (parent_adj child), hw.concat ?_ _, ?_⟩
        · exact fun hmem => (not_le_of_gt hlt) (hsupport _ hmem)
        · intro x hx
          rw [SimpleGraph.Walk.support_concat] at hx
          rcases List.mem_append.mp hx with hx | hx
          · exact (hsupport _ hx).trans hlt.le
          · exact (List.mem_singleton.mp hx).le
  have hr (v : Fin N) : T.Reachable root v := ⟨(rootPath v).choose⟩
  let : Nonempty (Fin N) := ⟨root⟩
  have hc : T.Connected := ⟨fun a b => (hr a).symm.trans (hr b)⟩
  have hh := Nat.card_le_card_of_surjective _ (symEdge_surjective F hne)
  have hF := assignmentEdges_card root p
  rw [Nat.card_eq_fintype_card (α := F), Fintype.card_coe] at hh
  change Nat.card T.edgeSet ≤ F.card at hh
  change F.card + 1 = N at hF
  have hmin := hc.card_vert_le_card_edgeSet_add_one
  rw [Nat.card_fin] at hmin
  have ht : T.IsTree := SimpleGraph.isTree_iff_connected_and_card.mpr ⟨hc, by rw [Nat.card_fin]; omega⟩
  refine ⟨F, hne, ht.isAcyclic, hr, ?_⟩
  intro a b hab
  obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hab
  cases hv
  obtain ⟨w, hpath, hsupport⟩ := rootPath (p v).val
  have hnew := hpath.concat (fun hmem => (not_le_of_gt (p v).property.1) (hsupport _ hmem))
    (parent_adj v)
  obtain ⟨wa, hwa, hla⟩ := (hr (p v).val).exists_path_of_dist
  obtain ⟨wb, hwb, hlb⟩ := (hr v.val).exists_path_of_dist
  have ha : wa = w := congrArg Subtype.val ((ht.isAcyclic.subsingleton_path _ _).elim ⟨wa, hwa⟩ ⟨w, hpath⟩)
  have hb : wb = w.concat (parent_adj v) :=
    congrArg Subtype.val ((ht.isAcyclic.subsingleton_path _ _).elim ⟨wb, hwb⟩ ⟨_, hnew⟩)
  rw [← hla, ← hlb, ha, hb, SimpleGraph.Walk.length_concat]
  exact Nat.lt_succ_self _

theorem assignmentForest_injective {G : SimpleGraph (Fin N)} :
    Function.Injective (assignmentForest root (G := G)) := by
  intro p q h
  funext v
  apply Subtype.ext
  have hm : ((p v).val, v.val) ∈ assignmentEdges root p :=
    Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩
  have he := congrArg Subtype.val h
  change assignmentEdges root p = assignmentEdges root q at he
  rw [he] at hm
  obtain ⟨w, _, hw⟩ := Finset.mem_image.mp hm
  have hv : w = v := Subtype.ext (congrArg Prod.snd hw)
  subst w
  exact (congrArg Prod.fst hw).symm

end Forest

end GaoLiStrongPath
