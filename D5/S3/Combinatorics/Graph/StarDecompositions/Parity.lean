/- GID: D5/S3/Combinatorics/Graph/StarDecompositions/Parity
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/StarDecompositions/Parity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Prescribed outdegree parities and avoidance of a positive outdegree. -/

import D5.S3.Combinatorics.Graph.StarDecompositions.Orientations
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! Prescribed outdegree parities and avoidance of a positive outdegree. -/

section

open Finset

namespace D5.S3.Combinatorics.Graph.StarDecompositions

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

private theorem score_total (o : Orientation G) :
    (∑ v, o.outdegree v) = G.edgeFinset.card :=
  ((exists_orientation_outdegree_iff (G := G) o.outdegree).mp ⟨o, fun _ => rfl⟩).1

/-- Reversing a single edge toggles the two endpoint parities and preserves
the actual outdegrees of every other vertex. -/
private theorem flip (o : Orientation G) {u v : V} (h : G.Adj u v) :
    ∃ o' : Orientation G,
      (o'.outdegree u + 1) % 2 = o.outdegree u % 2 ∧
      (o'.outdegree v + 1) % 2 = o.outdegree v % 2 ∧
      ∀ w, w ≠ u → w ≠ v → o'.outdegree w = o.outdegree w := by
  classical
  let e : G.edgeSet := ⟨s(u,v), G.mem_edgeSet.mpr h⟩
  let other := if o.tail e = u then v else u
  let o' : Orientation G :=
    ⟨fun x => if x = e then other else o.tail x, fun x => by
      by_cases hx : x = e
      · subst x
        rw [ite_eq_left rfl]
        dsimp only [other]
        split
        · exact Sym2.mem_iff.mpr (Or.inr rfl)
        · exact Sym2.mem_iff.mpr (Or.inl rfl)
      · simpa only [ite_eq_right hx] using o.tail_mem x⟩
  have he : ∀ w, o'.outdegree w + (if o.tail e = w then 1 else 0) =
      o.outdegree w + (if other = w then 1 else 0) := by
    intro w
    have count (p : G.edgeSet → Prop) [DecidablePred p] :
        (univ.filter p).card = ((univ.erase e).filter p).card + (if p e then 1 else 0) := by
      have hu : insert e (univ.erase e) = (univ : Finset G.edgeSet) :=
        insert_erase (mem_univ e)
      have hcard := congrArg (fun s => (s.filter p).card) hu.symm
      change (univ.filter p).card = ((insert e (univ.erase e)).filter p).card at hcard
      rw [hcard, filter_insert]
      by_cases hp : p e
      · rw [ite_eq_left hp, ite_eq_left hp, card_insert_of_notMem]
        simp
      · rw [ite_eq_right hp, ite_eq_right hp, Nat.add_zero]
    -- Compare the unchanged edges using an explicit common erased set.
    have same : ((univ.erase e).filter fun x => o'.tail x = w) =
        ((univ.erase e).filter fun x => o.tail x = w) := by
      ext x
      simp only [mem_filter, mem_erase, mem_univ, and_true]
      constructor <;> rintro ⟨hx, ht⟩ <;> exact ⟨hx, by simpa [o', hx] using ht⟩
    unfold Orientation.outdegree
    rw [count (fun x => o'.tail x = w), count (fun x => o.tail x = w), same]
    have ho : o'.tail e = other := by simp [o']
    rw [ho]
    omega
  have hut := he u
  have hvt := he v
  have ht : o.tail e = u ∨ o.tail e = v := Sym2.mem_iff.mp (o.tail_mem e)
  refine ⟨o', ?_, ?_, fun w hwu hwv => ?_⟩
  · rcases ht with ht | ht
    · simp [other, ht, h.ne.symm] at hut
      omega
    · simp [other, ht, h.ne.symm] at hut
      omega
  · rcases ht with ht | ht
    · simp [other, ht, h.ne] at hvt
      omega
    · simp [other, ht, h.ne, h.ne.symm] at hvt
      omega
  · rcases ht with ht | ht
    · simpa [other, ht, Ne.symm hwu, Ne.symm hwv] using he w
    · simpa [other, ht, h.ne.symm, Ne.symm hwu, Ne.symm hwv] using he w

/-- On a vertex set with a dominating pair of adjacent vertices, one can
prescribe the outdegree parities by changing only edges inside that set. -/
private theorem exists_orientation_with_parities
    (o : Orientation G) (S : Finset V) {u v : V} (hu : u ∈ S) (hv : v ∈ S)
    (huv : G.Adj u v) (hdom : ∀ w ∈ S, G.Adj w u ∨ G.Adj w v)
    (target : V → ℕ)
    (hOutside : ∀ w, w ∉ S → target w = o.outdegree w)
    (hTotal : (∑ w, target w) % 2 = G.edgeFinset.card % 2) :
    ∃ o' : Orientation G,
      (∀ w, o'.outdegree w % 2 = target w % 2) ∧
      ∀ w, w ∉ S → o'.outdegree w = o.outdegree w := by
  classical
  have toggle (base : Orientation G) (w : V) (hw : w ∈ S) (hwu : w ≠ u) :
      ∃ next : Orientation G,
        (next.outdegree w + 1) % 2 = base.outdegree w % 2 ∧
        (∀ x, x ≠ w → x ≠ u → next.outdegree x % 2 = base.outdegree x % 2) ∧
        ∀ x, x ∉ S → next.outdegree x = base.outdegree x := by
    by_cases h : G.Adj w u
    · obtain ⟨next, hnext, _, hstay⟩ := flip base h
      exact ⟨next, hnext, fun x hx hx' => congrArg (· % 2) (hstay x hx hx'),
        fun x hx => hstay x (fun h' => hx (h'.symm ▸ hw)) (fun h' => hx (h'.symm ▸ hu))⟩
    · have h' := (hdom w hw).resolve_left h
      obtain ⟨mid, hmid, hmidv, hmidstay⟩ := flip base h'
      obtain ⟨next, hnextv, _, hnextstay⟩ := flip mid huv.symm
      refine ⟨next, ?_, ?_, ?_⟩
      · rwa [hnextstay _ h'.ne hwu]
      · intro x hx hxu
        by_cases hxv : x = v
        · subst x
          omega
        · rw [hnextstay _ hxv hxu, hmidstay _ hx hxv]
      · intro x hx
        have hxw : x ≠ w := fun h => hx (h.symm ▸ hw)
        have hxu : x ≠ u := fun h => hx (h.symm ▸ hu)
        have hxv : x ≠ v := fun h => hx (h.symm ▸ hv)
        rw [hnextstay _ hxv hxu, hmidstay _ hxw hxv]
  have assign (X : Finset V) : X ⊆ S.erase u →
      ∃ out : Orientation G,
        (∀ w ∈ X, out.outdegree w % 2 = target w % 2) ∧
        ∀ w, w ∉ S → out.outdegree w = o.outdegree w := by
    induction X using Finset.induction_on with
    | empty =>
        intro _
        exact ⟨o, by simp, fun _ _ => rfl⟩
    | insert w X hw ih =>
        intro hsub
        obtain ⟨out, hout, houtside⟩ := ih ((subset_insert _ _).trans hsub)
        have hmem := mem_erase.mp (hsub (mem_insert_self _ _))
        by_cases h : out.outdegree w % 2 = target w % 2
        · exact ⟨out, fun x hx => (mem_insert.mp hx).elim (· ▸ h) (hout x), houtside⟩
        · obtain ⟨next, hnext, hsame, hnOutside⟩ := toggle out w hmem.2 hmem.1
          refine ⟨next, ?_, fun x hx => (hnOutside x hx).trans (houtside x hx)⟩
          intro x hx
          rcases mem_insert.mp hx with rfl | hx
          · omega
          · have hx' := mem_erase.mp (hsub (mem_insert_of_mem hx))
            rw [hsame x (fun he => hw (he ▸ hx)) hx'.1, hout x hx]
  obtain ⟨out, hout, houtside⟩ := assign (S.erase u) subset_rfl
  refine ⟨out, fun w => ?_, houtside⟩
  have hother (w : V) (hw : w ≠ u) : out.outdegree w % 2 = target w % 2 := by
    by_cases h : w ∈ S
    · exact hout w (mem_erase.mpr ⟨hw,h⟩)
    · rw [houtside w h, hOutside w h]
  by_cases hw : w = u
  · subst w
    have hsum (X : Finset V) (hX : u ∉ X) :
        (∑ w ∈ X, out.outdegree w) % 2 = (∑ w ∈ X, target w) % 2 := by
      induction X using Finset.induction_on with
      | empty => simp
      | insert w X hw ih =>
          rw [sum_insert hw, sum_insert hw, Nat.add_mod, Nat.add_mod (target w)]
          rw [hother w (fun he => hX (he ▸ mem_insert_self _ _)),
            ih (fun hu => hX (mem_insert_of_mem hu))]
    have he := hsum (univ.erase u) (notMem_erase _ _)
    have h := (score_total out).symm ▸ hTotal
    rw [← sum_erase_add _ _ (mem_univ u), ← sum_erase_add _ _ (mem_univ u)] at h
    omega
  · exact hother w hw

/-- Fix the outgoing neighbors at one vertex and orient every other edge
arbitrarily. -/
theorem exists_orientation_with_outNeighbors_exact (v : V) (X : Finset V)
    (hX : X ⊆ G.neighborFinset v) :
    ∃ o : Orientation G, ∀ w, o.Arc v w ↔ w ∈ X := by
  classical
  let ord := Fintype.equivFin V
  let arc (x y : V) := G.Adj x y ∧
    if x = v then y ∈ X else if y = v then x ∉ X else ord x < ord y
  have hx (x y : V) (h : G.Adj x y) : arc x y ↔ ¬ arc y x := by
    have he : ord x ≠ ord y := fun he => h.ne (ord.injective he)
    by_cases hx : x = v
    · subst x
      simp [arc, h, h.symm, h.ne.symm]
    · by_cases hy : y = v
      · subst y
        simp [arc, h, h.symm, hx]
      · simpa [arc, h, h.symm, hx, hy] using
          (lt_iff_not_ge.trans (not_congr (le_iff_lt_or_eq.trans
            (or_iff_left he.symm))) : ord x < ord y ↔ ¬ ord y < ord x)
  obtain ⟨o, ho⟩ := Orientation.exists_of_arcs arc (fun _ _ h => h.1) hx
  refine ⟨o, fun w => ?_⟩
  simp only [ho, arc]
  exact ⟨And.right, fun h => ⟨(G.mem_neighborFinset _ _).mp (hX h), h⟩⟩

private theorem exists_orientation_with_outNeighbors (v : V) (X : Finset V)
    (hX : X ⊆ G.neighborFinset v) :
    ∃ o : Orientation G, o.outdegree v = X.card := by
  classical
  obtain ⟨o, ho⟩ := exists_orientation_with_outNeighbors_exact (G := G) v X hX
  refine ⟨o, ?_⟩
  rw [o.outdegree_eq_card_arcs]
  congr 1
  ext x
  simp [ho]


end D5.S3.Combinatorics.Graph.StarDecompositions

end

section

open Finset

namespace D5.S3.Combinatorics.Graph.StarDecompositions

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem multipartite_dominating_pair (hm : G.IsCompleteMultipartite) {u v : V}
    (h : G.Adj u v) (w : V) : G.Adj w u ∨ G.Adj w v := by
  by_contra! hw
  exact hm.trans _ _ _ (fun h => hw.1 h.symm) hw.2 h

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- If an induced deletion has no edges, the original nonempty multipartite
graph is a star. All vertices other than the center are leaves. -/
theorem multipartite_star_of_delete_edgeless (hm : G.IsCompleteMultipartite)
    (x : V) (h : ∀ u v, u ≠ x → v ≠ x → ¬ G.Adj u v)
    (he : ∃ u v, G.Adj u v) :
    ∀ w, w ≠ x → G.Adj x w := by
  obtain ⟨u, v, huv⟩ := he
  have hx : ∃ z, z ≠ x ∧ G.Adj x z := by
    by_cases hu : u = x
    · exact ⟨v, hu ▸ huv.ne.symm, hu ▸ huv⟩
    · have hv : v = x := by by_contra hv; exact h u v hu hv huv
      exact ⟨u, hu, hv ▸ huv.symm⟩
  obtain ⟨z, hz, hzx⟩ := hx
  intro w hw
  exact ((multipartite_dominating_pair hm hzx w).resolve_right (h w z hw hz)).symm

private theorem can_fix_score {x u v : V} (hm : G.IsCompleteMultipartite)
    (hu : u ≠ x) (hv : v ≠ x) (huv : G.Adj u v)
    (base : Orientation G) (p : ℕ)
    (hTotal : (p * (Fintype.card V - 1) + base.outdegree x) % 2 =
      G.edgeFinset.card % 2) :
    ∃ o : Orientation G, o.outdegree x = base.outdegree x ∧
      ∀ w, w ≠ x → o.outdegree w % 2 = p % 2 := by
  classical
  let S := (univ : Finset V).erase x
  let target (w : V) := if w = x then base.outdegree x else p
  have hs : (∑ w, target w) = p * (Fintype.card V - 1) + base.outdegree x := by
    rw [← sum_erase_add _ _ (mem_univ x)]
    have hsum : (∑ w ∈ S, target w) = ∑ _w ∈ S, p := by
      apply sum_congr rfl
      intro w hw
      simp [target, (mem_erase.mp hw).1]
    change (∑ w ∈ S, target w) + target x = _
    rw [hsum, sum_const, Nat.nsmul_eq_mul, Nat.mul_comm]
    simp [target, S, card_erase_of_mem]
  obtain ⟨o, hpar, hfixed⟩ := exists_orientation_with_parities base S
    (mem_erase.mpr ⟨hu, mem_univ _⟩) (mem_erase.mpr ⟨hv, mem_univ _⟩)
    huv (fun w _ => multipartite_dominating_pair hm huv w) target
    (fun w hw => by
      have hw' : w = x := by simpa [S] using hw
      simp [target, hw'])
    (by rwa [hs])
  refine ⟨o, hfixed x (notMem_erase _ _), fun w hw => ?_⟩
  simpa [target, hw] using hpar w

private theorem can_assign_constant_parity (hm : G.IsCompleteMultipartite)
    {u v : V} (huv : G.Adj u v) (p : ℕ)
    (hTotal : (Fintype.card V * p) % 2 = G.edgeFinset.card % 2) :
    ∃ o : Orientation G, ∀ w, o.outdegree w % 2 = p % 2 := by
  obtain ⟨base, _⟩ := exists_orientation_with_outNeighbors (G := G) u ∅ (empty_subset _)
  obtain ⟨o, h, _⟩ := exists_orientation_with_parities base univ
    (mem_univ u) (mem_univ v) huv (fun w _ => multipartite_dominating_pair hm huv w)
    (fun _ => p) (by simp) (by simpa using hTotal)
  exact ⟨o, h⟩

private theorem exists_score_fixed {x : V} {q : ℕ} (hq : q ≤ G.degree x) :
    ∃ o : Orientation G, o.outdegree x = q := by
  obtain ⟨X, hX, hc⟩ := exists_subset_card_eq hq
  obtain ⟨o, ho⟩ := exists_orientation_with_outNeighbors (G := G) x X hX
  exact ⟨o, ho.trans hc⟩

private theorem exists_star_orientation (x : V)
    (h : ∀ u v, u ≠ x → v ≠ x → ¬ G.Adj u v) :
    ∃ o : Orientation G, o.outdegree x = G.degree x ∧
      ∀ w, w ≠ x → o.outdegree w = 0 := by
  classical
  let arc (u v : V) := G.Adj u v ∧ u = x
  obtain ⟨o, ho⟩ := Orientation.exists_of_arcs arc (fun _ _ h => h.1) (by
    intro u v huv
    by_cases hu : u = x
    · subst u
      simp [arc, huv, huv.ne.symm]
    · have hv : v = x := by by_contra hv; exact h u v hu hv huv
      subst v
      simp [arc, huv.symm, hu])
  refine ⟨o, ?_, ?_⟩
  · rw [o.outdegree_eq_card_arcs, ← G.card_neighborFinset_eq_degree]
    congr 1
    ext w
    simp [ho, arc, G.mem_neighborFinset]
  · intro w hw
    rw [o.outdegree_eq_card_arcs]
    simp [ho, arc, hw]

private theorem even_edges_of_small_degrees (hm : G.IsCompleteMultipartite)
    (hc : 4 ≤ Fintype.card V) (he : ∃ u v, G.Adj u v)
    (hd : ∀ v, G.degree v ≤ 2) : G.edgeFinset.card % 2 = 0 := by
  classical
  have hsum {u v : V} (h : G.Adj u v) : Fintype.card V ≤ G.degree u + G.degree v := by
    have hU : G.neighborFinset u ∪ G.neighborFinset v = univ := by
      apply eq_univ_of_forall
      intro w
      rcases multipartite_dominating_pair hm h w with hw | hw
      · exact mem_union_left _ ((G.mem_neighborFinset _ _).mpr hw.symm)
      · exact mem_union_right _ ((G.mem_neighborFinset _ _).mpr hw.symm)
    simpa only [hU, card_univ, G.card_neighborFinset_eq_degree] using
      card_union_le (s := G.neighborFinset u) (t := G.neighborFinset v)
  obtain ⟨u,v,huv⟩ := he
  have hcard : Fintype.card V = 4 := by
    have := hsum huv
    have := hd u
    have := hd v
    omega
  have hd' (w : V) : G.degree w = 2 := by
    obtain ⟨z, hz⟩ : ∃ z, G.Adj w z := by
      rcases multipartite_dominating_pair hm huv w with h | h
      · exact ⟨u,h⟩
      · exact ⟨v,h⟩
    have := hsum hz
    have := hd z
    have := hd w
    omega
  have hs := G.sum_degrees_eq_twice_card_edges
  rw [show (∑ w, G.degree w) = ∑ _w : V, (2 : ℕ) from sum_congr rfl (fun w _ => hd' w),
    sum_const, card_univ, hcard] at hs
  simp at hs
  omega

/-- A complete multipartite graph on at least four vertices can avoid any
one specified positive outdegree at every vertex. -/
theorem exists_orientation_avoiding_positive_score (hm : G.IsCompleteMultipartite)
    (hc : 4 ≤ Fintype.card V) {g : ℕ} (hg : 0 < g) :
    ∃ o : Orientation G, ∀ w, o.outdegree w ≠ g := by
  classical
  by_cases he : ∃ u v, G.Adj u v
  swap
  · push Not at he
    have empty : IsEmpty G.edgeSet := ⟨fun e => by
      have h : G.Adj e.val.out.1 e.val.out.2 := G.mem_edgeSet.mp (by
        rw [Sym2.mk_fst_out_snd_out]; exact e.property)
      exact he _ _ h⟩
    let o : Orientation G := ⟨isEmptyElim, fun e => isEmptyElim e⟩
    exact ⟨o, fun w => by simp [Orientation.outdegree, hg.ne]⟩
  obtain ⟨u,v,huv⟩ := he
  let p := 1 - g % 2
  have hpd : p % 2 ≠ g % 2 := by omega
  by_cases hTot : (Fintype.card V * p) % 2 = G.edgeFinset.card % 2
  · obtain ⟨o, ho⟩ := can_assign_constant_parity hm huv p hTot
    exact ⟨o, fun w h => hpd ((ho w).symm.trans (congrArg (· % 2) h))⟩
  have canFix (x u v : V) (hu : u ≠ x) (hv : v ≠ x) (hAdj : G.Adj u v)
      (q : ℕ) (hq : q ≤ G.degree x) (hqn : q ≠ g) (hqp : q % 2 = g % 2) :
      ∃ o : Orientation G, ∀ w, o.outdegree w ≠ g := by
    obtain ⟨base, hb⟩ := exists_score_fixed (G := G) hq
    have hh : p * (Fintype.card V - 1) + p = Fintype.card V * p := by
      rw [Nat.mul_comm (Fintype.card V) p, ← Nat.mul_succ]
      congr 1
      omega
    have hTot' : (p * (Fintype.card V - 1) + base.outdegree x) % 2 =
        G.edgeFinset.card % 2 := by
      rw [hb]
      omega
    obtain ⟨o, ho, hp⟩ := can_fix_score hm hu hv hAdj base p hTot'
    refine ⟨o, fun w h => ?_⟩
    by_cases hw : w = x
    · subst w
      exact hqn (hb.symm.trans (ho.symm.trans h))
    · exact hpd ((hp w hw).symm.trans (congrArg (· % 2) h))
  by_cases hg1 : g = 1
  swap
  · obtain ⟨x, hxu, hxv⟩ : ∃ x, x ≠ u ∧ x ≠ v := by
      by_contra! h
      have hU : ({u,v} : Finset V) = univ := eq_univ_of_forall fun x => by
        by_cases hx : x = u
        · simp [hx]
        · simp [h x hx]
      have hle := card_insert_le u ({v} : Finset V)
      rw [hU, card_univ, card_singleton] at hle
      omega
    by_cases hg0 : g % 2 = 0
    · exact canFix x u v hxu.symm hxv.symm huv 0 (Nat.zero_le _) hg.ne (by omega)
    · have hd : 1 ≤ G.degree x := by
        apply (G.degree_pos x).mpr
        obtain h | h := multipartite_dominating_pair hm huv x
        · exact fun he => he u h
        · exact fun he => he v h
      exact canFix x u v hxu.symm hxv.symm huv 1 hd (Ne.symm hg1) (by omega)
  subst g
  by_cases hStar : ∃ x, ∀ u v, u ≠ x → v ≠ x → ¬ G.Adj u v
  · obtain ⟨x,hx⟩ := hStar
    have hLeaves := multipartite_star_of_delete_edgeless hm x hx ⟨u,v,huv⟩
    have hN : G.neighborFinset x = univ.erase x := by
      ext w
      simp only [G.mem_neighborFinset, mem_erase, mem_univ, and_true]
      exact ⟨fun ha => ha.ne.symm, hLeaves w⟩
    have hd : 3 ≤ G.degree x := by
      rw [← G.card_neighborFinset_eq_degree, hN, card_erase_of_mem (mem_univ _), card_univ]
      omega
    obtain ⟨o, ho, hzero⟩ := exists_star_orientation x hx
    refine ⟨o, fun w => ?_⟩
    by_cases hw : w = x
    · subst w
      omega
    · rw [hzero w hw]
      decide
  push Not at hStar
  obtain ⟨x, hx⟩ : ∃ x, 3 ≤ G.degree x := by
    by_contra! hh
    have := even_edges_of_small_degrees hm hc ⟨u,v,huv⟩ (fun w => by have := hh w; omega)
    simp [p, this] at hTot
  obtain ⟨u',v',hu,hv,ha⟩ := hStar x
  exact canFix x u' v' hu hv ha 3 hx (by decide) (by decide)


end D5.S3.Combinatorics.Graph.StarDecompositions

end
