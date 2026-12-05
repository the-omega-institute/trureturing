/- GID: D5/S3/Combinatorics/Graph/StarDecompositions/LargePart
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/StarDecompositions/LargePart
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Decomposition by parity and score assignment across a large part. -/

import D5.S3.Combinatorics.Graph.StarDecompositions.Parity
import D5.S3.Combinatorics.Graph.StarDecompositions.LowDegree
import Mathlib.Tactic.Linarith

/-! Decomposition by parity and score assignment across a large part. -/

section

open Finset

namespace D5.S3.Combinatorics.Graph.StarDecompositions

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

private theorem positive_of_successor (f : V → V) (hf : ∀ w, G.Adj w (f w))
    (hn : ∀ w, f (f w) ≠ w) :
    ∃ o : Orientation G, ∀ w, 0 < o.outdegree w := by
  classical
  let ord := Fintype.equivFin V
  let arc (u v : V) := G.Adj u v ∧ (f u = v ∨ (f v ≠ u ∧ ord u < ord v))
  have xor (u v : V) (huv : G.Adj u v) : arc u v ↔ ¬ arc v u := by
    have hne : ord u ≠ ord v := fun h => huv.ne (ord.injective h)
    by_cases h : f u = v
    · have h' : f v ≠ u := h ▸ hn u
      simp [arc, huv, huv.symm, h, h']
    · by_cases h' : f v = u
      · simp [arc, huv, huv.symm, h, h']
      · have hlt : ord u < ord v ↔ ¬ ord v < ord u :=
          lt_iff_not_ge.trans (not_congr (le_iff_lt_or_eq.trans (or_iff_left hne.symm)))
        simpa [arc, huv, huv.symm, h, h'] using hlt
  obtain ⟨o, ho⟩ := Orientation.exists_of_arcs arc (fun _ _ h => h.1) xor
  refine ⟨o, fun w => ?_⟩
  rw [o.outdegree_eq_card_arcs]
  exact card_pos.mpr ⟨f w, mem_filter.mpr ⟨mem_univ _, (ho _ _).mpr ⟨hf w, Or.inl rfl⟩⟩⟩

/-- In a complete multipartite graph with an edge, either all edges touch
one center or the graph has an orientation with positive outdegrees. -/
private theorem star_or_positive_orientation (hm : G.IsCompleteMultipartite)
    {a b : V} (hab : G.Adj a b) :
    (∃ x, ∀ u v, u ≠ x → v ≠ x → ¬ G.Adj u v) ∨
      ∃ o : Orientation G, ∀ w, 0 < o.outdegree w := by
  classical
  by_cases ht : ∃ c, G.Adj c a ∧ G.Adj c b
  · right
    obtain ⟨c,hca,hcb⟩ := ht
    let f (x : V) := if x = a then b else if x = b then c else if G.Adj x a then a else b
    have ha := hab.ne
    have hca' := hca.ne
    have hcb' := hcb.ne
    have fa : f a = b := by simp [f]
    have fb : f b = c := by simp [f, ha.symm]
    have fc : f c = a := by simp [f, hca, hca', hcb']
    apply positive_of_successor f
    · intro w
      by_cases hwa : w = a
      · subst w
        simpa only [fa] using hab
      · by_cases hwb : w = b
        · subst w
          simpa only [fb] using hcb.symm
        · rcases multipartite_dominating_pair hm hab w with h | h
          · simp [f, hwa, hwb, h]
          · by_cases h' : G.Adj w a
            · simp [f, hwa, hwb, h']
            · simpa [f, hwa, hwb, h'] using h
    · intro w
      by_cases hwa : w = a
      · subst w
        simpa only [fa,fb] using hca'
      · by_cases hwb : w = b
        · subst w
          simpa only [fb,fc] using ha
        · by_cases h : G.Adj w a
          · have hw : f w = a := by simp [f, hwa, hwb, h]
            simpa only [hw,fa] using Ne.symm hwb
          · have hw : f w = b := by simp [f, hwa, hwb, h]
            have hwc : w ≠ c := fun h' => h (h'.symm ▸ hca)
            simpa only [hw,fb] using Ne.symm hwc
  push Not at ht
  by_cases hx : ∃ c, c ≠ a ∧ ¬ G.Adj c a
  swap
  · left
    push Not at hx
    exact ⟨a, fun u v hu hv h => ht u (hx u hu)
      ((multipartite_dominating_pair hm h b).elim
        (fun hbu => hbu.symm) (fun hbv => False.elim (ht v (hx v hv) hbv.symm)))⟩
  obtain ⟨c,hca,hca'⟩ := hx
  by_cases hy : ∃ d, d ≠ b ∧ ¬ G.Adj d b
  swap
  · left
    push Not at hy
    exact ⟨b, fun u v hu hv h => ht u
      ((multipartite_dominating_pair hm h a).elim
        (fun hau => hau.symm) (fun hav => False.elim (ht v hav.symm (hy v hv)))) (hy u hu)⟩
  right
  obtain ⟨d,hdb,hdb'⟩ := hy
  have hcb : G.Adj c b := (multipartite_dominating_pair hm hab c).resolve_left hca'
  have hda : G.Adj d a := (multipartite_dominating_pair hm hab d).resolve_right hdb'
  have hcd : G.Adj c d := by
    by_contra h
    exact hm.trans _ _ _ (fun hd => h hd.symm) hca' hda
  let f (w : V) := if w = a then b else if w = b then c else if w = c then d
    else if G.Adj w a then a else b
  have fa : f a = b := by simp [f]
  have fb : f b = c := by simp [f, hab.ne.symm]
  have fc : f c = d := by simp [f, hca,hcb.ne]
  have fd : f d = a := by simp [f, hda, hda.ne, hdb, hcd.ne.symm]
  apply positive_of_successor f
  · intro w
    by_cases hwa : w = a
    · subst w
      simpa only [fa] using hab
    · by_cases hwb : w = b
      · subst w
        simpa only [fb] using hcb.symm
      · by_cases hwc : w = c
        · subst w
          simpa only [fc] using hcd
        · by_cases h : G.Adj w a
          · simp [f, hwa,hwb,hwc,h]
          · have h' := (multipartite_dominating_pair hm hab w).resolve_left h
            simpa [f, hwa,hwb,hwc,h] using h'
  · intro w
    by_cases hwa : w = a
    · subst w
      simpa only [fa,fb] using hca
    · by_cases hwb : w = b
      · subst w
        simpa only [fb,fc] using hdb
      · by_cases hwc : w = c
        · subst w
          simpa only [fc,fd] using hca.symm
        · by_cases h : G.Adj w a
          · have hw : f w = a := by simp [f, hwa, hwb, hwc,h]
            simpa only [hw,fa] using Ne.symm hwb
          · have hw : f w = b := by simp [f, hwa,hwb,hwc,h]
            simpa only [hw,fb] using Ne.symm hwc


end D5.S3.Combinatorics.Graph.StarDecompositions

end

section

open Finset

namespace D5.S3.Combinatorics.Graph.StarDecompositions

private theorem starScore_of_ge_conductor {k n : ℕ} (hk : 0 < k) (hn : k*(k-1) ≤ n) :
    StarScore k n := by
  apply (starScore_iff_mod_le_div hk).mpr
  exact (Nat.le_sub_one_of_lt (Nat.mod_lt _ hk)).trans
    ((Nat.le_div_iff_mul_le hk).mpr (by rwa [Nat.mul_comm]))

private theorem three_near_conductor {k : ℕ} (hk : 4 ≤ k) :
    (k-2)*k = k*(k-1)-k ∧ (k-2)*k+(k-2) = k*(k-1)-2 ∧
      (k-1)*k = k*(k-1) := by
  refine ⟨?_, ?_, Nat.mul_comm ..⟩
  · have h := Nat.sub_add_cancel (show 2 ≤ k by omega)
    have h' := Nat.sub_add_cancel (show 1 ≤ k by omega)
    have hmul := congrArg (· * k) h
    have hmul' := congrArg (· * k) h'
    rw [Nat.add_mul] at hmul hmul'
    rw [Nat.mul_comm k (k-1)]
    omega
  · have h := Nat.sub_add_cancel (show 2 ≤ k by omega)
    have h' := Nat.sub_add_cancel (show 1 ≤ k by omega)
    have hmul := congrArg (· * k) h
    have hmul' := congrArg (· * k) h'
    rw [Nat.add_mul] at hmul hmul'
    rw [Nat.mul_comm k (k-1)]
    omega

private theorem starScore_near_conductor {k n : ℕ} (hk : 4 ≤ k)
    (hn : k*(k-1)-k ≤ n) (hgap : n ≠ k*(k-1)-1) :
    StarScore k n := by
  have hk0 : 0 < k := by omega
  by_cases hC : k*(k-1) ≤ n
  · exact starScore_of_ge_conductor hk0 hC
  obtain ⟨h1,h2,h3⟩ := three_near_conductor hk
  have hd : n/k = k-2 := by
    apply le_antisymm
    · apply (Nat.div_le_iff_le_mul_add_pred hk0).mpr
      rw [Nat.mul_comm k (k-2)]
      omega
    · exact (Nat.le_div_iff_mul_le hk0).mpr (h1 ▸ hn)
  apply (starScore_iff_mod_le_div hk0).mpr
  have h := Nat.mod_add_div n k
  rw [hd, Nat.mul_comm k (k-2)] at h
  omega

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The large-part parity argument for a part in the interval from
`k(k-1)-k` through `k(k-1)-2`. -/
theorem starDecomposition_of_largePart_parity {k : ℕ} (hk : 4 ≤ k)
    (hm : G.IsCompleteMultipartite)
    (hsigma : ∀ u v, G.Adj u v → k*k ≤ G.degree u + G.degree v)
    (pivot : V) (hpos : 0 < G.degree pivot)
    (hlo : k*(k-1)-k ≤ (univ.filter fun v => ¬ G.Adj v pivot).card)
    (hhi : (univ.filter fun v => ¬ G.Adj v pivot).card ≤ k*(k-1)-2) :
    Nonempty (StarDecomposition G k) := by
  classical
  let A := univ.filter fun v => ¬ G.Adj v pivot
  let B := ↥((↑A : Set V)ᶜ)
  let H := G.induce (↑A : Set V)ᶜ
  set a := A.card with ha
  set C := k*(k-1) with hCd
  change C-k ≤ a at hlo
  change a ≤ C-2 at hhi
  obtain ⟨_, hind, hcross⟩ := part_properties hm pivot
  have hsize := (part_adjacentDegreeSum_bound pivot hpos hsigma).2
  change k*k ≤ a+2*Fintype.card B-1 at hsize
  have hC : C+k = k*k := by
    rw [show C+k = k*((k-1)+1) by simp [hCd, Nat.mul_add]]
    rw [Nat.sub_add_cancel (show 1 ≤ k by omega)]
  have hC2 : 2 ≤ C := (by decide : 2 ≤ 4*3).trans
    (by rw [hCd]; exact Nat.mul_le_mul hk (by omega))
  have hc : 4 ≤ Fintype.card B := by omega
  have hg : 0 < C-1-a := by omega
  obtain ⟨o, ho⟩ := exists_orientation_avoiding_positive_score (G := H) hm.induce hc hg
  obtain ⟨full, hfullA, hfullB⟩ := exists_orientation_with_part A hind hcross o (fun _ => ∅)
  apply (starDecomposition_iff_orientation (G := G) k).mpr
  refine ⟨full, fun v => ?_⟩
  by_cases hv : v ∈ A
  · have h := hfullA ⟨v,hv⟩
    simp at h
    exact ⟨0,0, by simpa using h⟩
  · let w : B := ⟨v,hv⟩
    have h := hfullB w
    change full.outdegree v = a - (∅ : Finset A).card + o.outdegree w at h
    rw [card_empty, Nat.sub_zero] at h
    rw [h]
    apply starScore_near_conductor hk
    · omega
    · have := ho w
      omega

/-- The exceptional part of size `k(k-1)-1` can still be used whenever the
remaining graph has an edge. -/
theorem starDecomposition_of_largePart_exceptional {k : ℕ} (hk : 4 ≤ k)
    (hm : G.IsCompleteMultipartite)
    (hsigma : ∀ u v, G.Adj u v → k*k ≤ G.degree u + G.degree v)
    (pivot : V)
    (hsize : (univ.filter fun v => ¬ G.Adj v pivot).card = k*(k-1)-1)
    (hEdge : ∃ u v, G.Adj u pivot ∧ G.Adj v pivot ∧ G.Adj u v) :
    Nonempty (StarDecomposition G k) := by
  classical
  let A := univ.filter fun v => ¬ G.Adj v pivot
  let B := ↥((↑A : Set V)ᶜ)
  let H := G.induce (↑A : Set V)ᶜ
  set C := k*(k-1) with hCd
  change A.card = C-1 at hsize
  have hC : C+k = k*k := by
    rw [show C+k = k*((k-1)+1) by simp [hCd, Nat.mul_add]]
    rw [Nat.sub_add_cancel (show 1 ≤ k by omega)]
  have hC2 : 2 ≤ C := (by decide : 2 ≤ 4*3).trans
    (by rw [hCd]; exact Nat.mul_le_mul hk (by omega))
  obtain ⟨hp, hind, hcross⟩ := part_properties hm pivot
  change pivot ∈ A at hp
  have hOut (w : V) : w ∉ A ↔ G.Adj w pivot := by simp [A]
  obtain ⟨u,v,hu,hv,huv⟩ := hEdge
  let u' : B := ⟨u,(hOut _).mpr hu⟩
  let v' : B := ⟨v,(hOut _).mpr hv⟩
  have hH : H.Adj u' v' := huv
  rcases star_or_positive_orientation (G := H) hm.induce hH with ⟨x,hStar⟩ | ⟨o,ho⟩
  swap
  · obtain ⟨full, hA, hB⟩ := exists_orientation_with_part A hind hcross o (fun _ => ∅)
    apply (starDecomposition_iff_orientation (G := G) k).mpr
    refine ⟨full, fun w => ?_⟩
    by_cases hw : w ∈ A
    · have h := hA ⟨w,hw⟩
      simp at h
      exact ⟨0,0,by simpa using h⟩
    · let y : B := ⟨w,hw⟩
      have h := hB y
      change full.outdegree w = A.card - (∅ : Finset A).card + o.outdegree y at h
      rw [card_empty, Nat.sub_zero, hsize] at h
      exact starScore_of_ge_conductor (by omega) (by have := ho y; omega)
  have hLeaves := multipartite_star_of_delete_edgeless (G := H) hm.induce x hStar ⟨u',v',hH⟩
  have hNear : H.neighborFinset x = univ.erase x := by
    ext w
    simp only [H.mem_neighborFinset, mem_erase, mem_univ, and_true]
    exact ⟨fun ha => ha.ne.symm, hLeaves w⟩
  obtain ⟨leaf, hleaf⟩ : ∃ leaf : B, leaf ≠ x := by
    by_cases hu : u' = x
    · exact ⟨v', fun hv => hH.ne (hu.trans hv.symm)⟩
    · exact ⟨u',hu⟩
  have hLeafDegree : G.degree leaf.val ≤ A.card+1 := by
    rw [← G.card_neighborFinset_eq_degree]
    have hsub : G.neighborFinset leaf.val ⊆ insert x.val A := by
      intro w hw
      by_cases hwa : w ∈ A
      · exact mem_insert_of_mem hwa
      · have hAdj : H.Adj leaf ⟨w,hwa⟩ := (G.mem_neighborFinset _ _).mp hw
        have hEq : (⟨w,hwa⟩ : B) = x := by
          by_contra h
          exact hStar _ _ hleaf h hAdj
        exact mem_insert.mpr (Or.inl (congrArg Subtype.val hEq))
    exact (card_le_card hsub).trans (card_insert_le _ _)
  have hPos : 0 < G.degree pivot :=
    (G.degree_pos pivot).mpr (fun h => h u hu.symm)
  have hcount := (part_adjacentDegreeSum_bound pivot hPos hsigma).1
  change Fintype.card B = G.degree pivot at hcount
  have hs := hsigma leaf.val pivot ((hOut _).mp leaf.property)
  have hc : k ≤ Fintype.card B := by omega
  have hMarked : k-1 ≤ (H.neighborFinset x).card := by
    rw [hNear, card_erase_of_mem (mem_univ _), card_univ]
    change k-1 ≤ Fintype.card B-1
    exact Nat.sub_le_sub_right hc 1
  obtain ⟨marked, hmarked, markCard⟩ := exists_subset_card_eq hMarked
  have hmx : x ∉ marked := fun hx => H.loopless.irrefl x
    ((H.mem_neighborFinset _ _).mp (hmarked hx))
  obtain ⟨o, ho⟩ := exists_orientation_with_outNeighbors_exact (G := H) x marked hmarked
  have hxScore : o.outdegree x = k-1 := by
    rw [o.outdegree_eq_card_arcs, ← markCard]
    congr 1
    ext w
    simp [ho]
  have hLeafScore (w : B) (hw : w ≠ x) :
      o.outdegree w = if w ∈ marked then 0 else 1 := by
    rw [o.outdegree_eq_card_arcs]
    have hf : (univ.filter (o.Arc w)) = if w ∈ marked then ∅ else {x} := by
      ext y
      have he : o.Arc w y ↔ y = x ∧ w ∉ marked := by
        constructor
        · intro ha
          have hy : y = x := by
            by_contra hy
            exact hStar _ _ hw hy ha.choose
          subst y
          exact ⟨rfl, fun hm => (o.arc_xor (hLeaves w hw).symm).mp ha ((ho _).mpr hm)⟩
        · rintro ⟨rfl,hm⟩
          exact (o.arc_xor (hLeaves w hw).symm).mpr (fun h => hm ((ho _).mp h))
      by_cases hm : w ∈ marked <;> simp [he,hm]
    rw [hf]
    split <;> simp
  let ap : A := ⟨pivot,hp⟩
  let chosen (v : B) : Finset A := if v ∈ insert x marked then {ap} else ∅
  obtain ⟨full, hA, hB⟩ := exists_orientation_with_part A hind hcross o chosen
  apply (starDecomposition_iff_orientation (G := G) k).mpr
  refine ⟨full, fun w => ?_⟩
  by_cases hw : w ∈ A
  · let aw : A := ⟨w,hw⟩
    change StarScore k (full.outdegree aw.val)
    rw [hA]
    by_cases ha : aw = ap
    · have heq : (univ.filter fun b => aw ∈ chosen b) = insert x marked := by
        ext b
        simp only [mem_filter, mem_univ, true_and, chosen, ha]
        by_cases hb : b ∈ insert x marked
        · rw [ite_eq_left hb]
          simp only [mem_singleton, hb]
        · rw [ite_eq_right hb]
          simp only [notMem_empty, hb]
      rw [heq, card_insert_of_notMem hmx, markCard, Nat.sub_add_cancel (by omega)]
      exact ⟨1,0,by simp⟩
    · have heq : (univ.filter fun b => aw ∈ chosen b) = ∅ := by
        ext b
        simp only [mem_filter, mem_univ, true_and, chosen, notMem_empty]
        by_cases hb : b ∈ insert x marked
        · simp only [ite_eq_left hb, mem_singleton, ha]
        · simp only [ite_eq_right hb, notMem_empty]
      rw [heq, card_empty]
      exact ⟨0,0,by simp⟩
  · let b : B := ⟨w,hw⟩
    change StarScore k (full.outdegree b.val)
    rw [hB]
    by_cases hb : b = x
    · rw [hb, hxScore]
      simp only [chosen, ite_eq_left (mem_insert_self _ _), card_singleton]
      apply starScore_of_ge_conductor (by omega)
      omega
    · rw [hLeafScore b hb]
      by_cases hb' : b ∈ marked
      · have hm' : b ∈ insert x marked := mem_insert_of_mem hb'
        simp only [chosen, ite_eq_left hm', card_singleton, ite_eq_left hb', Nat.add_zero]
        apply starScore_near_conductor hk <;> omega
      · have hm' : b ∉ insert x marked := by simpa [hb] using hb'
        simp only [chosen, ite_eq_right hm', card_empty, Nat.sub_zero, ite_eq_right hb']
        apply starScore_of_ge_conductor (by omega)
        omega


end D5.S3.Combinatorics.Graph.StarDecompositions

end
