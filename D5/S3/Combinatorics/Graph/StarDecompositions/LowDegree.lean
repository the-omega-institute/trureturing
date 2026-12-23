/- GID: D5/S3/Combinatorics/Graph/StarDecompositions/LowDegree
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/StarDecompositions/LowDegree
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Cyclic allocation for complete multipartite graphs with a low-degree vertex. -/

import D5.S3.Combinatorics.Graph.StarDecompositions.Orientations
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.Linarith

/-! Cyclic allocation for complete multipartite graphs with a low-degree vertex. -/

section

open Finset

namespace D5.S3.Combinatorics.Graph.StarDecompositions

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Combine an orientation of the complement of an independent part with
prescribed cross edges. For each outside vertex, `chosen` lists the vertices
of the part which send edges to it. -/
theorem exists_orientation_with_part (A : Finset V)
    (hind : ∀ u v, u ∈ A → v ∈ A → ¬ G.Adj u v)
    (hcross : ∀ u v, u ∈ A → v ∉ A → G.Adj u v)
    (o : Orientation (G.induce (↑A : Set V)ᶜ))
    (chosen : ↥((↑A : Set V)ᶜ) → Finset A) :
    ∃ full : Orientation G,
      (∀ a : A, full.outdegree a = (univ.filter fun b => a ∈ chosen b).card) ∧
      (∀ b : ↥((↑A : Set V)ᶜ), full.outdegree b = A.card - (chosen b).card + o.outdegree b) := by
  classical
  let arc (u v : V) : Prop :=
    if hu : u ∈ A then
      if hv : v ∈ A then False else (⟨u, hu⟩ : A) ∈ chosen ⟨v, hv⟩
    else
      if hv : v ∈ A then (⟨v, hv⟩ : A) ∉ chosen ⟨u, hu⟩
      else o.Arc ⟨u, hu⟩ ⟨v, hv⟩
  have arcAdj (u v : V) (h : arc u v) : G.Adj u v := by
    by_cases hu : u ∈ A <;> by_cases hv : v ∈ A
    · simp [arc, hu, hv] at h
    · exact hcross u v hu hv
    · exact (hcross v u hv hu).symm
    · exact (show o.Arc ⟨u, hu⟩ ⟨v, hv⟩ from by simpa [arc, hu, hv] using h).choose
  have arcXor (u v : V) (h : G.Adj u v) : arc u v ↔ ¬ arc v u := by
    by_cases hu : u ∈ A <;> by_cases hv : v ∈ A
    · exact (hind u v hu hv h).elim
    · simp [arc, hu, hv]
    · simp [arc, hu, hv]
    · simpa [arc, hu, hv] using o.arc_xor (v := ⟨u, hu⟩) (w := ⟨v, hv⟩) h
  obtain ⟨full, hf⟩ := Orientation.exists_of_arcs arc arcAdj arcXor
  refine ⟨full, ?_, ?_⟩
  · intro a
    rw [full.outdegree_eq_card_arcs, ← Fintype.card_subtype, ← Fintype.card_subtype]
    have ha : a.val ∈ A := a.property
    have hmem (v : V) (h : full.Arc a v) : v ∉ A := by
      intro hv
      simpa [arc, ha, hv] using (hf _ _).mp h
    apply Fintype.card_congr
      ({ toFun := fun v => ⟨⟨v.val, hmem v.val v.property⟩, by
           simpa [arc, ha, hmem v.val v.property] using (hf _ _).mp v.property⟩
         invFun := fun b => ⟨b.val.val, (hf _ _).mpr (by
           have hb : b.val.val ∉ A := b.val.property
           simpa [arc, ha, hb] using b.property)⟩
         left_inv := fun _ => rfl
         right_inv := fun _ => rfl } : _ ≃ _)
  · intro b
    rw [full.outdegree_eq_card_arcs, ← Fintype.card_subtype]
    have hb : b.val ∉ A := b.property
    let equiv : {v // full.Arc b v} ≃
        {a : A // a ∉ chosen b} ⊕ {w // o.Arc b w} :=
      { toFun := fun v => if hv : v.val ∈ A then .inl ⟨⟨v.val, hv⟩, by
            simpa [arc, hb, hv] using (hf _ _).mp v.property⟩
          else .inr ⟨⟨v.val, hv⟩, by simpa [arc, hb, hv] using (hf _ _).mp v.property⟩
        invFun := fun v => match v with
          | .inl a => ⟨a.val.val, (hf _ _).mpr (by
              simpa [arc, hb, a.val.property] using a.property)⟩
          | .inr w => ⟨w.val.val, (hf _ _).mpr (by
              have hw : w.val.val ∉ A := w.val.property
              simpa [arc, hb, hw] using w.property)⟩
        left_inv := fun v => by
          by_cases hv : v.val ∈ A <;> simp [hv]
        right_inv := fun v => by
          cases v with
          | inl a => simp [a.val.property]
          | inr w =>
              have hw : w.val.val ∉ A := w.val.property
              simp [hw] }
    rw [Fintype.card_congr equiv, Fintype.card_sum, Fintype.card_subtype,
      Fintype.card_subtype, ← o.outdegree_eq_card_arcs]
    congr 1
    have hc := card_filter_add_card_filter_not (s := (univ : Finset A))
      (p := fun a => a ∈ chosen b)
    rw [filter_mem_eq_inter, univ_inter, card_univ, Fintype.card_coe] at hc
    omega

omit [DecidableEq V] in
/-- The nonneighbors of a pivot form an independent part, and every possible
cross edge is present. -/
theorem part_properties (hmulti : G.IsCompleteMultipartite) (pivot : V) :
    let A := univ.filter fun v => ¬ G.Adj v pivot
    pivot ∈ A ∧
    (∀ u v, u ∈ A → v ∈ A → ¬ G.Adj u v) ∧
    (∀ u v, u ∈ A → v ∉ A → G.Adj u v) := by
  dsimp only
  simp only [mem_filter, mem_univ, true_and, not_not]
  refine ⟨G.loopless.irrefl pivot, ?_, ?_⟩
  · intro u v hu hv
    exact hmulti.trans _ _ _ hu (fun h => hv h.symm)
  · intro u v hu hv
    by_contra h
    exact (hmulti.trans _ _ _ (fun h' => h h'.symm) hu) hv

/-- For a pivot with a neighbor, the degree-sum condition bounds the size of
its part and the size of its complement. -/
theorem part_adjacentDegreeSum_bound {k : ℕ} (pivot : V)
    (hpos : 0 < G.degree pivot)
    (hsigma : ∀ u v, G.Adj u v → k*k ≤ G.degree u + G.degree v) :
    let A := univ.filter fun v => ¬ G.Adj v pivot
    let B := ↥((↑A : Set V)ᶜ)
    Fintype.card B = G.degree pivot ∧ k*k ≤ A.card+2*Fintype.card B-1 := by
  classical
  dsimp only
  let A := univ.filter fun v => ¬ G.Adj v pivot
  let B := ↥((↑A : Set V)ᶜ)
  let a := A.card
  let c := Fintype.card B
  change c = G.degree pivot ∧ k*k ≤ a+2*c-1
  have hb (w : V) : w ∉ A ↔ G.Adj pivot w := by
    simp [A, G.adj_comm]
  have hcdeg : c = G.degree pivot := by
    rw [← G.card_neighborFinset_eq_degree, ← Fintype.card_coe]
    apply Fintype.card_congr
    exact Equiv.subtypeEquivRight fun w => (hb w).trans (G.mem_neighborFinset pivot w).symm
  have hn : Fintype.card V = a+c := by
    have hc' : c = Fintype.card V - Fintype.card A :=
      Fintype.card_subtype_compl (fun v => v ∈ A)
    have hle : Fintype.card A ≤ Fintype.card V := Fintype.card_le_of_injective
      Subtype.val Subtype.val_injective
    rw [Fintype.card_coe] at hc' hle
    change Fintype.card V = A.card + c
    omega
  have hc0 : 0 < c := hcdeg ▸ hpos
  obtain ⟨w⟩ := Fintype.card_pos_iff.mp hc0
  have h := hsigma pivot w.val ((hb _).mp w.property)
  have hdeg := G.degree_lt_card_verts w.val
  exact ⟨hcdeg, by omega⟩


end D5.S3.Combinatorics.Graph.StarDecompositions

end

section

open Finset

namespace D5.S3.Combinatorics.Graph.StarDecompositions

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

private def inside (X : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter fun e => e.toFinset ⊆ X

private theorem inside_insert (X : Finset V) (v : V) (hv : v ∉ X) :
    (inside G (insert v X)).card = (inside G X).card + (X.filter (G.Adj v)).card := by
  classical
  let new := (X.filter (G.Adj v)).image fun w => s(v,w)
  have card_new : new.card = (X.filter (G.Adj v)).card := by
    apply card_image_of_injective
    intro w z h
    rcases Sym2.eq_iff.mp h with h | h
    · exact h.2
    · exact h.2.trans h.1
  have disj : Disjoint (inside G X) new := by
    refine disjoint_left.mpr fun e he hn => ?_
    obtain ⟨w, _, rfl⟩ := mem_image.mp hn
    exact hv ((mem_filter.mp he).2 (by simp [Sym2.toFinset_mk_eq]))
  have heq : inside G (insert v X) = inside G X ∪ new := by
    ext e
    simp only [inside, mem_filter, mem_union, SimpleGraph.mem_edgeFinset, new, mem_image]
    constructor
    · rintro ⟨he, hs⟩
      by_cases hn : v ∈ e
      · obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hn
        have ha := G.mem_edgeSet.mp he
        have hw : w ∈ insert v X := hs (by simp [Sym2.toFinset_mk_eq])
        exact Or.inr ⟨w, ⟨(mem_insert.mp hw).resolve_left ha.ne.symm, ha⟩, rfl⟩
      · exact Or.inl ⟨he, fun w hw => (mem_insert.mp (hs hw)).resolve_left
          (fun h => hn (h ▸ Sym2.mem_toFinset.mp hw))⟩
    · rintro (⟨he, hs⟩ | ⟨w, ⟨hw, hAdj⟩, rfl⟩)
      · exact ⟨he, hs.trans (subset_insert _ _)⟩
      · exact ⟨G.mem_edgeSet.mpr hAdj, by simp [Sym2.toFinset_mk_eq, hw]⟩
  rw [heq, card_union_of_disjoint disj, card_new]

private theorem inside_le_mul_neighbors (hm : G.IsCompleteMultipartite)
    (X : Finset V) (v : V) :
    (inside G X).card ≤ (X.filter (G.Adj v)).card * X.card := by
  classical
  have witness (e : Sym2 V) (he : e ∈ inside G X) :
      ∃ w ∈ X.filter (G.Adj v), ∃ z ∈ X, s(w,z) = e := by
    let w := e.out.1
    let z := e.out.2
    have heq : s(w,z) = e := Sym2.mk_fst_out_snd_out _
    have ha : G.Adj w z := G.mem_edgeSet.mp (heq.symm ▸
      (SimpleGraph.mem_edgeFinset.mp (mem_filter.mp he).1))
    have wX : w ∈ X := (mem_filter.mp he).2 (Sym2.mem_toFinset.mpr (Sym2.out_fst_mem _))
    have zX : z ∈ X := (mem_filter.mp he).2 (Sym2.mem_toFinset.mpr (Sym2.out_snd_mem _))
    by_cases hw : G.Adj v w
    · exact ⟨w, mem_filter.mpr ⟨wX, hw⟩, z, zX, heq⟩
    · have hz : G.Adj v z := by
        by_contra hz
        exact hm.trans _ _ _ (fun h => hw h.symm) hz ha
      exact ⟨z, mem_filter.mpr ⟨zX, hz⟩, w, wX, Sym2.eq_swap.trans heq⟩
  have hsub : inside G X ⊆ ((X.filter (G.Adj v)) ×ˢ X).image
      (fun p => s(p.1,p.2)) := by
    intro e he
    obtain ⟨w, hw, z, hz, heq⟩ := witness e he
    exact mem_image.mpr ⟨(w,z), mem_product.mpr ⟨hw,hz⟩, heq⟩
  exact (card_le_card hsub).trans (by
    rw [← card_product]
    exact card_image_le)

/-- Induced edge density in a complete multipartite graph never exceeds the
density of the whole graph. Cross multiplication includes the empty subset. -/
private theorem induced_edge_density_le (hm : G.IsCompleteMultipartite) (X : Finset V) :
    (G.induce (↑X : Set V)).edgeFinset.card * Fintype.card V ≤
      G.edgeFinset.card * X.card := by
  classical
  have mono (Z : Finset V) :
      (inside G X).card * (X ∪ Z).card ≤
        (inside G (X ∪ Z)).card * X.card := by
    induction Z using Finset.induction_on with
    | empty => simp
    | insert v Z hv ih =>
        rw [union_insert]
        by_cases hv' : v ∈ X ∪ Z
        · rwa [insert_eq_of_mem hv']
        · rw [inside_insert G _ _ hv', card_insert_of_notMem hv']
          have hbound := inside_le_mul_neighbors G hm (X ∪ Z) v
          have hsub : X ⊆ X ∪ Z := subset_union_left
          by_cases hx : X.card = 0
          · simp [card_eq_zero.mp hx, inside]
          · have hy : 0 < (X ∪ Z).card := (Nat.pos_of_ne_zero hx).trans_le (card_le_card hsub)
            exact Nat.le_of_mul_le_mul_right
              (calc
                ((inside G X).card * ((X ∪ Z).card + 1)) * (X ∪ Z).card
                    = ((inside G X).card * (X ∪ Z).card) * ((X ∪ Z).card + 1) := by ring
                _ ≤ ((inside G (X ∪ Z)).card * X.card) * ((X ∪ Z).card + 1) :=
                  Nat.mul_le_mul_right _ ih
                _ = ((inside G (X ∪ Z)).card * ((X ∪ Z).card + 1)) * X.card := by ring
                _ ≤ (((inside G (X ∪ Z)).card + ((X ∪ Z).filter (G.Adj v)).card) *
                      (X ∪ Z).card) * X.card := by
                    apply Nat.mul_le_mul_right
                    rw [Nat.mul_add, Nat.add_mul, Nat.mul_one]
                    exact Nat.add_le_add_left hbound _
                _ = (((inside G (X ∪ Z)).card + ((X ∪ Z).filter (G.Adj v)).card) *
                      X.card) * (X ∪ Z).card := by ring) hy
  rw [← G.card_filter_edgeFinset_toFinset_subset X]
  have hU : X ∪ (univ : Finset V) = univ := eq_univ_of_forall fun v =>
    mem_union_right _ (mem_univ v)
  have hall : inside G univ = G.edgeFinset := by
    simp [inside, filter_true_of_mem]
  have h := mono univ
  rw [hU, hall, card_univ] at h
  exact h


end D5.S3.Combinatorics.Graph.StarDecompositions

end

section

open Finset

namespace D5.S3.Combinatorics.Graph.StarDecompositions

private theorem cyclicScoreBounds {k a c e M : ℕ}
    (hk : 9 ≤ k) (hc : k + 1 ≤ c) (hc' : c < 2 * k)
    (ha : k * k ≤ a + 2 * c - 1) (hM : M ≤ k - 1)
    (he : e ≤ c * M) (hgap : M * k ≤ e + k - 1) :
    let t := ((a - k) / k) * k
    let d := a - t
    let p := (c * d + e) / k
    k ≤ t ∧ k ≤ d ∧ d < 2*k ∧ d + M ≤ p ∧ p ≤ a := by
  dsimp only
  set q := (a - k) / k with hqdef
  set t := q * k with htdef
  set d := a - t with hddef
  set p := (c * d + e) / k
  have hk0 : 0 < k := by omega
  have hquad : 0 ≤ (k : ℤ) * k - 10*k + 9 := by
    nlinarith [mul_nonneg (show 0 ≤ (k : ℤ) - 9 by omega)
      (show 0 ≤ (k : ℤ) - 1 by omega)]
  have ha' : 6*k - 6 ≤ a := by omega
  have ha2 : k+k ≤ a := by omega
  have hq : 1 ≤ q := (Nat.le_div_iff_mul_le hk0).mpr (by omega)
  have ht : k ≤ t := by
    simpa [t] using Nat.mul_le_mul_right k hq
  have splitA := Nat.mod_add_div (a-k) k
  have modA := Nat.mod_lt (a-k) hk0
  rw [Nat.mul_comm k, ← hqdef, ← htdef] at splitA
  have hd : k ≤ d := by omega
  have hd' : d < 2*k := by omega
  have hstep : k*d + k ≤ c*d := by
    have h := Nat.mul_le_mul_right d hc
    rw [Nat.add_mul, one_mul] at h
    omega
  have hlower : d + M ≤ p := (Nat.le_div_iff_mul_le hk0).mpr (by
    rw [Nat.add_mul, Nat.mul_comm d k]
    omega)
  have hupper : p ≤ a := by
    have hb : c*d + e ≤ c*(d+M) := by rw [Nat.mul_add]; omega
    have hb' : c*(d+M) ≤ (2*k-1)*(3*k-2) :=
      Nat.mul_le_mul (by omega) (by omega)
    have hprod : (2*k-1)*(3*k-2) ≤ (6*k-6)*k := by
      zify [show 1 ≤ 2*k by omega, show 2 ≤ 3*k by omega,
        show 6 ≤ 6*k by omega]
      nlinarith
    have haProd := Nat.mul_le_mul_right k ha'
    rw [Nat.mul_comm a k] at haProd
    apply (Nat.div_le_iff_le_mul_add_pred hk0).mpr
    exact (hb.trans (hb'.trans (hprod.trans haProd))).trans (Nat.le_add_right _ _)
  exact ⟨ht, hd, hd', hlower, hupper⟩

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

omit [DecidableEq V] in
set_option maxHeartbeats 800000 in
/-- The cyclic construction applies whenever a part has outside size
between `k+1` and `2k-1`. The pivot can be in any part of that size. -/
theorem starDecomposition_of_lowDegree_cyclic {k : ℕ} (hk : 9 ≤ k)
    (hm : G.IsCompleteMultipartite)
    (hsigma : ∀ u v, G.Adj u v → k*k ≤ G.degree u + G.degree v)
    (pivot : V) (hlo : k + 1 ≤ G.degree pivot) (hhi : G.degree pivot < 2 * k) :
    Nonempty (StarDecomposition G k) := by
  classical
  let A := univ.filter fun v => ¬ G.Adj v pivot
  let B := ↥((↑A : Set V)ᶜ)
  let H := G.induce (↑A : Set V)ᶜ
  let a := A.card
  let c := Fintype.card B
  let e := H.edgeFinset.card
  obtain ⟨_, hind, hcross⟩ := part_properties hm pivot
  have ⟨hcdeg, ha⟩ := part_adjacentDegreeSum_bound pivot (by omega) hsigma
  change c = G.degree pivot at hcdeg
  change k*k ≤ a+2*c-1 at ha
  have hc : k+1 ≤ c := hcdeg ▸ hlo
  have hc' : c < 2*k := hcdeg ▸ hhi
  have hc0 : 0 < c := by omega
  have hk0 : 0 < k := by omega
  have he : e ≤ c*(k-1) := by
    have hd (v : B) : H.degree v ≤ 2*(k-1) := by
      have hh := H.degree_lt_card_verts v
      change H.degree v < c at hh
      omega
    have hs := sum_le_sum (fun v (_ : v ∈ univ) => hd v)
    rw [H.sum_degrees_eq_twice_card_edges, sum_const, card_univ, Nat.nsmul_eq_mul] at hs
    change 2*e ≤ c*(2*(k-1)) at hs
    rw [Nat.mul_left_comm c 2 (k-1)] at hs
    omega
  let M := (e+c-1)/c
  have hceil : e ≤ c*M := by
    have h := Nat.mod_add_div (e+c-1) c
    have hm := Nat.mod_lt (e+c-1) hc0
    change (e+c-1) % c + c*M = e+c-1 at h
    omega
  have hceil' : c*M ≤ e+c-1 := by
    have h := Nat.mod_add_div (e+c-1) c
    change (e+c-1) % c + c*M = e+c-1 at h
    omega
  have hM : M ≤ k-1 := by
    by_contra! h
    have hh := Nat.mul_le_mul_left c (show (k-1)+1 ≤ M by omega)
    rw [Nat.mul_add, Nat.mul_one] at hh
    omega
  have hgap : M*k ≤ e+k-1 := by
    by_cases hz : M=0
    · simp [hz]
    · have hM' : M = (M-1)+1 := (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hz)).symm
      have hcM : c*M = c*(M-1)+c := by
        conv_lhs => rw [hM']
        rw [Nat.mul_add, Nat.mul_one]
      have hkM : M*k = (M-1)*k+k := by
        conv_lhs => rw [hM']
        rw [Nat.add_mul, one_mul]
      have hh := Nat.mul_le_mul_left (M-1) (show k ≤ c by omega)
      rw [Nat.mul_comm (M-1) c] at hh
      omega
  obtain ⟨o, ho⟩ := (exists_orientation_capacity_iff (G := H) (fun _ => M)).mpr (by
    intro X
    have h := induced_edge_density_le H (hm.induce) X
    simp only [sum_const, Nat.nsmul_eq_mul]
    apply Nat.le_of_mul_le_mul_right _ hc0
    calc
      _ ≤ e*X.card := h
      _ ≤ (c*M)*X.card := Nat.mul_le_mul_right _ hceil
      _ = X.card*M*c := by ring)
  have htotal := ((exists_orientation_outdegree_iff (G := H) o.outdegree).mp
    ⟨o, fun _ => rfl⟩).1
  let t := ((a-k)/k)*k
  let d := a-t
  let p := (c*d+e)/k
  let r := (c*d+e)%k
  have pd : p*k+r = c*d+e := by
    unfold p r
    rw [Nat.add_comm, Nat.mul_comm ((c*d+e)/k), Nat.mod_add_div]
  have hr : r < k := Nat.mod_lt _ hk0
  obtain ⟨ht, hd, _, hpl, hpu⟩ := cyclicScoreBounds hk hc hc' ha hM hceil hgap
  change k ≤ t at ht
  change k ≤ d at hd
  change d+M ≤ p at hpl
  change p ≤ a at hpu
  have hp0 : 0 < p := Nat.lt_of_lt_of_le hk0 (hd.trans ((Nat.le_add_right _ _).trans hpl))
  let ord : B ≃ Fin c := Fintype.equivFin B
  let eps (v : B) : ℕ := if (ord v).val < r then 1 else 0
  have epsB (v : B) : eps v ≤ 1 := by dsimp [eps]; split <;> omega
  have epsSum : (∑ v, eps v) = r := by
    rw [show (∑ v, eps v) = (univ.filter fun v : B => (ord v).val < r).card from
      Finset.sum_boole _ _]
    rw [← Fintype.card_subtype]
    let eqv : {v : B // (ord v).val < r} ≃ Fin r :=
      { toFun := fun v => ⟨(ord v.val).val, v.property⟩
        invFun := fun j => ⟨ord.symm ⟨j.val, by omega⟩, by simp⟩
        left_inv := fun v => by simp
        right_inv := fun j => by simp }
    rw [Fintype.card_congr eqv, Fintype.card_fin]
  let width (v : B) := d + o.outdegree v - eps v
  have widthEq (v : B) : width v + eps v = d + o.outdegree v :=
    Nat.sub_add_cancel (by have := epsB v; omega)
  have widthLe (v : B) : width v ≤ p := by
    have := ho v
    have := widthEq v
    omega
  have widthSum : (∑ v, width v) = k*p := by
    have hs := sum_congr (rfl : (univ : Finset B) = univ) (fun v _ => widthEq v)
    rw [sum_add_distrib, sum_add_distrib, epsSum, htotal, sum_const, card_univ,
      Nat.nsmul_eq_mul] at hs
    change (∑ v, width v) + r = c*d+e at hs
    rw [Nat.mul_comm]
    omega
  obtain ⟨rows, hrows, hcols⟩ := exists_cyclic_allocation (q := k) hp0 (fun i => width (ord.symm i))
    (fun i => widthLe _) (by rwa [Equiv.sum_comp])
  have hpu' : p ≤ Fintype.card A := by simpa only [Fintype.card_coe] using hpu
  let centers : Fin p ↪ A :=
    (Fin.castLEEmb hpu').trans (Fintype.equivFin A).symm.toEmbedding
  let chosen (v : B) : Finset A := (rows (ord v)).map centers
  have chosenCard (v : B) : (chosen v).card = width v := by simp [chosen, hrows]
  obtain ⟨full, fullA, fullB⟩ := exists_orientation_with_part A hind hcross o chosen
  apply (starDecomposition_iff_orientation (G := G) k).mpr
  refine ⟨full, fun v => ?_⟩
  by_cases hv : v ∈ A
  · let x : A := ⟨v,hv⟩
    change StarScore k (full.outdegree x.val)
    rw [fullA]
    by_cases hcenter : ∃ j, centers j = x
    · obtain ⟨j, hj⟩ := hcenter
      rw [← hj]
      have hc' : (univ.filter fun v => centers j ∈ chosen v).card = k := by
        rw [← Fintype.card_subtype]
        have heq (v : B) : centers j ∈ chosen v ↔ j ∈ rows (ord v) := by simp [chosen]
        let eqv : {v : B // centers j ∈ chosen v} ≃ {i : Fin c // j ∈ rows i} :=
          ord.subtypeEquiv heq
        rw [Fintype.card_congr eqv, Fintype.card_subtype, hcols]
      rw [hc']
      exact ⟨1, 0, by simp⟩
    · have hempty : (univ.filter fun v => x ∈ chosen v) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro v hv
        obtain ⟨j, _, hj⟩ := mem_map.mp (mem_filter.mp hv).2
        exact hcenter ⟨j, hj⟩
      rw [hempty, card_empty]
      exact ⟨0, 0, by simp⟩
  · let x : B := ⟨v,hv⟩
    change StarScore k (full.outdegree x.val)
    rw [fullB, chosenCard]
    have hta : t ≤ a := by
      dsimp [t]
      exact (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)
    have hwa : width x ≤ a := (widthLe x).trans hpu
    have hEq : a - width x + o.outdegree x = t + eps x := by
      have := widthEq x
      dsimp [d] at this
      omega
    rw [hEq]
    have hdiv : 1 ≤ (a-k)/k := Nat.one_le_iff_ne_zero.mpr fun hz =>
      hk0.not_ge (by simpa only [t, hz, zero_mul] using ht)
    by_cases hz : eps x = 0
    · exact ⟨(a-k)/k, 0, by simp [hz, t]⟩
    · have hOne : eps x = 1 := by have := epsB x; omega
      refine ⟨(a-k)/k-1, 1, ?_⟩
      rw [hOne, one_mul]
      dsimp [t]
      have h := Nat.sub_add_cancel hdiv
      conv_lhs => rw [← h, Nat.add_mul, one_mul]
      omega


end D5.S3.Combinatorics.Graph.StarDecompositions

end
