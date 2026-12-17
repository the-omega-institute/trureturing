/- GID: D5/S3/Combinatorics/Graph/Saturation/CodimensionOneSubcube
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Saturation/CodimensionOneSubcube
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Exact ordinary saturation number for facets of the Boolean hypercube. -/

import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Union
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fin.Tuple.Basic
import D5.S3.Combinatorics.Hamming.InducedSubcubes
import Mathlib.Combinatorics.SimpleGraph.Copy

open Finset
open scoped Sym2 SimpleGraph
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open D5.S3.Combinatorics.Hamming.InducedSubcubes (cube_map_image)

namespace D5.S3.Combinatorics.Graph.Saturation.CodimensionOneSubcube

noncomputable section
open Classical

private abbrev Vertex (d : ℕ) := Fin d → Bool
private abbrev EdgeSet (d : ℕ) := Finset (Finset (Vertex d))

private def cubeEdges (d : ℕ) : EdgeSet d :=
  Finset.univ.biUnion fun u : Vertex d =>
    (Finset.univ.filter fun v : Vertex d =>
      (Finset.univ.filter fun i => u i ≠ v i).card = 1).image fun v => {u,v}

private def IsSaturated {α : Type} [DecidableEq α] (E : Finset α)
    (C : Finset (Finset α)) (F : Finset α) : Prop :=
  F ⊆ E ∧ (∀ c ∈ C, ¬ c ⊆ F) ∧
    ∀ e ∈ E, e ∉ F → ∃ c ∈ C, c ⊆ insert e F

private def HasSaturationNumber {α : Type} [DecidableEq α] (E : Finset α)
    (C : Finset (Finset α)) (r : ℕ) : Prop :=
  (∃ F, IsSaturated E C F ∧ F.card = r) ∧ ∀ F, IsSaturated E C F → r ≤ F.card

private def embeddedCube {m d : ℕ} (f : Vertex m → Vertex d) : EdgeSet d :=
  (cubeEdges m).image fun e => e.image f

private def embeddedCubes (d m : ℕ) : Finset (EdgeSet d) :=
  (Finset.univ.filter fun f : Vertex m → Vertex d =>
    (∀ i j, f i = f j → i = j) ∧ embeddedCube f ⊆ cubeEdges d).image embeddedCube

private theorem saturated_iff_private_obstruction {α : Type} [DecidableEq α]
    {E : Finset α} {C : Finset (Finset α)} {F : Finset α}
    (hCE : ∀ c ∈ C, c ⊆ E) :
    IsSaturated E C F ↔ F ⊆ E ∧
      (∀ c ∈ C, ∃ a ∈ c, a ∈ E \ F) ∧
      (∀ a ∈ E \ F, ∃ c ∈ C, c ∩ (E \ F) = {a}) := by
  constructor
  · intro h
    refine ⟨h.1, ?_, ?_⟩
    · intro c hc
      obtain ⟨a, ha, haf⟩ := not_subset.mp (h.2.1 c hc)
      exact ⟨a, ha, mem_sdiff.mpr ⟨hCE c hc ha, haf⟩⟩
    · intro a ha
      obtain ⟨c, hc, hcF⟩ := h.2.2 a (mem_sdiff.mp ha).1 (mem_sdiff.mp ha).2
      refine ⟨c, hc, eq_singleton_iff_unique_mem.mpr ⟨?_, ?_⟩⟩
      · refine mem_inter.mpr ⟨?_, ha⟩
        by_contra hna
        apply h.2.1 c hc
        intro x hx
        apply (mem_insert.mp (hcF hx)).resolve_left
        intro he
        exact hna (he ▸ hx)
      · intro x hx
        exact (mem_insert.mp (hcF (mem_inter.mp hx).1)).resolve_right
          (mem_sdiff.mp (mem_inter.mp hx).2).2
  · rintro ⟨hFE, hhit, hprivate⟩
    refine ⟨hFE, ?_, ?_⟩
    · intro c hc hsub
      obtain ⟨a, ha, ham⟩ := hhit c hc
      exact (mem_sdiff.mp ham).2 (hsub ha)
    · intro a ha hn
      obtain ⟨c, hc, heq⟩ := hprivate a (mem_sdiff.mpr ⟨ha, hn⟩)
      refine ⟨c, hc, ?_⟩
      intro x hx
      by_cases hxf : x ∈ F
      · exact mem_insert_of_mem hxf
      · have hm : x ∈ c ∩ (E \ F) := mem_inter.mpr ⟨hx, mem_sdiff.mpr ⟨hCE c hc hx, hxf⟩⟩
        rw [heq, mem_singleton] at hm
        rw [hm]
        exact mem_insert_self _ _

/-- A private signed coordinate records the facet hit by just one missing edge. -/
private theorem private_facet_card_bound {ι : Type} [DecidableEq ι] [Fintype ι]
    {α : Type} [DecidableEq α] (missing : Finset α) (direction : α → ι)
    (facet : α → ι × Bool)
    (hprivate : ∀ x ∈ missing, ∀ y ∈ missing,
      direction y ≠ (facet x).1 → (facet y).1 = (facet x).1 →
      (facet y).2 = (facet x).2 → y = x)
    (htransverse : ∀ x ∈ missing, direction x ≠ (facet x).1)
    (hdouble : ∀ x ∈ missing, ∀ y ∈ missing, x ≠ y →
      (facet x).1 = (facet y).1 → ∀ z ∈ missing, z ≠ x → z ≠ y →
      direction z = (facet x).1)
    (hi : 3 ≤ Fintype.card ι) :
    missing.card ≤ Fintype.card ι + 1 := by
  classical
  by_cases hc : missing.card ≤ 4
  · omega
  have eq_if : ∀ x ∈ missing, ∀ y ∈ missing, facet x = facet y → x = y := by
    intro x hx y hy hxy
    exact (hprivate x hx y hy ((congrArg Prod.fst hxy).symm ▸ htransverse y hy)
      (congrArg Prod.fst hxy).symm (congrArg Prod.snd hxy).symm).symm
  have unique_double :
      ∀ a ∈ missing, ∀ b ∈ missing, a ≠ b → (facet a).1 = (facet b).1 →
      ∀ c ∈ missing, ∀ d ∈ missing, c ≠ d → (facet c).1 = (facet d).1 →
      (facet a).1 = (facet c).1 := by
    intro a ha b hb hab habf c hc' d hd hcd hcdf
    have hs : ¬ missing ⊆ {a, b, c, d} := by
      intro h
      have hle := card_le_card h
      have hfour : ({a, b, c, d} : Finset α).card ≤ 4 := by
        calc
          _ ≤ ({b, c, d} : Finset α).card + 1 := card_insert_le _ _
          _ ≤ (({c, d} : Finset α).card + 1) + 1 :=
            Nat.add_le_add_right (card_insert_le _ _) _
          _ ≤ 4 := by have := card_insert_le c ({d} : Finset α); simp at this; omega
      omega
    obtain ⟨z, hz, hn⟩ := not_subset.mp hs
    simp only [mem_insert, mem_singleton, not_or] at hn
    exact (hdouble a ha b hb hab habf z hz hn.1 hn.2.1).symm.trans
      (hdouble c hc' d hd hcd hcdf z hz hn.2.2.1 hn.2.2.2)
  let S := { p : α × α | p.1 ∈ missing ∧ p.2 ∈ missing ∧
    p.1 ≠ p.2 ∧ (facet p.1).1 = (facet p.2).1 }
  by_cases hex : S.Nonempty
  · obtain ⟨⟨a,b⟩, ha, hb, hab, hdir⟩ := hex
    let key (x : α) : Option ι :=
      if (facet x).1 = (facet a).1 ∧ (facet x).2 = false then none
      else some (facet x).1
    have hkey : Set.InjOn key (missing : Set α) := by
      intro x hx y hy h
      change x ∈ missing at hx
      change y ∈ missing at hy
      by_cases hxy : x = y
      · exact hxy
      unfold key at h
      by_cases hx' : (facet x).1 = (facet a).1 ∧ (facet x).2 = false
      · by_cases hy' : (facet y).1 = (facet a).1 ∧ (facet y).2 = false
        · exact eq_if x hx y hy (Prod.ext (hx'.1.trans hy'.1.symm) (hx'.2.trans hy'.2.symm))
        · simp [hx', hy'] at h
      by_cases hy' : (facet y).1 = (facet a).1 ∧ (facet y).2 = false
      · simp [hx', hy'] at h
      · rw [ite_eq_right hx', ite_eq_right hy'] at h
        have hi' := Option.some.inj h
        have he := unique_double x hx y hy hxy hi' a ha b hb hab hdir
        have hsx : (facet x).2 = true := by
          cases hh : (facet x).2
          · exact (hx' ⟨he, hh⟩).elim
          · rfl
        have hsy : (facet y).2 = true := by
          cases hh : (facet y).2
          · exact (hy' ⟨hi'.symm.trans he, hh⟩).elim
          · rfl
        exact eq_if x hx y hy (Prod.ext hi' (hsx.trans hsy.symm))
    have hcard := card_le_univ (missing.image key)
    rw [card_image_of_injOn hkey, Fintype.card_option] at hcard
    exact hcard
  · have hkey : Set.InjOn (fun x => (facet x).1) (missing : Set α) := by
      intro a ha b hb he
      by_contra hn
      exact hex ⟨(a,b), ha, hb, hn, he⟩
    have hcard := card_le_univ (missing.image fun x => (facet x).1)
    rw [card_image_of_injOn hkey] at hcard
    omega

private theorem edge_mem {d : ℕ} {e : Finset (Vertex d)} :
    e ∈ cubeEdges d ↔ ∃ u v : Vertex d, hammingDist u v = 1 ∧ e = {u,v} := by
  constructor
  · intro he
    obtain ⟨u, _, hu⟩ := mem_biUnion.mp he
    obtain ⟨v, hv, rfl⟩ := mem_image.mp hu
    exact ⟨u, v, (mem_filter.mp hv).2, rfl⟩
  · rintro ⟨u, v, h, rfl⟩
    exact mem_biUnion.mpr ⟨u, mem_univ _, mem_image.mpr ⟨v, mem_filter.mpr
      ⟨mem_univ _, h⟩, rfl⟩⟩

private theorem pair_edge_iff {d : ℕ} {u v : Vertex d} :
    ({u,v} : Finset (Vertex d)) ∈ cubeEdges d ↔ hammingDist u v = 1 := by
  constructor
  · intro h
    obtain ⟨x, y, hxy, he⟩ := edge_mem.mp h
    have hne : x ≠ y := by intro heq; simp [heq] at hxy
    have hx : x = u ∨ x = v := by
      have : x ∈ ({u,v} : Finset (Vertex d)) := he.symm ▸ (by simp)
      simpa using this
    have hy : y = u ∨ y = v := by
      have : y ∈ ({u,v} : Finset (Vertex d)) := he.symm ▸ (by simp)
      simpa using this
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hne rfl).elim
    · exact hxy
    · rwa [hammingDist_comm]
    · exact (hne rfl).elim
  · intro h
    exact edge_mem.mpr ⟨u,v,h,rfl⟩

private def facetEdges {d : ℕ} (i : Fin d) (b : Bool) : EdgeSet d :=
  (cubeEdges d).filter fun e => ∀ v ∈ e, v i = b

private def insertBit {m : ℕ} (i : Fin (m + 1)) (b : Bool) (u : Vertex m) : Vertex (m + 1) :=
  Fin.insertNth i b u

private theorem hamming_insertBit {m : ℕ} (i : Fin (m+1)) (b : Bool) (u v : Vertex m) :
    hammingDist (insertBit i b u) (insertBit i b v) = hammingDist u v := by
  unfold hammingDist
  have h : (univ.filter fun j => insertBit i b u j ≠ insertBit i b v j) =
      (univ.filter fun j => u j ≠ v j).image i.succAbove := by
    ext j
    rcases Fin.eq_self_or_eq_succAbove i j with rfl | ⟨k,rfl⟩
    · rw [mem_filter, mem_image]
      constructor
      · intro h
        exact (h.2 (by simp [insertBit])).elim
      · rintro ⟨k, _, hk⟩
        exact (Fin.succAbove_ne j k hk).elim
    · rw [mem_filter, mem_image]
      simp only [mem_univ, true_and, insertBit, Fin.insertNth_apply_succAbove]
      constructor
      · intro h
        exact ⟨k, mem_filter.mpr ⟨mem_univ _, h⟩, rfl⟩
      · rintro ⟨j, hj, he⟩
        obtain rfl := Fin.succAbove_right_injective he
        exact (mem_filter.mp hj).2
  rw [h, card_image_of_injective _ Fin.succAbove_right_injective]

private theorem insertBit_copy_eq_facet {m : ℕ} (i : Fin (m+1)) (b : Bool) :
    embeddedCube (insertBit i b) = facetEdges i b := by
  ext e
  constructor
  · intro h
    obtain ⟨p, hp, rfl⟩ := mem_image.mp h
    obtain ⟨u,v,huv,rfl⟩ := edge_mem.mp hp
    simp only [image_insert, image_singleton, facetEdges, mem_filter]
    refine ⟨pair_edge_iff.mpr (by rwa [hamming_insertBit]), ?_⟩
    intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl <;> simp [insertBit]
  · intro h
    obtain ⟨he, hbit⟩ := mem_filter.mp h
    obtain ⟨u,v,huv,rfl⟩ := edge_mem.mp he
    let x : Vertex m := u ∘ i.succAbove
    let y : Vertex m := v ∘ i.succAbove
    have hx : u = insertBit i b x := (Fin.eq_insertNth_iff).2 ⟨hbit _ (by simp), rfl⟩
    have hy : v = insertBit i b y := (Fin.eq_insertNth_iff).2 ⟨hbit _ (by simp), rfl⟩
    have hxy := huv
    rw [hx, hy, hamming_insertBit] at hxy
    exact mem_image.mpr ⟨{x,y}, pair_edge_iff.mpr hxy, by simp [← hx, ← hy]⟩

private theorem insertBit_injective {m : ℕ} (i : Fin (m+1)) (b : Bool) :
    Function.Injective (insertBit i b) := by
  intro x y h
  funext j
  have hj := congrFun h (i.succAbove j)
  simpa [insertBit] using hj

private theorem copy_eq_of_range {m d : ℕ} (f g : Vertex m → Vertex d)
    (hf : embeddedCube f ⊆ cubeEdges d)
    (hfi : Function.Injective f) (hgi : Function.Injective g)
    (h : Set.range f = Set.range g)
    (hgd : ∀ u v : Vertex m, hammingDist (g u) (g v) = hammingDist u v) :
    embeddedCube f = embeddedCube g := by
  have hs : embeddedCube f ⊆ embeddedCube g := by
    intro a ha
    obtain ⟨e, he, rfl⟩ := mem_image.mp ha
    obtain ⟨u, v, huv, rfl⟩ := edge_mem.mp he
    have h1 : f u ∈ Set.range g := h ▸ Set.mem_range_self u
    have h2 : f v ∈ Set.range g := h ▸ Set.mem_range_self v
    obtain ⟨x, hx⟩ := h1
    obtain ⟨y, hy⟩ := h2
    have hxy : hammingDist x y = 1 := by
      rw [← hgd, hx, hy]
      apply pair_edge_iff.mp
      exact hf (mem_image.mpr ⟨{u,v}, pair_edge_iff.mpr huv, by simp⟩)
    exact mem_image.mpr ⟨{x,y}, pair_edge_iff.mpr hxy, by simp [hx, hy]⟩
  apply eq_of_subset_of_card_le hs
  have cardinal (a : Vertex m → Vertex d) (ha : Function.Injective a) :
      (embeddedCube a).card = (cubeEdges m).card := by
    apply card_image_of_injOn
    intro x _ y _ hxy
    change x.image a = y.image a at hxy
    ext u
    have hm (s : Finset (Vertex m)) : a u ∈ s.image a ↔ u ∈ s := by
      rw [mem_image]
      exact ⟨fun ⟨v, hv, hvu⟩ => ha hvu ▸ hv, fun hu => ⟨u, hu, rfl⟩⟩
    rw [← hm x, ← hm y, hxy]
  rw [cardinal f hfi, cardinal g hgi]

private theorem codimension_one_copies {m : ℕ} (c : EdgeSet (m + 1)) :
    c ∈ embeddedCubes (m + 1) m ↔ ∃ i : Fin (m + 1), ∃ b : Bool, c = facetEdges i b := by
  constructor
  · intro hc
    obtain ⟨f, hf, rfl⟩ := mem_image.mp hc
    obtain ⟨hfi, hfe⟩ := (mem_filter.mp hf).2
    have he u v (huv : hammingDist u v = 1) : hammingDist (f u) (f v) = 1 :=
      pair_edge_iff.mp (hfe (mem_image.mpr ⟨{u,v}, pair_edge_iff.mpr huv, by simp⟩))
    obtain ⟨D, hD⟩ := cube_map_image f hfi he
    obtain ⟨i, hi, hu⟩ := Fintype.existsUnique_notMem_image_of_injective_of_card_eq_add_one
      D D.injective (by simp)
    have range_iff (j : Fin (m + 1)) : j ∉ Set.range D ↔ j = i := by
      have hJ : j ∉ Set.range D ↔ j ∉ univ.image D := by simp
      rw [hJ]
      exact ⟨fun h => hu j h, fun hj => hj ▸ hi⟩
    let b := f (fun _ => false) i
    have hr : Set.range f = Set.range (insertBit i b) := by
      ext w
      rw [hD]
      constructor
      · intro hw
        refine ⟨w ∘ i.succAbove, ?_⟩
        exact (Fin.eq_insertNth_iff.mpr ⟨hw i ((range_iff i).2 rfl), rfl⟩).symm
      · rintro ⟨u,rfl⟩ j hj
        rw [(range_iff j).1 hj]
        simp [insertBit, b]
    refine ⟨i,b,?_⟩
    rw [← insertBit_copy_eq_facet]
    exact copy_eq_of_range f (insertBit i b) hfe hfi (insertBit_injective i b) hr
      (hamming_insertBit i b)
  · rintro ⟨i,b,rfl⟩
    rw [← insertBit_copy_eq_facet]
    refine mem_image.mpr ⟨insertBit i b, mem_filter.mpr ⟨mem_univ _, ?_⟩, rfl⟩
    refine ⟨fun _ _ h => insertBit_injective i b h, ?_⟩
    rw [insertBit_copy_eq_facet]
    exact filter_subset _ _

private theorem edge_direction {n : ℕ} {u v : Vertex n} (h : hammingDist u v = 1) :
    ∃ i : Fin n, ∀ j, u j ≠ v j ↔ j = i := by
  change (univ.filter fun i => u i ≠ v i).card = 1 at h
  obtain ⟨i, hi⟩ := card_eq_one.mp h
  exact ⟨i, fun j => by simpa only [mem_filter, mem_univ, true_and, mem_singleton]
    using ((Finset.ext_iff.mp hi) j)⟩

private theorem facet_pair {n : ℕ} {u v : Vertex n} {i : Fin n} {b : Bool}
    (h : hammingDist u v = 1) :
    ({u,v} : Finset (Vertex n)) ∈ facetEdges i b ↔ u i = b ∧ v i = b := by
  constructor
  · intro he
    exact ⟨(mem_filter.mp he).2 _ (by simp), (mem_filter.mp he).2 _ (by simp)⟩
  · rintro ⟨hu,hv⟩
    refine mem_filter.mpr ⟨pair_edge_iff.mpr h, ?_⟩
    intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl <;> assumption

private theorem missing_edges_bound {m : ℕ} (hm : 2 ≤ m) {F : EdgeSet (m + 1)}
    (hF : IsSaturated (cubeEdges (m+1)) (embeddedCubes (m+1) m) F) :
    ((cubeEdges (m+1)) \ F).card ≤ m + 2 := by
  classical
  let M := (cubeEdges (m+1)) \ F
  let I := ↥M
  have hCE c (hc : c ∈ embeddedCubes (m+1) m) : c ⊆ cubeEdges (m+1) := by
    obtain ⟨f, hf, rfl⟩ := mem_image.mp hc
    exact (mem_filter.mp hf).2.2
  have hp := (saturated_iff_private_obstruction hCE).mp hF
  have endpoints (e : I) : ∃ u v : Vertex (m+1), hammingDist u v = 1 ∧ e.val = {u,v} :=
    edge_mem.mp ((mem_sdiff.mp e.property).1)
  choose u v huv he using endpoints
  choose dir hdir using fun e : I => edge_direction (huv e)
  have witness (e : I) : ∃ a : Fin (m+1) × Bool, facetEdges a.1 a.2 ∩ M = {e.val} := by
    obtain ⟨c, hc, hr⟩ := hp.2.2 e.val e.property
    obtain ⟨i,b,rfl⟩ := (codimension_one_copies c).mp hc
    exact ⟨(i,b),hr⟩
  choose facet hfacet using witness
  have hf (x y : I) :
      y.val ∈ facetEdges (facet x).1 (facet x).2 ↔ y = x := by
    have h := (Finset.ext_iff.mp (hfacet x)) y.val
    simp only [mem_inter, y.property, and_true, mem_singleton] at h
    exact h.trans ⟨Subtype.ext, fun hy => congrArg Subtype.val hy⟩
  have ht (x : I) : dir x ≠ (facet x).1 := by
    have hb := (hf x x).mpr rfl
    rw [he x, facet_pair (huv x)] at hb
    intro hh
    exact ((hdir x _).mpr hh.symm) (hb.1.trans hb.2.symm)
  have both (x y : I) (hxy : x ≠ y) (hco : (facet x).1 = (facet y).1) :
      (facet x).2 ≠ (facet y).2 := by
    intro hb
    have hy := (hf y y).mpr rfl
    rw [← hco, ← hb] at hy
    exact hxy ((hf x y).mp hy).symm
  have bound := private_facet_card_bound (univ : Finset I) dir facet
    (fun x _ y _ hne hco hbit => by
      have hy := (hf y y).mpr rfl
      rw [hco, hbit] at hy
      exact (hf x y).mp hy)
    (fun x _ => ht x)
    (fun x _ y _ hxy hco z _ hzx hzy => by
      by_contra hne
      have hsame : u z (facet x).1 = v z (facet x).1 :=
        not_ne_iff.mp (fun h => hne ((hdir z _).mp h).symm)
      cases hx : (facet x).2 <;> cases hy : (facet y).2 <;>
        have hn := both x y hxy hco
      · exact hn (hx.trans hy.symm)
      · cases hb : u z (facet x).1
        · apply hzx
          apply (hf x z).mp
          rw [he z, facet_pair (huv z), hx]
          exact ⟨hb,hsame.symm.trans hb⟩
        · apply hzy
          apply (hf y z).mp
          rw [he z, facet_pair (huv z), hy, ← hco]
          exact ⟨hb,hsame.symm.trans hb⟩
      · cases hb : u z (facet x).1
        · apply hzy
          apply (hf y z).mp
          rw [he z, facet_pair (huv z), hy, ← hco]
          exact ⟨hb,hsame.symm.trans hb⟩
        · apply hzx
          apply (hf x z).mp
          rw [he z, facet_pair (huv z), hx]
          exact ⟨hb,hsame.symm.trans hb⟩
      · exact hn (hx.trans hy.symm))
    (by simp; omega)
  simpa [I, M, Nat.add_assoc] using bound

private def axisWord {n : ℕ} (i : Fin n) : Vertex n := fun j => decide (j = i)

private theorem update_pair_dist {n : ℕ} (u : Vertex n) (i : Fin n) :
    hammingDist u (Function.update u i (!u i)) = 1 := by
  change (univ.filter fun j => u j ≠ Function.update u i (!u i) j).card = 1
  have h : (univ.filter fun j => u j ≠ Function.update u i (!u i) j) = {i} := by
    ext j
    by_cases hj : j = i
    · subst j
      cases hi : u i <;> simp [hi]
    · simp [hj]
  rw [h, card_singleton]

private def parallel {m : ℕ} (j : Fin m) : Finset (Vertex (m+1)) :=
  let u := axisWord j.succ
  {u, Function.update u 0 (!u 0)}

private def crossing {m : ℕ} (i : Fin (m+1)) (b : Bool) : Finset (Vertex (m+1)) :=
  let u := fun j : Fin (m+1) => if j = 0 then b else false
  {u, Function.update u i (!u i)}

private theorem parallel_mem {m : ℕ} (j : Fin m) : parallel j ∈ cubeEdges (m+1) :=
  pair_edge_iff.mpr (update_pair_dist _ _)

private theorem crossing_mem {m : ℕ} (i : Fin (m+1)) (b : Bool) :
    crossing i b ∈ cubeEdges (m+1) := pair_edge_iff.mpr (update_pair_dist _ _)

private theorem parallel_facet {m : ℕ} (j : Fin m) (i : Fin (m+1)) (b : Bool) :
    parallel j ∈ facetEdges i b ↔ i ≠ 0 ∧ decide (i = j.succ) = b := by
  rw [parallel, facet_pair (update_pair_dist _ _)]
  by_cases hi : i = 0
  · subst i
    simp [axisWord, Fin.succ_ne_zero, Ne.symm]
  · simp [axisWord, hi]

private theorem crossing_facet {m : ℕ} (i j : Fin (m+1)) (b c : Bool) :
    crossing i b ∈ facetEdges j c ↔ j ≠ i ∧ (if j = 0 then b else false) = c := by
  rw [crossing, facet_pair (update_pair_dist _ _)]
  by_cases hj : j = i
  · subst j
    cases hi : (if i = 0 then b else false) <;> cases c <;> simp
  · simp [hj]


private def deletedEdge {m : ℕ} (hm : 2 ≤ m) : Bool ⊕ Fin m → Finset (Vertex (m+1))
  | .inl b => crossing (Fin.succ ⟨0, by omega⟩) b
  | .inr j => parallel j

private def privateFacet {m : ℕ} : Bool ⊕ Fin m → Fin (m+1) × Bool
  | .inl b => (0,b)
  | .inr j => (j.succ,true)

private theorem deletedEdge_mem {m : ℕ} (hm : 2 ≤ m) (a : Bool ⊕ Fin m) :
    deletedEdge hm a ∈ cubeEdges (m+1) := by
  cases a
  · exact crossing_mem _ _
  · exact parallel_mem _

private theorem deletedEdge_private {m : ℕ} (hm : 2 ≤ m) (a b : Bool ⊕ Fin m) :
    deletedEdge hm b ∈ facetEdges (privateFacet a).1 (privateFacet a).2 ↔ b = a := by
  cases a with
  | inl c =>
    cases b with
    | inl d => simp [deletedEdge, privateFacet, crossing_facet, Ne.symm]
    | inr j => simp [deletedEdge, privateFacet, parallel_facet]
  | inr j =>
    cases b with
    | inl d => simp [deletedEdge, privateFacet, crossing_facet]
    | inr k => simp [deletedEdge, privateFacet, parallel_facet, eq_comm]

private theorem deletedEdge_inj {m : ℕ} (hm : 2 ≤ m) :
    Function.Injective (deletedEdge hm) := by
  intro a b hab
  have ha := (deletedEdge_private hm b b).mpr rfl
  rw [← hab] at ha
  exact (deletedEdge_private hm b a).mp ha

private theorem facet_hit {m : ℕ} (hm : 2 ≤ m) (i : Fin (m+1)) (b : Bool) :
    ∃ a : Bool ⊕ Fin m, deletedEdge hm a ∈ facetEdges i b := by
  refine Fin.cases ?_ ?_ i
  · exact ⟨.inl b, (deletedEdge_private hm (.inl b) (.inl b)).mpr rfl⟩
  · intro j
    cases b
    · obtain ⟨k, hk, _⟩ := Fin.exists_ne_and_ne_of_two_lt j.succ 0 (by omega)
      obtain ⟨k, rfl⟩ := Fin.eq_succ_of_ne_zero (show k ≠ 0 by assumption)
      refine ⟨.inr k, (parallel_facet k j.succ false).mpr ⟨Fin.succ_ne_zero _, ?_⟩⟩
      simpa using Ne.symm hk
    · exact ⟨.inr j, (deletedEdge_private hm (.inr j) (.inr j)).mpr rfl⟩

private theorem facet_saturation_exact {m : ℕ} (hm : 2 ≤ m) :
    HasSaturationNumber (cubeEdges (m+1)) (embeddedCubes (m+1) m) ((cubeEdges (m+1)).card - (m+2)) := by
  classical
  let T := (univ : Finset (Bool ⊕ Fin m)).image (deletedEdge hm)
  let E := cubeEdges (m+1)
  let F := E \ T
  have hTE : T ⊆ E := by
    intro e he
    obtain ⟨a,_,rfl⟩ := mem_image.mp he
    exact deletedEdge_mem hm a
  have hEF : E \ F = T := by
    rw [show F = E \ T by rfl, sdiff_sdiff_right_self]
    exact inter_eq_right.mpr hTE
  have hTC : T.card = m+2 := by
    simp [T, card_image_of_injective _ (deletedEdge_inj hm), Fintype.card_sum, Nat.add_comm]
  have hCE c (hc : c ∈ embeddedCubes (m+1) m) : c ⊆ E := by
    obtain ⟨i,b,rfl⟩ := (codimension_one_copies c).mp hc
    exact filter_subset _ _
  refine ⟨⟨F, (saturated_iff_private_obstruction hCE).mpr ⟨sdiff_subset, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro c hc
    obtain ⟨i,b,rfl⟩ := (codimension_one_copies c).mp hc
    obtain ⟨a,ha⟩ := facet_hit hm i b
    exact ⟨deletedEdge hm a, ha, hEF.symm ▸ mem_image.mpr ⟨a,mem_univ _,rfl⟩⟩
  · intro f hf
    rw [hEF] at hf ⊢
    obtain ⟨a,_,rfl⟩ := mem_image.mp hf
    let i := (privateFacet a).1
    let b := (privateFacet a).2
    refine ⟨facetEdges i b, (codimension_one_copies _).mpr ⟨i,b,rfl⟩, ?_⟩
    ext e
    simp only [mem_inter, mem_singleton]
    constructor
    · rintro ⟨he,ht⟩
      obtain ⟨x,_,rfl⟩ := mem_image.mp ht
      exact congrArg (deletedEdge hm) ((deletedEdge_private hm a x).mp he)
    · rintro rfl
      exact ⟨(deletedEdge_private hm a a).mpr rfl, mem_image.mpr ⟨a,mem_univ _,rfl⟩⟩
  · rw [show F = E \ T by rfl, card_sdiff_of_subset hTE, hTC]
  · intro H hH
    have h := missing_edges_bound hm hH
    rw [card_sdiff_of_subset hH.1] at h
    omega

private theorem sym2_toFinset_injective {α : Type*} [DecidableEq α] :
    Function.Injective (Sym2.toFinset : Sym2 α → Finset α) := by
  intro a b h
  induction a using Sym2.inductionOn with
  | _ x y =>
    induction b using Sym2.inductionOn with
    | _ u v =>
      rw [Sym2.toFinset_mk_eq, Sym2.toFinset_mk_eq] at h
      have memx : x ∈ ({u,v} : Finset α) := h ▸ (by simp)
      have memy : y ∈ ({u,v} : Finset α) := h ▸ (by simp)
      have memu : u ∈ ({x,y} : Finset α) := h.symm ▸ (by simp)
      have memv : v ∈ ({x,y} : Finset α) := h.symm ▸ (by simp)
      simp only [mem_insert, mem_singleton] at memx memy memu memv
      rcases memx with rfl | rfl <;> rcases memy with rfl | rfl
      · rcases memv with rfl | rfl <;> rfl
      · rfl
      · exact Sym2.eq_swap
      · rcases memu with rfl | rfl <;> rfl

private theorem cube_edges_card (d : ℕ) : (cubeEdges d).card = d * 2 ^ (d - 1) := by
  classical
  let G := D5.S3.Combinatorics.Graph.Hypercube.hypercube d
  have h : G.edgeFinset.image Sym2.toFinset = cubeEdges d := by
    ext e
    constructor
    · intro he
      obtain ⟨p, hp, rfl⟩ := mem_image.mp he
      induction p using Sym2.inductionOn with
      | _ u v =>
        rw [Sym2.toFinset_mk_eq]
        exact pair_edge_iff.mpr (SimpleGraph.mem_edgeFinset.mp hp)
    · intro he
      obtain ⟨u,v,huv,rfl⟩ := edge_mem.mp he
      exact mem_image.mpr ⟨s(u,v), SimpleGraph.mem_edgeFinset.mpr huv, Sym2.toFinset_mk_eq⟩
  rw [← h, card_image_of_injective _ sym2_toFinset_injective]
  exact D5.S3.Combinatorics.Graph.Hypercube.hypercube_edge_count d

private theorem facet_saturation_formula (d : ℕ) (hd : 3 ≤ d) :
    HasSaturationNumber (cubeEdges d) (embeddedCubes d (d - 1)) (d * 2 ^ (d - 1) - (d + 1)) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
  have h := facet_saturation_exact (m := m) (by omega)
  rw [cube_edges_card] at h
  simpa [Nat.succ_eq_add_one, Nat.add_assoc] using h

private def view {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    Finset (Finset V) :=
  G.edgeFinset.image Sym2.toFinset

private theorem pair_view {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    {u v : V} : {u,v} ∈ view G ↔ G.Adj u v := by
  constructor
  · intro h
    obtain ⟨e, he, hpair⟩ := mem_image.mp h
    induction e using Sym2.inductionOn with
    | _ x y =>
      have hxy := SimpleGraph.mem_edgeFinset.mp he
      rw [Sym2.toFinset_mk_eq] at hpair
      have hu : u ∈ ({x,y} : Finset V) := hpair.symm ▸ (by simp)
      have hv : v ∈ ({x,y} : Finset V) := hpair.symm ▸ (by simp)
      have huv : u ≠ v := by
        intro e
        subst v
        have hx : x ∈ ({u,u} : Finset V) := hpair ▸ (by simp)
        have hy : y ∈ ({u,u} : Finset V) := hpair ▸ (by simp)
        simp at hx hy
        exact hxy.ne (hx.trans hy.symm)
      simp only [mem_insert, mem_singleton] at hu hv
      rcases hu with hu | hu <;> rcases hv with hv | hv
      · exact (huv (hu.trans hv.symm)).elim
      · exact hu.symm ▸ hv.symm ▸ hxy
      · exact hu.symm ▸ hv.symm ▸ hxy.symm
      · exact (huv (hu.trans hv.symm)).elim
  · intro h
    exact mem_image.mpr ⟨s(u,v), SimpleGraph.mem_edgeFinset.mpr h, Sym2.toFinset_mk_eq⟩

private theorem view_pair {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {e : Finset V} (he : e ∈ view G) : ∃ u v, G.Adj u v ∧ e = {u,v} := by
  obtain ⟨p, hp, rfl⟩ := mem_image.mp he
  induction p using Sym2.inductionOn with
  | _ u v => exact ⟨u, v, SimpleGraph.mem_edgeFinset.mp hp, Sym2.toFinset_mk_eq⟩

private theorem view_le {V : Type} [Fintype V] [DecidableEq V] {G H : SimpleGraph V} :
    view G ⊆ view H ↔ G ≤ H := by
  constructor
  · intro h u v huv
    exact (pair_view H).mp (h ((pair_view G).mpr huv))
  · intro h e he
    obtain ⟨u,v,huv,rfl⟩ := view_pair he
    exact (pair_view H).mpr (h huv)

private theorem view_cube (d : ℕ) : view (hypercube d) = cubeEdges d := by
  ext e
  constructor
  · intro he
    obtain ⟨u,v,huv,rfl⟩ := view_pair he
    exact edge_mem.mpr ⟨u,v,huv,rfl⟩
  · intro he
    obtain ⟨u,v,huv,rfl⟩ := edge_mem.mp he
    exact (pair_view _).mpr huv

private def restrictedGraph {V : Type} [Fintype V] [DecidableEq V] (F : Finset (Finset V)) :
    SimpleGraph V where
  Adj u v := u ≠ v ∧ ({u,v} : Finset V) ∈ F
  symm := ⟨fun u v h => ⟨h.1.symm, by rw [pair_comm]; exact h.2⟩⟩
  loopless := ⟨fun u h => h.1 rfl⟩

private theorem view_restricted {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {F : Finset (Finset V)} (hF : F ⊆ view G) : view (restrictedGraph F) = F := by
  ext e
  constructor
  · intro he
    obtain ⟨u,v,huv,rfl⟩ := view_pair he
    exact huv.2
  · intro he
    obtain ⟨u,v,huv,rfl⟩ := view_pair (hF he)
    exact (pair_view _).mpr ⟨huv.ne, he⟩

private theorem graph_copy_iff {d m : ℕ} (G : SimpleGraph (Vertex d)) (hG : G ≤ hypercube d) :
    hypercube m ⊑ G ↔ ∃ c ∈ embeddedCubes d m, c ⊆ view G := by
  constructor
  · rintro ⟨f⟩
    have hi : Function.Injective f := f.injective
    have sub : embeddedCube f ⊆ view G := by
      intro e he
      obtain ⟨p, hp, rfl⟩ := mem_image.mp he
      obtain ⟨u,v,huv,rfl⟩ := edge_mem.mp hp
      simpa using (pair_view G).mpr (f.toHom.map_adj huv)
    refine ⟨embeddedCube f, ?_, sub⟩
    exact mem_image.mpr ⟨f, mem_filter.mpr ⟨mem_univ _, hi,
      view_cube d ▸ sub.trans (view_le.mpr hG)⟩, rfl⟩
  · rintro ⟨c,hc,hsub⟩
    obtain ⟨f,hf,rfl⟩ := mem_image.mp hc
    refine ⟨⟨⟨f, ?_⟩, (mem_filter.mp hf).2.1⟩⟩
    intro u v huv
    apply (pair_view G).mp
    exact hsub (mem_image.mpr ⟨{u,v}, edge_mem.mpr ⟨u,v,huv,rfl⟩, by simp⟩)

private theorem sat_maximal {d m : ℕ} (G : SimpleGraph (Vertex d)) :
    IsSaturated (cubeEdges d) (embeddedCubes d m) (view G) ↔
      Maximal (fun H : SimpleGraph (Vertex d) => H ≤ hypercube d ∧ (hypercube m).Free H) G := by
  constructor
  · intro h
    have hG := view_le.mp (view_cube d ▸ h.1)
    have hfree : (hypercube m).Free G := by
      intro hc
      obtain ⟨c,hc,hsub⟩ := (graph_copy_iff G hG).mp hc
      exact h.2.1 c hc hsub
    refine ⟨⟨hG,hfree⟩, ?_⟩
    intro H hH hle
    apply view_le.mp
    intro e he
    by_contra hn
    have hhost : e ∈ cubeEdges d := view_cube d ▸ view_le.mpr hH.1 he
    obtain ⟨c,hc,hsub⟩ := h.2.2 e hhost hn
    apply hH.2
    exact (graph_copy_iff H hH.1).mpr ⟨c,hc,hsub.trans (insert_subset he (view_le.mpr hle))⟩
  · intro h
    have hG : G ≤ hypercube d := h.prop.1
    have hfree : (hypercube m).Free G := h.prop.2
    refine ⟨view_cube d ▸ view_le.mpr hG, ?_, ?_⟩
    · exact fun c hc hsub => hfree ((graph_copy_iff G hG).mpr ⟨c,hc,hsub⟩)
    · intro e he hn
      let F := insert e (view G)
      have hf : F ⊆ view (hypercube d) :=
        insert_subset (view_cube d ▸ he) (view_le.mpr hG)
      let H := restrictedGraph F
      have hv : view H = F := view_restricted hf
      have hH : H ≤ hypercube d := view_le.mp (hv ▸ hf)
      have hs : G ≤ H := view_le.mp (hv ▸ subset_insert _ _)
      have hc : hypercube m ⊑ H := by
        by_contra hno
        have hm := h.2 ⟨hH, hno⟩ hs
        exact hn (view_le.mpr hm (hv ▸ mem_insert_self e (view G)))
      have hh := (graph_copy_iff H hH).mp hc
      rwa [hv] at hh

private theorem view_card {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    (view G).card = G.edgeFinset.card :=
  card_image_of_injective _ sym2_toFinset_injective

/-- The least number of edges in a spanning subgraph of Q_d maximal subject to
containing no ordinary copy of Q_(d-1). -/
theorem codimension_one_saturation (d : ℕ) (hd : 3 ≤ d) :
    IsLeast
      {n : ℕ | ∃ G : SimpleGraph (Vertex d),
        Maximal (fun H : SimpleGraph (Vertex d) =>
          H ≤ hypercube d ∧ (hypercube (d - 1)).Free H) G ∧ G.edgeFinset.card = n}
      (d * 2 ^ (d - 1) - (d + 1)) := by
  obtain ⟨⟨F, hF, hcount⟩, hmin⟩ := facet_saturation_formula d hd
  have hv : view (restrictedGraph F) = F := view_restricted (view_cube d ▸ hF.1)
  constructor
  · refine ⟨restrictedGraph F, (sat_maximal _).mp (hv.symm ▸ hF), ?_⟩
    rw [← view_card, hv, hcount]
  · rintro n ⟨G, hG, rfl⟩
    rw [← view_card]
    exact hmin (view G) ((sat_maximal _).mpr hG)

end

end D5.S3.Combinatorics.Graph.Saturation.CodimensionOneSubcube
