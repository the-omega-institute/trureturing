/- GID: D5/S3/Combinatorics/Graph/Cactus/BundleMaximum
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Cactus/BundleMaximum
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected]
   utility: none
   digest: A common block vertex maximizes the connected induced-set count. -/

import D5.S3.Combinatorics.Graph.Cactus.NativeIncidence
import D5.S3.Combinatorics.Graph.Cactus.Reattachment
import D5.S3.Combinatorics.Graph.Cactus.CycleIntervals
import D5.S3.Combinatorics.Graph.Cactus.CycleGraft
import D5.S3.Combinatorics.Graph.Cactus.MarkedAttachments
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Powerset

/-! # Maximum connected-set count of a cactus bundle

Every maximizing cactus has a common block vertex, with a product of rooted counts and a sum of root-avoiding counts.
This contributes to the maximum direction of §5.3(3) in
https://arxiv.org/pdf/2612.02504v1#page=17.
Lemma 6 (G1) and Lemma 8 give the counts for a common root.
See `Library/Combinatorics/alghafridossouolory2026connectedsets.md`.

admission_basis: escape-witness.
-/

set_option autoImplicit false

open SimpleGraph
open scoped Sym2
open D5.S3.Combinatorics.Graph.Cactus
open CycleEdgeFamilies NativeIncidence NativeBlocks NativeCuts Reattachment

namespace D5.S3.Combinatorics.Graph.Cactus.NativeMaximum

variable {V : Type*} {G : SimpleGraph V}

def Center (G : SimpleGraph V) (r : V) : Prop := ∀ B : Block G, r ∈ blockVerts G B

def IsBundle (G : SimpleGraph V) : Prop := ∃ r, Center G r

private theorem block_nontrivial [Finite V] (B : Block G) :
    ∀ a : V, ∃ b ∈ blockVerts G B, b ≠ a := by
  have h : 1 < Nat.card (blockVerts G B) := by
    cases B with
    | inl C =>
      obtain ⟨_,p,hp,he⟩ := C.property
      rw [card_cycle_block,he]
      change 1 < p.edgeSet.ncard
      have hlen : 3 ≤ p.length := hp.three_le_length
      have heCard : p.edgeSet.ncard = p.length := by
        classical
        rw [← Walk.coe_edges_toFinset,Set.ncard_coe_finset,
          List.toFinset_card_of_nodup hp.isTrail.edges_nodup,Walk.length_edges]
      omega
    | inr e =>
      obtain ⟨f⟩ := bridge_block_iso e
      rw [Nat.card_congr f.toEquiv,Nat.card_fin]
      decide
  intro a
  by_contra! hn
  have : Subsingleton (blockVerts G B) := ⟨fun u v =>
    Subtype.ext ((hn u u.property).trans (hn v v.property).symm)⟩
  have hcard := Nat.card_le_card_of_injective (fun _ : blockVerts G B => ()) (fun _ _ _ => Subsingleton.elim _ _)
  rw [Nat.card_of_subsingleton ()] at hcard
  omega

private theorem trunk_of_avoiding_path {r a : V} {B : Block G}
    (p : (incidence G).Walk (.inl a) (.inl r)) (hB : Sum.inr B ∉ p.support) :
    r ∈ trunk G a B := by
  have hp : p.edgeSet ⊆ (sever G a B).edgeSet := by
    rw [sever,edgeSet_deleteEdges]
    intro e he
    refine ⟨p.edges_subset_edgeSet he,?_⟩
    intro h
    have hx : s(Sum.inl a, Sum.inr B) ∈ p.edges :=
      (Set.mem_singleton_iff.mp h) ▸ he
    exact hB (p.snd_mem_support_of_mem_edges hx)
  exact (p.transfer _ hp).reachable

/-- A path from a block missing the root gives a cut with the root in the trunk. -/
theorem exists_native_move (hG : EdgeCactus G) (hc : G.Connected)
    {r : V} (hr : ¬ Center G r) :
    ∃ (a : V) (B : Block G), a ≠ r ∧ a ∈ blockVerts G B ∧ r ∈ trunk G a B := by
  classical
  obtain ⟨B,hB⟩ := not_forall.mp hr
  obtain ⟨p,hp⟩ := ((incidence_connected hG hc) (.inr B) (.inl r)).exists_isPath
  cases p with
  | cons =>
    rename_i x he tail
    cases x with
    | inr C => exact False.elim he
    | inl a =>
      have ha : a ∈ blockVerts G B := he
      refine ⟨a,B,fun h => hB (h ▸ ha),ha,?_⟩
      exact trunk_of_avoiding_path tail ((Walk.cons_isPath_iff he tail).mp hp).2

theorem native_strict_at_root [Finite V] (hG : EdgeCactus G) (hc : G.Connected)
    {r : V} (hmax : ∀ a, rooted G a ≤ rooted G r) (hr : ¬ Center G r) :
    ∃ H : SimpleGraph V, H.Connected ∧ EdgeCactus H ∧
      (∀ k, (cyclesOfLength G k).ncard = (cyclesOfLength H k).ncard) ∧
      total G < total H ∧ rooted G r < rooted H r := by
  obtain ⟨a,B,hne,hB,htrunk⟩ := exists_native_move hG hc hr
  let L := trunk G a B
  let R := branch G a B
  have cut : MarkedAttachments.OneCut G a L R := native_oneCut hG hc hB
  have hcover : L ∪ R = Set.univ := trunk_union_branch hG hc a B
  obtain ⟨b,hb,hba⟩ := block_nontrivial B a
  have hR : 1 < rooted G a R := one_lt_rooted cut.right
    (native_cut_connected hG hc hB).2 (block_side.1 hb) hba
  have ⟨hconn,hcactus,hcyc⟩ := move_preserves cut htrunk hcover
  obtain ⟨hN,hh⟩ := move_strict cut htrunk hcover hne hR (hmax a)
  exact ⟨move G a r L R,hconn.mp hc,hcactus.mp hG,hcyc,hN,hh⟩

theorem exists_maximum_root [Finite V] (hc : G.Connected) :
    ∃ r, ∀ a, rooted G a ≤ rooted G r := by
  classical
  have := hc.nonempty
  let := Fintype.ofFinite V
  obtain ⟨r,_,hr⟩ := Finset.exists_max_image Finset.univ (fun a => rooted G a)
    Finset.univ_nonempty
  exact ⟨r,fun a => hr a (Finset.mem_univ a)⟩

/-- Every nonbundle is strictly dominated within its own order and cycle length multiset. -/
theorem native_strict_of_not_bundle [Finite V] (hG : EdgeCactus G) (hc : G.Connected)
    (h : ¬ IsBundle G) :
    ∃ H : SimpleGraph V, H.Connected ∧ EdgeCactus H ∧
      (∀ k, (cyclesOfLength G k).ncard = (cyclesOfLength H k).ncard) ∧ total G < total H := by
  obtain ⟨r,hr⟩ := exists_maximum_root hc
  obtain ⟨H,hc',hG',hcyc,hN,_⟩ := native_strict_at_root hG hc hr (fun hC => h ⟨r,hC⟩)
  exact ⟨H,hc',hG',hcyc,hN⟩

/-- The finite maximization can be done on the original vertex carrier. -/
theorem exists_maximizing_bundle [Finite V] {k d : ℕ} (h : HasParameters G k d) :
    ∃ H : SimpleGraph V, HasParameters H k d ∧ IsBundle H ∧
      ∀ K : SimpleGraph V, HasParameters K k d → total K ≤ total H := by
  classical
  let candidates := {K : SimpleGraph V // HasParameters K k d}
  let := Fintype.ofFinite candidates
  have : Nonempty candidates := ⟨⟨G,h⟩⟩
  obtain ⟨H,_,hmax⟩ := Finset.exists_max_image Finset.univ (fun K : candidates => total K.val)
    Finset.univ_nonempty
  have hm (K : SimpleGraph V) (hK : HasParameters K k d) : total K ≤ total H.val :=
    hmax ⟨K,hK⟩ (Finset.mem_univ _)
  refine ⟨H.val,H.property,?_,hm⟩
  by_contra hn
  obtain ⟨hc,hG,hk,hd⟩ := H.property
  obtain ⟨K,hc',hG',hcyc,hN⟩ := native_strict_of_not_bundle hG hc hn
  have hk' : Uniform K k := uniform_iff_cycle_counts k |>.mpr fun j hj =>
    (hcyc j).symm.trans ((uniform_iff_cycle_counts k).mp hk j hj)
  have hd' : Nat.card (cycles K) = d := by
    rw [Nat.card_coe_set_eq,← uniform_cycles hk',← hcyc k,uniform_cycles hk,← Nat.card_coe_set_eq,hd]
  exact (not_lt_of_ge (hm K ⟨hc',hG',hk',hd'⟩)) hN

end D5.S3.Combinatorics.Graph.Cactus.NativeMaximum

open SimpleGraph
open D5.S3.Combinatorics.Graph.Cactus
open CycleGraft MarkedAttachments CycleIntervals
open CycleEdgeFamilies NativeIncidence NativeBlocks NativeMaximum Reattachment
open D5.S3.Combinatorics.Graph.ZeroForcing.CycleConnectedForcing (arc mem_arc arc_connected eq_arc_of_connected card_arc arc_injective)

namespace D5.S3.Combinatorics.Graph.Cactus.BlockCounts

variable {V : Type*} {G : SimpleGraph V}

theorem rooted_local {U : Set V} {W : Type*} {H : SimpleGraph W}
    (e : G.induce U ≃g H) (a : U) :
    rooted G a.val U = rooted H (e a) :=
  rooted_iso (e.trans H.induceUnivIso.symm) a

theorem total_local {U : Set V} {W : Type*} {H : SimpleGraph W}
    (e : G.induce U ≃g H) :
    total G U = total H :=
  total_iso (e.trans H.induceUnivIso.symm)

theorem singleton_counts (G : SimpleGraph V) (r : V) :
    rooted G r {r} = 1 ∧ total G {r} = 1 := by
  have eq_set (S : Set V) (hs : S ⊆ {r}) (hc : (G.induce S).Connected) : S = {r} := by
    obtain ⟨⟨x,hx⟩⟩ := hc.nonempty
    have he := Set.mem_singleton_iff.mp (hs hx)
    exact Set.Subset.antisymm hs (Set.singleton_subset_iff.mpr (he ▸ hx))
  have : Subsingleton (RootedSets G r {r}) := ⟨fun x y => Subtype.ext
    ((eq_set x.val x.property.1 x.property.2.2).trans
      (eq_set y.val y.property.1 y.property.2.2).symm)⟩
  have : Subsingleton (ConnectedSets G {r}) := ⟨fun x y => Subtype.ext
    ((eq_set x.val x.property.1 x.property.2).trans (eq_set y.val y.property.1 y.property.2).symm)⟩
  exact ⟨Nat.card_of_subsingleton (singletonRoot rfl),
    Nat.card_of_subsingleton ⟨{r},Set.Subset.rfl,singleton_connected G r⟩⟩

private abbrev ArcIndex (k : ℕ) := Fin k × {i : Fin k // 0 < i.val}

private noncomputable def cycleSetsEquiv (m : ℕ) :
    Option (ArcIndex (m+3)) ≃ ConnectedSets (cycleGraph (m+3)) Set.univ := by
  classical
  let k := m+3
  have hpos (i : {i : Fin k // 0 < i.val}) : 0 < i.val.val :=
    i.property
  have hU : ((cycleGraph k).induce Set.univ).Connected := by
    have he : (↑(arc (0 : Fin k) k) : Set (Fin k)) = Set.univ := by
      ext x
      simp only [Finset.mem_coe, mem_arc, sub_zero, Set.mem_univ, iff_true]
      exact x.isLt
    rw [← he]
    exact arc_connected _ _ (by omega)
  let f : Option (ArcIndex k) → ConnectedSets (cycleGraph k) Set.univ
    | none => ⟨Set.univ,Set.Subset.rfl,hU⟩
    | some (a,i) => ⟨↑(arc a i.val.val),Set.subset_univ _,arc_connected _ _ (hpos i)⟩
  have hne (a : Fin k) (i : {i : Fin k // 0 < i.val}) :
      (↑(arc a i.val.val) : Set (Fin k)) ≠ Set.univ := by
    intro he
    have h := congrArg Set.ncard he
    rw [Set.ncard_coe_finset,card_arc,min_eq_right i.val.isLt.le,
      Set.ncard_univ,Nat.card_fin] at h
    exact (ne_of_lt i.val.isLt) h
  apply Equiv.ofBijective f
  constructor
  · intro x y h
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some ai => exact (hne ai.1 ai.2 (congrArg Subtype.val h).symm).elim
    | some ai =>
      cases y with
      | none => exact (hne ai.1 ai.2 (congrArg Subtype.val h)).elim
      | some bj =>
        rcases ai with ⟨a,i⟩
        rcases bj with ⟨b,j⟩
        have he : arc a i.val.val = arc b j.val.val := by
          apply Finset.coe_injective
          exact congrArg Subtype.val h
        have hij : i = j := by
          apply Subtype.ext
          apply Fin.ext
          have hcard := congrArg Finset.card he
          rw [card_arc, card_arc] at hcard
          change min k i.val.val = min k j.val.val at hcard
          simpa only [min_eq_right i.val.isLt.le,min_eq_right j.val.isLt.le] using hcard
        subst j
        have hab := arc_injective _ (hpos i) i.val.isLt he
        subst b
        rfl
  · intro S
    by_cases hS : S.val = Set.univ
    · exact ⟨none,Subtype.ext hS.symm⟩
    have ⟨a,ha⟩ : ∃ a, a ∉ S.val := by
      by_contra! h
      exact hS (Set.eq_univ_of_forall h)
    have hC := S.property.2
    rw [← Set.coe_toFinset S.val] at hC
    obtain ⟨b,i,hi,he⟩ := eq_arc_of_connected S.val.toFinset a
      (by simpa only [Set.mem_toFinset] using ha) hC
    have hik : i < k := by
      by_contra! h
      apply ha
      rw [← Set.coe_toFinset S.val,he,Finset.mem_coe,mem_arc]
      exact (a-b).isLt.trans_le h
    let j : {j : Fin k // 0 < j.val} := ⟨⟨i,hik⟩,hi⟩
    refine ⟨some (b,j),Subtype.ext ?_⟩
    change ↑(arc b i) = S.val
    rw [← he,Set.coe_toFinset]

theorem cycle_total (m : ℕ) :
    total (cycleGraph (m+3)) = 1 + 2 * (m+3).choose 2 := by
  classical
  let k := m+3
  have hpred : Nat.card {i : Fin k // 0 < i.val} = k-1 := by
    have hc := Nat.card_congr (Equiv.sumCompl (fun i : Fin k => i.val = 0))
    have : Subsingleton {i : Fin k // i.val = 0} :=
      ⟨fun u v => Subtype.ext (Fin.ext (u.property.trans v.property.symm))⟩
    have hEq : Nat.card {i : Fin k // ¬i.val = 0} = Nat.card {i : Fin k // 0 < i.val} :=
      Nat.card_congr (Equiv.subtypeEquivRight (fun _ => Nat.pos_iff_ne_zero.symm))
    rw [Nat.card_sum,Nat.card_of_subsingleton (⟨0,rfl⟩ : {i : Fin k // i.val = 0}),
      Nat.card_fin,hEq] at hc
    omega
  have heven : 2 ∣ k * (k-1) := by
    rcases Nat.mod_two_eq_zero_or_one k with h | h
    · exact dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h) _
    · have he : (k-1) % 2 = 0 := by omega
      exact dvd_mul_of_dvd_right (Nat.dvd_of_mod_eq_zero he) _
  change Nat.card (ConnectedSets (cycleGraph k) Set.univ) = 1 + 2 * k.choose 2
  rw [← Nat.card_congr (cycleSetsEquiv m)]
  change Nat.card (Option (ArcIndex k)) = _
  rw [Nat.card_eq_fintype_card,Fintype.card_option,← Nat.card_eq_fintype_card,
    ArcIndex,Nat.card_prod,Nat.card_fin,hpred,Nat.choose_two_right]
  rw [Nat.mul_div_cancel' heven]
  omega

theorem cycle_rooted (m : ℕ) (r : Fin (m+3)) :
    rooted (cycleGraph (m+3)) r = 1 + (m+3).choose 2 := by
  unfold rooted
  rw [← card_marked_root]
  have e : MarkedSets (cycleGraph (m+3)) Set.univ {r} ≃ MarkedCycleSets ({r} : Finset _) :=
    Equiv.subtypeEquivRight fun S => by simp
  exact (Nat.card_congr e).trans (card_cycle_singleton r)

theorem complete_connected_iff {W : Type*} (S : Set W) :
    ((⊤ : SimpleGraph W).induce S).Connected ↔ S.Nonempty := by
  rw [SimpleGraph.induce_top]
  exact SimpleGraph.connected_top_iff.trans Set.nonempty_coe_sort

theorem edge_counts (r : Fin 2) :
    rooted (⊤ : SimpleGraph (Fin 2)) r = 2 ∧ total (⊤ : SimpleGraph (Fin 2)) = 3 := by
  classical
  have hcard : Nat.card (Set (Fin 2)) = 4 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_set,Fintype.card_fin]
    decide
  have hr : rooted (⊤ : SimpleGraph (Fin 2)) r = Nat.card {s : Set (Fin 2) // r ∈ s} := by
    apply Nat.card_congr
    exact Equiv.subtypeEquivRight fun S => by
      simp only [Set.subset_univ,true_and,complete_connected_iff]
      exact ⟨And.left,fun h => ⟨h,⟨r,h⟩⟩⟩
  have ht : total (⊤ : SimpleGraph (Fin 2)) = Nat.card {s : Set (Fin 2) // s.Nonempty} := by
    apply Nat.card_congr
    exact Equiv.subtypeEquivRight fun S => by simp only [Set.subset_univ,true_and,complete_connected_iff]
  have hsplit := Nat.card_congr (Equiv.sumCompl (fun s : Set (Fin 2) => r ∈ s))
  have hcompl : Nat.card {s : Set (Fin 2) // r ∉ s} = Nat.card {s : Set (Fin 2) // r ∈ s} := by
    let e : Set (Fin 2) ≃ Set (Fin 2) := ⟨compl,compl,compl_compl,compl_compl⟩
    exact Nat.card_congr (e.subtypeEquiv (fun _ => Iff.rfl))
  rw [Nat.card_sum,hcompl,hcard] at hsplit
  have hnonempty := Nat.card_congr (Equiv.sumCompl (fun s : Set (Fin 2) => s.Nonempty))
  have he : Nat.card {s : Set (Fin 2) // ¬s.Nonempty} = 1 := by
    have : Subsingleton {s : Set (Fin 2) // ¬s.Nonempty} := ⟨fun s t => Subtype.ext
      ((Set.not_nonempty_iff_eq_empty.mp s.property).trans (Set.not_nonempty_iff_eq_empty.mp t.property).symm)⟩
    exact Nat.card_of_subsingleton ⟨∅,Set.not_nonempty_empty⟩
  rw [Nat.card_sum,he,hcard] at hnonempty
  omega

theorem block_counts [Finite V] (hG : EdgeCactus G) (hc : G.Connected)
    {k : ℕ} (hk : 3 ≤ k) (hu : Uniform G k) {r : V} (h : Center G r) (B : Block G) :
    match B with
    | .inl C => rooted G r (blockVerts G (.inl C)) = 1 + k.choose 2 ∧
        total G (blockVerts G (.inl C)) = 1 + 2 * k.choose 2
    | .inr E => rooted G r (blockVerts G (.inr E)) = 2 ∧
        total G (blockVerts G (.inr E)) = 3 := by
  cases B with
  | inl C =>
    obtain ⟨m,rfl⟩ : ∃ m, k = m+3 := ⟨k-3,by omega⟩
    have he : Nonempty (G.induce (blockVerts G (.inl C)) ≃g cycleGraph (m+3)) := by
      rw [← hu C.val C.property]
      exact cycle_block_iso hG hc C
    obtain ⟨e⟩ := he
    exact ⟨(rooted_local e ⟨r,h _⟩).trans (cycle_rooted m _),
      (total_local e).trans (cycle_total m)⟩
  | inr E =>
    obtain ⟨e⟩ := bridge_block_iso E
    exact ⟨(rooted_local e ⟨r,h _⟩).trans (edge_counts _).1,
      (total_local e).trans (edge_counts (e ⟨r,h _⟩)).2⟩

end D5.S3.Combinatorics.Graph.Cactus.BlockCounts

open SimpleGraph
open scoped BigOperators Sym2
open D5.S3.Combinatorics.Graph.Cactus
open CycleEdgeFamilies NativeIncidence NativeCuts NativeMaximum Reattachment BlockCounts
open MarkedAttachments

namespace D5.S3.Combinatorics.Graph.Cactus.BundleMaximum

variable {V : Type*} {G : SimpleGraph V} {r : V}

theorem existsUnique_block_at_vertex (hG : EdgeCactus G) (hc : G.Connected)
    [Finite V] (hr : Center G r) {v : V} (hv : v ≠ r) :
    ∃! B : Block G, v ∈ blockVerts G B := by
  obtain ⟨p⟩ := hc v r
  cases p with
  | nil => exact (hv rfl).elim
  | cons =>
    rename_i x h p
    obtain ⟨B,hB,_⟩ := existsUnique_block hG (show s(v,x) ∈ G.edgeSet from h)
    refine ⟨B,⟨_,hB,by simp⟩,fun C hC => ?_⟩
    by_contra hn
    have ht := block_side.2 C hn (hr C) hC
    have hb := (block_side (r := r)).1 (show v ∈ blockVerts G B from ⟨_,hB,by simp⟩)
    exact hv ((native_oneCut hG hc (hr B)).inter ht hb)

def parts (G : SimpleGraph V) (r : V) (I : Finset (Block G)) : Set V :=
  {r} ∪ ⋃ B ∈ I, blockVerts G B

private theorem root_in_parts (I : Finset (Block G)) : r ∈ parts G r I := Or.inl rfl

private theorem part_subset (B : Block G) (I : Finset (Block G)) (hB : B ∉ I)
    (hr : Center G r) : parts G r I ⊆ trunk G r B := by
  intro v hv
  rcases hv with hv | hv
  · rw [Set.mem_singleton_iff.mp hv]
    exact Reachable.refl _
  · obtain ⟨C,hC,hv⟩ := Set.mem_iUnion₂.mp hv
    exact (block_side (B := B)).2 C (fun h => hB (h ▸ hC)) (hr C) hv

private theorem parts_insert [DecidableEq (Block G)] (B : Block G) (I : Finset (Block G)) :
    parts G r (insert B I) = parts G r I ∪ blockVerts G B := by
  ext v
  simp only [parts,Set.mem_union,Set.mem_iUnion,Finset.mem_insert]
  constructor
  · rintro (hr | ⟨C,hC,hv⟩)
    · exact Or.inl (Or.inl hr)
    · rcases hC with rfl | hC
      · exact Or.inr hv
      · exact Or.inl (Or.inr ⟨C,hC,hv⟩)
  · rintro ((hr | ⟨C,hC,hv⟩) | hv)
    · exact Or.inl hr
    · exact Or.inr ⟨C,Or.inr hC,hv⟩
    · exact Or.inr ⟨B,Or.inl rfl,hv⟩

private theorem cut_insert [Finite V] (hG : EdgeCactus G) (hc : G.Connected)
    (hr : Center G r) {B : Block G} {I : Finset (Block G)} (hB : B ∉ I) :
    OneCut G r (parts G r I) (blockVerts G B) := by
  have cut := native_oneCut hG hc (hr B)
  have hs : parts G r I ⊆ trunk G r B := part_subset B I hB hr
  have ht : blockVerts G B ⊆ branch G r B := block_side.1
  exact ⟨root_in_parts I,hr B,fun _ hu hv => cut.inter (hs hu) (ht hv),
    fun _ _ hu hv h => cut.edge (hs hu) (ht hv) h⟩

private theorem add_avoiding [Finite V] {L R : Set V} (cut : OneCut G r L R) :
    total G (L ∪ R) = rooted G r (L ∪ R) +
      (total G L - rooted G r L) + (total G R - rooted G r R) := by
  have h₁ : total G (L ∪ R) + 1 = total G L + total G R +
      (rooted G r L - 1) * (rooted G r R - 1) := cut.total_count
  have h₂ := rooted_mul cut
  have hL : rooted G r L ≤ total G L :=
    Nat.card_le_card_of_injective (fun S : CycleGraft.RootedSets G r L =>
      (⟨S.val,S.property.1,S.property.2.2⟩ : CycleGraft.ConnectedSets G L))
      (fun _ _ h => Subtype.ext (congrArg (fun S : CycleGraft.ConnectedSets G L => S.val) h))
  have hR : rooted G r R ≤ total G R :=
    Nat.card_le_card_of_injective (fun S : CycleGraft.RootedSets G r R =>
      (⟨S.val,S.property.1,S.property.2.2⟩ : CycleGraft.ConnectedSets G R))
      (fun _ _ h => Subtype.ext (congrArg (fun S : CycleGraft.ConnectedSets G R => S.val) h))
  have hx : 1 ≤ rooted G r L := rooted_pos cut.left
  have hy : 1 ≤ rooted G r R := rooted_pos cut.right
  have hp : rooted G r L * rooted G r R =
      (rooted G r L-1)*(rooted G r R-1)+(rooted G r L-1)+(rooted G r R-1)+1 := by
    conv_lhs => rw [← Nat.sub_add_cancel hx,← Nat.sub_add_cancel hy]
    ring
  omega

open scoped Classical in
theorem parts_counts [Finite V] (hG : EdgeCactus G) (hc : G.Connected) (hr : Center G r)
    (I : Finset (Block G)) :
    rooted G r (parts G r I) = ∏ B ∈ I, rooted G r (blockVerts G B) ∧
    total G (parts G r I) = rooted G r (parts G r I) +
      ∑ B ∈ I, (total G (blockVerts G B) - rooted G r (blockVerts G B)) := by
  induction I using Finset.induction_on with
  | empty =>
    obtain ⟨hR,hN⟩ := singleton_counts G r
    simp [parts,hR,hN]
  | @insert B I hB ih =>
    have cut := cut_insert hG hc hr hB
    rw [parts_insert,Finset.prod_insert hB,Finset.sum_insert hB]
    refine ⟨?_,?_⟩
    · rw [rooted_mul cut, ih.1, Nat.mul_comm]
    · have htail := ih.2
      rw [add_avoiding cut]
      omega

theorem bundle_counts [Finite V] {k : ℕ} (hk : 3 ≤ k)
    (hG : EdgeCactus G) (hc : G.Connected) (hu : Uniform G k) (hr : Center G r) :
    rooted G r = 2 ^ Nat.card (bridges G) * (1 + k.choose 2) ^ Nat.card (cycles G) ∧
    total G = rooted G r + Nat.card (bridges G) + Nat.card (cycles G) * k.choose 2 := by
  classical
  let := Fintype.ofFinite (cycles G)
  let := Fintype.ofFinite (bridges G)
  have hU : parts G r (Finset.univ : Finset (Block G)) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro v
    by_cases hv : v = r
    · exact Or.inl hv
    · obtain ⟨B,hB,_⟩ := existsUnique_block_at_vertex hG hc hr hv
      exact Or.inr (Set.mem_iUnion₂.mpr ⟨B,Finset.mem_univ _,hB⟩)
  have ⟨hR,hN⟩ := parts_counts hG hc hr Finset.univ
  rw [hU] at hR hN
  have hC (C : cycles G) := block_counts hG hc hk hu hr (Sum.inl C)
  have hE (E : bridges G) := block_counts hG hc hk hu hr (Sum.inr E)
  rw [Fintype.prod_sum_type] at hR
  rw [Fintype.sum_sum_type] at hN
  simp only [(hC _).1,(hE _).1,Finset.prod_const,Finset.card_univ,← Nat.card_eq_fintype_card] at hR
  have hCycle (C : cycles G) :
      total G (blockVerts G (Sum.inl C)) - rooted G r (blockVerts G (Sum.inl C)) = k.choose 2 := by
    rw [(hC C).1,(hC C).2]
    omega
  have hEdge (E : bridges G) :
      total G (blockVerts G (Sum.inr E)) - rooted G r (blockVerts G (Sum.inr E)) = 1 := by
    rw [(hE E).1,(hE E).2]
  simp only [hCycle,hEdge,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,
    ← Nat.card_eq_fintype_card] at hN
  exact ⟨by simpa [Nat.mul_comm] using hR,by rw [hN]; simp only [Nat.cast_id]; ac_rfl⟩

def maximumValue (k d e : ℕ) : ℕ := 2^e * (1+k.choose 2)^d + e + d*k.choose 2

theorem bundle_value [Finite V] {k d e : ℕ} (hk : 3 ≤ k)
    (h : HasParameters G k d) (he : Nat.card V = 1 + e + d*(k-1)) (hb : IsBundle G) :
    total G = maximumValue k d e := by
  obtain ⟨hc,hG,hu,hd⟩ := h
  obtain ⟨r,hr⟩ := hb
  have hv := vertex_count hG hc k (by omega) hu
  rw [hd,he] at hv
  have he' : Nat.card (bridges G) = e := by omega
  obtain ⟨hR,hN⟩ := bundle_counts hk hG hc hu hr
  rw [hN,hR,he',hd,maximumValue]

/-- Fixed order, fixed number of cycles, common cycle length: sharp maximum and equality. -/
theorem maximum [Finite V] {k d e : ℕ} (hk : 3 ≤ k)
    (h : HasParameters G k d) (he : Nat.card V = 1 + e + d*(k-1)) :
    total G ≤ maximumValue k d e ∧ (total G = maximumValue k d e ↔ IsBundle G) := by
  obtain ⟨H,hH,hb,hmax⟩ := exists_maximizing_bundle h
  have hV := bundle_value hk hH he hb
  refine ⟨hV ▸ hmax G h,⟨?_,bundle_value hk h he⟩⟩
  intro heq
  by_contra hn
  obtain ⟨K,hc',hG',hcyc,hN⟩ := native_strict_of_not_bundle h.2.1 h.1 hn
  have hu' : Uniform K k := (uniform_iff_cycle_counts k).mpr fun j hj =>
    (hcyc j).symm.trans ((uniform_iff_cycle_counts k).mp h.2.2.1 j hj)
  have hd' : Nat.card (cycles K) = d := by
    rw [Nat.card_coe_set_eq,← uniform_cycles hu',← hcyc k,uniform_cycles h.2.2.1,
      ← Nat.card_coe_set_eq,h.2.2.2]
  have hle := hmax K ⟨hc',hG',hu',hd'⟩
  omega

end D5.S3.Combinatorics.Graph.Cactus.BundleMaximum
