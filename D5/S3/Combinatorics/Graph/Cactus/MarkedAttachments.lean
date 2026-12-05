/- GID: D5/S3/Combinatorics/Graph/Cactus/MarkedAttachments
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Cactus/MarkedAttachments
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected]
   utility: none
   digest: Restriction and union give marked induced-set counts at a one-vertex cut. -/

import D5.S3.Combinatorics.Graph.Cactus.CycleGraft
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-! # Marked sets across one cut

Restriction and union give marked induced-set counts at a one-vertex cut. This is part of the maximum direction of arXiv:2612.02504v1, §5.3(3).

admission_basis: escape-witness.
-/

set_option autoImplicit false

open SimpleGraph
open D5.S3.Combinatorics.Graph.Cactus.CycleGraft

namespace D5.S3.Combinatorics.Graph.Cactus.MarkedAttachments

private theorem connected_inter_at_cut {V : Type*} {G : SimpleGraph V} {a : V}
    {S L R : Set V} (hS : S ⊆ L ∪ R) (ha : a ∈ S) (haL : a ∈ L)
    (hcut : ∀ ⦃u v⦄, u ∈ L → v ∈ R → G.Adj u v → u = a ∨ v ∈ L)
    (hc : (G.induce S).Connected) : (G.induce (S ∩ L)).Connected := by
  classical
  let f (v : S) : ↥(S ∩ L) :=
    if hv : (v : V) ∈ L then ⟨v, v.property, hv⟩ else ⟨a, ha, haL⟩
  have hstep {u v : S} (h : (G.induce S).Adj u v) :
      (G.induce (S ∩ L)).Reachable (f u) (f v) := by
    by_cases hu : (u : V) ∈ L <;> by_cases hv : (v : V) ∈ L
    · have hh : (G.induce (S ∩ L)).Adj (f u) (f v) := by
        simpa [f, hu, hv] using h
      exact hh.reachable
    · have hu' : (u : V) = a :=
        (hcut hu ((hS v.property).resolve_left hv) h).resolve_right hv
      have he : f u = f v := by
        apply Subtype.ext
        simp [f, haL, hv, hu']
      exact he ▸ SimpleGraph.Reachable.rfl
    · have hv' : (v : V) = a :=
        (hcut hv ((hS u.property).resolve_left hu) (SimpleGraph.Adj.symm h)).resolve_right hu
      have he : f u = f v := by
        apply Subtype.ext
        simp [f, hu, haL, hv']
      exact he ▸ SimpleGraph.Reachable.rfl
    · simp [f, hu, hv]
  have hwalk {u v : S} (p : (G.induce S).Walk u v) :
      (G.induce (S ∩ L)).Reachable (f u) (f v) := by
    induction p with
    | nil => exact SimpleGraph.Reachable.rfl
    | cons h _ ih => exact (hstep h).trans ih
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).2
  refine ⟨⟨a, ha, haL⟩, fun w => ?_⟩
  obtain ⟨p⟩ := hc ⟨a, ha⟩ ⟨w, w.property.1⟩
  simpa [f, haL, w.property.2] using hwalk p

private theorem connected_union_at_root {V : Type*} {G : SimpleGraph V} {a : V}
    {S T : Set V} (haS : a ∈ S) (haT : a ∈ T)
    (hS : (G.induce S).Connected) (hT : (G.induce T).Connected) :
    (G.induce (S ∪ T)).Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).2
  refine ⟨⟨a, Or.inl haS⟩, fun w => ?_⟩
  rcases w.property with h | h
  · exact (hS ⟨a, haS⟩ ⟨w, h⟩).map
      (G.induceHomOfLE Set.subset_union_left).toHom
  · exact (hT ⟨a, haT⟩ ⟨w, h⟩).map
      (G.induceHomOfLE Set.subset_union_right).toHom

/-- Connected induced vertex sets inside U and containing M. -/
abbrev MarkedSets {V : Type*} (G : SimpleGraph V) (U M : Set V) :=
  {S : Set V // S ⊆ U ∧ M ⊆ S ∧ (G.induce S).Connected}

/-- The two induced sides meet in a single vertex and there is no edge across the cut. -/
structure OneCut {V : Type*} (G : SimpleGraph V) (a : V) (L R : Set V) : Prop where
  left : a ∈ L
  right : a ∈ R
  inter : ∀ ⦃u⦄, u ∈ L → u ∈ R → u = a
  edge : ∀ ⦃u v⦄, u ∈ L → v ∈ R → G.Adj u v → u = a ∨ v = a

private theorem connected_stays_left {V : Type*} {G : SimpleGraph V} {a : V}
    {L R S : Set V} (cut : OneCut G a L R) (hU : S ⊆ L ∪ R) (ha : a ∉ S)
    (hc : (G.induce S).Connected) {x : V} (hx : x ∈ S) (hxL : x ∈ L) : S ⊆ L := by
  have walk {u v : S} (p : (G.induce S).Walk u v) (hu : u.val ∈ L) : v.val ∈ L := by
    induction p with
    | nil => exact hu
    | @cons u v w h _ ih =>
      apply ih
      rcases hU v.property with hL | hR
      · exact hL
      · exact ((cut.edge hu hR h).elim (fun e => ha (e ▸ u.property))
          (fun e => ha (e ▸ v.property))).elim
  intro y hy
  obtain ⟨p⟩ := hc ⟨x,hx⟩ ⟨y,hy⟩
  exact walk p hxL

private noncomputable def markedCutEquiv {V : Type*} {G : SimpleGraph V}
    {a : V} {L R M : Set V} (cut : OneCut G a L R) (hM : M ⊆ L) (hne : M.Nonempty) :
    MarkedSets G (L ∪ R) M ≃ MarkedSets G L M ⊕
      (MarkedSets G L (insert a M) × {T : RootedSets G a R // T.val ≠ {a}}) := by
  classical
  let extend (ST : MarkedSets G L (insert a M) × {T : RootedSets G a R // T.val ≠ {a}}) :
      MarkedSets G (L ∪ R) M := by
    rcases ST with ⟨S,T⟩
    exact ⟨S.val ∪ T.val.val,
      fun _ h => h.imp (fun h => S.property.1 h) (fun h => T.val.property.1 h),
      fun _ hx => Or.inl (S.property.2.1 (Set.mem_insert_of_mem _ hx)),
      connected_union_at_root (S.property.2.1 (Set.mem_insert _ _)) T.val.property.2.1
        S.property.2.2 T.val.property.2.2⟩
  let f : MarkedSets G L M ⊕
      (MarkedSets G L (insert a M) × {T : RootedSets G a R // T.val ≠ {a}}) →
      MarkedSets G (L ∪ R) M :=
    Sum.elim (fun S => ⟨S.val, S.property.1.trans Set.subset_union_left, S.property.2⟩) extend
  have not_left (ST : MarkedSets G L (insert a M) ×
      {T : RootedSets G a R // T.val ≠ {a}}) : ¬ (extend ST).val ⊆ L := by
    intro h
    rcases ST with ⟨S,T⟩
    change S.val ∪ T.val.val ⊆ L at h
    apply T.property
    ext x
    exact ⟨fun hx => cut.inter (h (Or.inr hx)) (T.val.property.1 hx),
      fun hx => (Set.mem_singleton_iff.mp hx).symm ▸ T.val.property.2.1⟩
  have split_left (ST : MarkedSets G L (insert a M) ×
      {T : RootedSets G a R // T.val ≠ {a}}) : (extend ST).val ∩ L = ST.1.val := by
    rcases ST with ⟨S,T⟩
    change (S.val ∪ T.val.val) ∩ L = S.val
    ext x
    exact ⟨fun ⟨h,hL⟩ => h.elim id (fun ht =>
      (cut.inter hL (T.val.property.1 ht)).symm ▸ S.property.2.1 (Set.mem_insert _ _)),
      fun h => ⟨Or.inl h, S.property.1 h⟩⟩
  have split_right (ST : MarkedSets G L (insert a M) ×
      {T : RootedSets G a R // T.val ≠ {a}}) : (extend ST).val ∩ R = ST.2.val.val := by
    rcases ST with ⟨S,T⟩
    change (S.val ∪ T.val.val) ∩ R = T.val.val
    ext x
    exact ⟨fun ⟨h,hR⟩ => h.elim (fun hs =>
      (cut.inter (S.property.1 hs) hR).symm ▸ T.val.property.2.1) id,
      fun h => ⟨Or.inr h, T.val.property.1 h⟩⟩
  refine (Equiv.ofBijective f ⟨?_,?_⟩).symm
  · intro X Y he
    have h := congrArg Subtype.val he
    cases X with
    | inl S =>
      cases Y with
      | inl T => exact congrArg Sum.inl (Subtype.ext h)
      | inr T => exact (not_left T (h ▸ S.property.1)).elim
    | inr S =>
      cases Y with
      | inl T => exact (not_left S (h.symm ▸ T.property.1)).elim
      | inr T =>
        apply congrArg Sum.inr
        apply Prod.ext
        · exact Subtype.ext ((split_left S).symm.trans ((congrArg (· ∩ L) h).trans (split_left T)))
        · exact Subtype.ext (Subtype.ext ((split_right S).symm.trans ((congrArg (· ∩ R) h).trans (split_right T))))
  · intro S
    by_cases hL : S.val ⊆ L
    · exact ⟨.inl ⟨S.val,hL,S.property.2⟩,rfl⟩
    · have ha : a ∈ S.val := by
        by_contra hn
        obtain ⟨x,hx⟩ := hne
        exact hL (connected_stays_left cut S.property.1 hn S.property.2.2 (S.property.2.1 hx) (hM hx))
      have hSL : (G.induce (S.val ∩ L)).Connected :=
        connected_inter_at_cut S.property.1 ha cut.left
          (fun _ v hu hv h => (cut.edge hu hv h).imp_right (fun e : v = a => e.symm ▸ cut.left)) S.property.2.2
      have hSR : (G.induce (S.val ∩ R)).Connected :=
        connected_inter_at_cut (fun _ h => (S.property.1 h).symm) ha cut.right
          (fun _ v hu hv h => (cut.edge hv hu h.symm).symm.imp_right
            (fun e : v = a => e.symm ▸ cut.right)) S.property.2.2
      have hn : S.val ∩ R ≠ {a} := by
        intro he
        apply hL
        intro x hx
        rcases S.property.1 hx with h | h
        · exact h
        · have h' : x ∈ ({a} : Set V) := he ▸ (show x ∈ S.val ∩ R from ⟨hx,h⟩)
          exact (Set.mem_singleton_iff.mp h').symm ▸ cut.left
      refine ⟨.inr (⟨S.val ∩ L,Set.inter_subset_right,?_,hSL⟩,
        ⟨⟨S.val ∩ R,Set.inter_subset_right,⟨ha,cut.right⟩,hSR⟩,hn⟩), Subtype.ext ?_⟩
      · exact Set.insert_subset_iff.mpr ⟨⟨ha,cut.left⟩,fun _ h => ⟨S.property.2.1 h,hM h⟩⟩
      · change S.val ∩ L ∪ (S.val ∩ R) = S.val
        exact Set.ext fun x => ⟨fun h => h.elim And.left And.left,
          fun h => (S.property.1 h).imp (And.intro h) (And.intro h)⟩

private theorem card_nontrivial_rooted {V : Type*} [Finite V] {G : SimpleGraph V}
    {a : V} {R : Set V} (ha : a ∈ R) :
    Nat.card {T : RootedSets G a R // T.val ≠ {a}} = Nat.card (RootedSets G a R) - 1 := by
  classical
  have hsingleton : (G.induce ({a} : Set V)).Connected := by
    apply (SimpleGraph.connected_iff_exists_forall_reachable _).2
    refine ⟨⟨a,rfl⟩, fun y => ?_⟩
    let x : ({a} : Set V) := ⟨a,rfl⟩
    have e : x = y := Subtype.ext ((Set.mem_singleton_iff.mp x.property).trans
      (Set.mem_singleton_iff.mp y.property).symm)
    exact e ▸ SimpleGraph.Reachable.rfl
  have hOne : Nat.card {T : RootedSets G a R // T.val = {a}} = 1 := by
    have : Subsingleton {T : RootedSets G a R // T.val = {a}} :=
      ⟨fun X Y => Subtype.ext (Subtype.ext (X.property.trans Y.property.symm))⟩
    exact Nat.card_of_subsingleton ⟨⟨{a},Set.singleton_subset_iff.mpr ha,rfl,hsingleton⟩,rfl⟩
  have h := Nat.card_congr (Equiv.sumCompl (fun T : RootedSets G a R => T.val = {a}))
  rw [Nat.card_sum,hOne] at h
  have h' : 1 + Nat.card {T : RootedSets G a R // T.val ≠ {a}} =
      Nat.card (RootedSets G a R) := h
  omega

private theorem marked_count_at_cut {V : Type*} [Finite V] {G : SimpleGraph V} {a : V}
    {L R M : Set V} (cut : OneCut G a L R) (hM : M ⊆ L) (hne : M.Nonempty) :
    Nat.card (MarkedSets G (L ∪ R) M) = Nat.card (MarkedSets G L M) +
      (Nat.card (RootedSets G a R) - 1) * Nat.card (MarkedSets G L (insert a M)) := by
  rw [Nat.card_congr (markedCutEquiv cut hM hne), Nat.card_sum, Nat.card_prod,
    card_nontrivial_rooted cut.right, Nat.mul_comm]

/-- Numerical form of the restriction-and-union bijection for marked sets across one cut. -/
theorem OneCut.marked_count {V : Type*} [Finite V] {G : SimpleGraph V} {a : V}
    {L R M : Set V} (cut : OneCut G a L R) (hM : M ⊆ L) (hne : M.Nonempty) :
    Nat.card (MarkedSets G (L ∪ R) M) = Nat.card (MarkedSets G L M) +
      (Nat.card (RootedSets G a R) - 1) * Nat.card (MarkedSets G L (insert a M)) :=
  marked_count_at_cut cut hM hne

/-- A singleton mark is exactly the rooted count. -/
theorem card_marked_root {V : Type*} (G : SimpleGraph V) (a : V) (L : Set V) :
    Nat.card (MarkedSets G L {a}) = Nat.card (RootedSets G a L) := by
  apply Nat.card_congr
  exact Equiv.subtypeEquivRight fun _ => and_congr_right fun _ =>
    and_congr_left' Set.singleton_subset_iff

private theorem total_eq_rooted_add_avoiding {V : Type*} [Finite V]
    (G : SimpleGraph V) (a : V) (L : Set V) :
    Nat.card (ConnectedSets G L) =
      Nat.card (RootedSets G a L) + Nat.card (ConnectedSets G (L \ {a})) := by
  classical
  let p (S : ConnectedSets G L) := a ∈ S.val
  let er : {S : ConnectedSets G L // p S} ≃ RootedSets G a L :=
    ⟨fun S => ⟨S.val.val,S.val.property.1,S.property,S.val.property.2⟩,
      fun S => ⟨⟨S.val,S.property.1,S.property.2.2⟩,S.property.2.1⟩,fun _ => rfl,fun _ => rfl⟩
  let ea : {S : ConnectedSets G L // ¬ p S} ≃ ConnectedSets G (L \ {a}) :=
    ⟨fun S => ⟨S.val.val,fun x hx => ⟨S.val.property.1 hx,fun he => S.property (show a ∈ S.val.val from (Set.mem_singleton_iff.mp he) ▸ hx)⟩,
        S.val.property.2⟩,
      fun S => ⟨⟨S.val,fun _ h => (S.property.1 h).1,S.property.2⟩,fun h => (S.property.1 h).2 rfl⟩,
      fun _ => rfl,fun _ => rfl⟩
  rw [← Nat.card_congr (Equiv.sumCompl p),Nat.card_sum,Nat.card_congr er,Nat.card_congr ea]

theorem singleton_connected {V : Type*} (G : SimpleGraph V) (a : V) :
    (G.induce ({a} : Set V)).Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).2
  refine ⟨⟨a,rfl⟩,fun u => ?_⟩
  have he : u = (⟨a,rfl⟩ : ({a} : Set V)) := Subtype.ext (Set.mem_singleton_iff.mp u.property)
  rw [he]

def singletonRoot {V : Type*} {G : SimpleGraph V} {a : V} {L : Set V} (ha : a ∈ L) : RootedSets G a L :=
  ⟨{a},Set.singleton_subset_iff.mpr ha,rfl,singleton_connected G a⟩

theorem rooted_pos {V : Type*} [Finite V] {G : SimpleGraph V} {a : V} {L : Set V}
    (ha : a ∈ L) : 0 < Nat.card (RootedSets G a L) :=
  Nat.card_pos_iff.mpr ⟨⟨singletonRoot ha⟩,inferInstance⟩

/-- Total connected induced-set counts across a one-point separation, with the excesses
measuring nontrivial rooted choices on each side. -/
theorem OneCut.total_count {V : Type*} [Finite V] {G : SimpleGraph V} {a : V}
    {L R : Set V} (cut : OneCut G a L R) :
    Nat.card (ConnectedSets G (L ∪ R)) + 1 =
      Nat.card (ConnectedSets G L) + Nat.card (ConnectedSets G R) +
        (Nat.card (RootedSets G a L) - 1) * (Nat.card (RootedSets G a R) - 1) := by
  rw [connected_count_at_cut G a L R (Set.toFinite _) cut.left cut.right (fun _ hu hv => cut.inter hu hv)
    (fun _ _ hu hv h => cut.edge hu hv h), total_eq_rooted_add_avoiding G a L, total_eq_rooted_add_avoiding G a R]
  let s := Nat.card (RootedSets G a L)
  let t := Nat.card (RootedSets G a R)
  have hs : 1 ≤ s := rooted_pos cut.left
  have ht : 1 ≤ t := rooted_pos cut.right
  have he : s*t = (s-1)*(t-1) + (s-1) + (t-1) + 1 := by
    calc
      s*t = ((s-1)+1)*((t-1)+1) := by rw [Nat.sub_add_cancel hs, Nat.sub_add_cancel ht]
      _ = _ := by ring
  change s*t+_+1 = s+_+(t+_)+(s-1)*(t-1)
  omega

/-- Connectivity across a one-point union is equivalent to connectivity of both pieces. -/
theorem OneCut.connected_iff {V : Type*} {G : SimpleGraph V} {a : V} {L R : Set V}
    (cut : OneCut G a L R) :
    (G.induce (L ∪ R)).Connected ↔ (G.induce L).Connected ∧ (G.induce R).Connected := by
  constructor
  · intro h
    have hleft := connected_inter_at_cut (G := G) (R := R) (Set.Subset.rfl : L ∪ R ⊆ L ∪ R)
      (Or.inl cut.left) cut.left (fun _ v hu hv h =>
        (cut.edge hu hv h).imp_right (fun e : v = a => e.symm ▸ cut.left)) h
    have hright := connected_inter_at_cut (G := G) (R := L)
      (fun _ h => h.symm : L ∪ R ⊆ R ∪ L) (Or.inr cut.right) cut.right
      (fun _ v hu hv h => (cut.edge hv hu h.symm).symm.imp_right
        (fun e : v = a => e.symm ▸ cut.right)) h
    have eL : (L ∪ R) ∩ L = L := Set.inter_eq_right.mpr Set.subset_union_left
    have eR : (L ∪ R) ∩ R = R := Set.inter_eq_right.mpr Set.subset_union_right
    rw [eL] at hleft
    rw [eR] at hright
    exact ⟨hleft,hright⟩
  · rintro ⟨hL,hR⟩
    exact connected_union_at_root cut.left cut.right hL hR

/-- Interpret cycle coordinates as vertices of the induced core in the ambient graph. -/
def coreVertex {V W : Type*} {G : SimpleGraph V} {L : Set V} {H : SimpleGraph W}
    (e : G.induce L ≃g H) (x : W) : V := (e.symm x).val

private theorem coreVertex_mem {V W : Type*} {G : SimpleGraph V} {L : Set V}
    {H : SimpleGraph W} (e : G.induce L ≃g H) (x : W) : coreVertex e x ∈ L :=
  (e.symm x).property

private theorem coreVertex_injective {V W : Type*} {G : SimpleGraph V} {L : Set V}
    {H : SimpleGraph W} (e : G.induce L ≃g H) : Function.Injective (coreVertex e) :=
  fun _ _ h => e.symm.injective (Subtype.ext h)

private theorem image_preimage_core {V W : Type*} {G : SimpleGraph V} {L S : Set V}
    {H : SimpleGraph W} (e : G.induce L ≃g H) (hS : S ⊆ L) :
    coreVertex e '' (coreVertex e ⁻¹' S) = S := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact hy
  · intro hx
    refine ⟨e ⟨x,hS hx⟩, ?_, ?_⟩
    · simpa [coreVertex] using hx
    · simp [coreVertex]

private noncomputable def coreInduceIso {V W : Type*} {G : SimpleGraph V} {L : Set V}
    {H : SimpleGraph W} (e : G.induce L ≃g H) (S : Set W) :
    H.induce S ≃g G.induce (coreVertex e '' S) where
  toEquiv := Equiv.Set.image _ S (coreVertex_injective e)
  map_rel_iff' := by
    intro x y
    change (G.induce L).Adj (e.symm x.val) (e.symm y.val) ↔ H.Adj x.val y.val
    exact e.symm.map_adj_iff

/-- Transport of actual marked induced sets through an isomorphism of the induced core. -/
noncomputable def markedCoreEquiv {V W : Type*} {G : SimpleGraph V} {L : Set V}
    {H : SimpleGraph W} (e : G.induce L ≃g H) (M : Set W) :
    MarkedSets G L (coreVertex e '' M) ≃ {S : Set W // M ⊆ S ∧ (H.induce S).Connected} where
  toFun S := ⟨coreVertex e ⁻¹' S.val,
    fun x hx => S.property.2.1 ⟨x,hx,rfl⟩,
    (coreInduceIso e _).connected_iff.mpr (by rw [image_preimage_core e S.property.1]; exact S.property.2.2)⟩
  invFun S := ⟨coreVertex e '' S.val,
    fun _ ⟨x,_,he⟩ => he ▸ coreVertex_mem e x,
    Set.image_mono S.property.1, (coreInduceIso e _).connected_iff.mp S.property.2⟩
  left_inv S := Subtype.ext (image_preimage_core e S.property.1)
  right_inv S := Subtype.ext ((coreVertex_injective e).preimage_image _)

end D5.S3.Combinatorics.Graph.Cactus.MarkedAttachments
