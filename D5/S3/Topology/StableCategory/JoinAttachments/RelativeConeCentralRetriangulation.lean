/- GID: D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeCentralRetriangulation
   generality: G
   mirror-B: D5/B/S3/Topology/StableCategory/JoinAttachments/RelativeConeCentralRetriangulation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The two-arm central retriangulation has an ambient compressed contraction. -/

import D5.S3.Topology.StableCategory.JoinAttachments.RelativeConeFacetAttachment

/-! Omega original. The compressed contraction for the three facet forms of a
two-arm central retriangulation, on the original vertex labels. -/

set_option autoImplicit false

namespace D5.S3.Topology.StableCategory.JoinAttachments.RelativeConeCentralRetriangulation

open D5.S3.Geometry.FiniteRelativeSimplicialCollapse (Fresh)
open RelativeConeCyclicBoundary (dropTwoGreatest)
open RelativeConeDominatedBase (ConeCoverAt)
open RelativeConeFacetAttachment (card_drop_two_greatest compressed)
open RelativeConeFacePartition (upperBaseInclusion)
open RelativeDerivedConeColours (ImagesContiguous)
open Relation (ReflTransGen)
open private mem_dropTwoGreatest from
  D5.S3.Topology.StableCategory.JoinAttachments.RelativeConeCyclicBoundary
open private two_cover_of_compressed_contraction from
  D5.S3.Topology.StableCategory.JoinAttachments.RelativeConeFacetAttachment

noncomputable section

local instance (priority := 2000) (X : Type*) : DecidableEq X := Classical.decEq X

variable {V : Type} [LinearOrder V]
variable {T N : Finset V} {a b z x t₀ : V} {edges : Bool → Finset V → Prop}

/-- The vertices in `N` precede the core `T`, which precedes `z`, then
the two distinct ridge tips `a` and `b`. -/
structure Frame (T N : Finset V) (a b z x : V) : Prop where
  x_mem : x ∈ N
  tips_ne : a ≠ b
  fresh_lt_core : ∀ ⦃v t⦄, v ∈ N → t ∈ T → v < t
  fresh_lt_z : ∀ ⦃v⦄, v ∈ N → v < z
  core_lt_z : ∀ ⦃t⦄, t ∈ T → t < z
  z_lt_a : z < a
  z_lt_b : z < b

/-- Each arm uses two-vertex edges on the fresh vertices and `z`, so each
edge uses a fresh vertex. The two edge families together meet both endpoints. -/
structure ArmEdges (N : Finset V) (z x : V) (edges : Bool → Finset V → Prop) : Prop where
  card : ∀ ⦃i e⦄, edges i e → e.card = 2
  support : ∀ ⦃i e⦄, edges i e → e ⊆ insert z N
  meets_z : ∃ i e, edges i e ∧ z ∈ e
  meets_x : ∃ i e, edges i e ∧ x ∈ e

/-- The false arm uses the ridge with tip `b`, and the true arm the ridge with tip `a`. -/
def ridgeTip (a b : V) : Bool → V
  | false => b
  | true => a

/-- The unaffected core, central cones, and arm joins generate the facet family. -/
inductive Facet (T : Finset V) (a b z x : V) (edges : Bool → Finset V → Prop) :
    Finset V → Prop
  | core {t : V} (ht : t ∈ T) : Facet T a b z x edges (insert a (insert b (insert z (T.erase t))))
  | central {t : V} (ht : t ∈ T) :
      Facet T a b z x edges (insert a (insert b (insert x (T.erase t))))
  | arm {i : Bool} {e : Finset V} {u : V} (he : edges i e) (hu : u ∈ insert (ridgeTip a b i) T) :
      Facet T a b z x edges (((insert (ridgeTip a b i) T).erase u) ∪ e)

/-- The complex of all nonempty subfaces of the three facet forms. -/
def complex (T : Finset V) (a b z x : V) (edges : Bool → Finset V → Prop) :
    PreAbstractSimplicialComplex V where
  faces := {s | s.Nonempty ∧ ∃ G, Facet T a b z x edges G ∧ s ⊆ G}
  isRelLowerSet_faces := by
    rintro s ⟨hs, G, hG, hsub⟩
    exact ⟨hs, fun _ hts ht => ⟨ht, G, hG, hts.trans hsub⟩⟩

private theorem Frame.z_lt_tip (h : Frame T N a b z x) (i : Bool) :
    z < ridgeTip a b i := by
  cases i
  · exact h.z_lt_b
  · exact h.z_lt_a

private theorem lt_tip_of_mem_insert_z {S : Finset V} {c v : V}
    (hS : ∀ ⦃w⦄, w ∈ S → w < z) (hc : z < c) (hv : v ∈ insert z S) : v < c := by
  rcases Finset.mem_insert.mp hv with rfl | hv
  · exact hc
  · exact (hS hv).trans hc

private theorem edge_le_z (h : Frame T N a b z x) (path : ArmEdges N z x edges)
    {i : Bool} {e : Finset V} (he : edges i e) {v : V} (hv : v ∈ e) : v ≤ z := by
  rcases Finset.mem_insert.mp (path.support he hv) with rfl | hv
  · exact le_rfl
  · exact (h.fresh_lt_z hv).le

private theorem Frame.tip_notMem (h : Frame T N a b z x) (i : Bool) :
    ridgeTip a b i ∉ T :=
  fun hv => (h.core_lt_z hv).asymm (h.z_lt_tip i)

private theorem card_insert_tips {S : Finset V} (hab : a ≠ b)
    (ha : ∀ ⦃v⦄, v ∈ S → v < a) (hb : ∀ ⦃v⦄, v ∈ S → v < b) :
    (insert a (insert b S)).card = S.card + 2 := by
  have hbS : b ∉ S := fun hv => (lt_irrefl b) (hb hv)
  have haS : a ∉ insert b S := by
    simp only [Finset.mem_insert, not_or]
    exact ⟨hab, fun hv => (lt_irrefl a) (ha hv)⟩
  rw [Finset.card_insert_of_notMem haS, Finset.card_insert_of_notMem hbS]

private theorem drop_insert_tips {S : Finset V} (hab : a ≠ b)
    (ha : ∀ ⦃v⦄, v ∈ S → v < a) (hb : ∀ ⦃v⦄, v ∈ S → v < b) :
    dropTwoGreatest (insert a (insert b S)) = S := by
  have subset : S ⊆ dropTwoGreatest (insert a (insert b S)) := by
    intro v hv
    refine mem_dropTwoGreatest.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hv), ?_⟩
    rcases lt_or_gt_of_ne hab with h | h
    · exact ⟨a, Finset.mem_insert_self _ _, b,
        Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), ha hv, h⟩
    · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), a,
        Finset.mem_insert_self _ _, hb hv, h⟩
  apply (Finset.eq_of_subset_of_card_le subset ?_).symm
  rw [card_drop_two_greatest, card_insert_tips hab ha hb, Nat.add_sub_cancel]

private theorem core_lt_tips {t : V} (h : Frame T N a b z x) {v : V}
    (hv : v ∈ insert z (T.erase t)) : v < a ∧ v < b :=
  ⟨lt_tip_of_mem_insert_z (fun _ hw => h.core_lt_z (Finset.mem_of_mem_erase hw)) h.z_lt_a hv,
    lt_tip_of_mem_insert_z (fun _ hw => h.core_lt_z (Finset.mem_of_mem_erase hw)) h.z_lt_b hv⟩

private theorem central_lt_tips {t : V} (h : Frame T N a b z x) {v : V}
    (hv : v ∈ insert x (T.erase t)) : v < a ∧ v < b := by
  have hvz : v < z := by
    rcases Finset.mem_insert.mp hv with rfl | hv
    · exact h.fresh_lt_z h.x_mem
    · exact h.core_lt_z (Finset.mem_of_mem_erase hv)
  exact ⟨hvz.trans h.z_lt_a, hvz.trans h.z_lt_b⟩

/-- All three forms have the same rank, including the arm facets with a core vertex erased. -/
theorem facet_card (h : Frame T N a b z x) (path : ArmEdges N z x edges)
    {G : Finset V} (hG : Facet T a b z x edges G) : G.card = T.card + 2 := by
  cases hG with
  | core ht =>
    rw [card_insert_tips h.tips_ne (fun _ hv => (core_lt_tips h hv).1)
      (fun _ hv => (core_lt_tips h hv).2), Finset.card_insert_of_notMem (fun hv =>
        (lt_irrefl z) (h.core_lt_z (Finset.mem_of_mem_erase hv))),
      Finset.card_erase_of_mem ht, Nat.sub_add_cancel (Finset.card_pos.mpr ⟨_, ht⟩)]
  | central ht =>
    rw [card_insert_tips h.tips_ne (fun _ hv => (central_lt_tips h hv).1)
      (fun _ hv => (central_lt_tips h hv).2), Finset.card_insert_of_notMem (fun hv =>
        (lt_irrefl x) (h.fresh_lt_core h.x_mem (Finset.mem_of_mem_erase hv))),
      Finset.card_erase_of_mem ht, Nat.sub_add_cancel (Finset.card_pos.mpr ⟨_, ht⟩)]
  | @arm i e u he hu =>
    have separate : Disjoint ((insert (ridgeTip a b i) T).erase u) e := by
      apply Finset.disjoint_left.mpr
      intro v hv hve
      rcases Finset.mem_insert.mp (Finset.mem_of_mem_erase hv) with rfl | hv
      · exact (not_le_of_gt (h.z_lt_tip i)) (edge_le_z h path he hve)
      · rcases Finset.mem_insert.mp (path.support he hve) with rfl | hnew
        · exact (lt_irrefl _) (h.core_lt_z hv)
        · exact (lt_irrefl v) (h.fresh_lt_core hnew hv)
    rw [Finset.card_union_of_disjoint separate, Finset.card_erase_of_mem hu,
      Finset.card_insert_of_notMem (h.tip_notMem i), Nat.add_sub_cancel, path.card he]

private theorem arm_comparison (h : Frame T N a b z x) {i : Bool} {e : Finset V}
    (he : edges i e) : Facet T a b z x edges (T ∪ e) := by
  simpa only [Finset.erase_insert (h.tip_notMem i)] using
    (Facet.arm (T := T) (a := a) (b := b) (z := z) (x := x)
      he (Finset.mem_insert_self (ridgeTip a b i) T))

private theorem drop_arm_subset (h : Frame T N a b z x) (path : ArmEdges N z x edges)
    {i : Bool} {e : Finset V} (he : edges i e) (u : V) :
    dropTwoGreatest (((insert (ridgeTip a b i) T).erase u) ∪ e) ⊆ T ∪ (e ∩ N) := by
  -- Only the current ridge tip can be above z, so z has too few strict successors.
  have above_z {v : V} (hv : v ∈ ((insert (ridgeTip a b i) T).erase u) ∪ e)
      (hzv : z < v) : v = ridgeTip a b i := by
    rcases Finset.mem_union.mp hv with hv | hv
    · exact (Finset.mem_insert.mp (Finset.mem_of_mem_erase hv)).resolve_right
        (fun hvT => hzv.asymm (h.core_lt_z hvT))
    · exact (not_le_of_gt hzv (edge_le_z h path he hv)).elim
  intro v hv
  obtain ⟨hvG, p, hp, q, hq, hvp, hpq⟩ := mem_dropTwoGreatest.mp hv
  have hvz : v < z := by
    by_contra! hzv
    have same : p = q :=
      (above_z hp (hzv.trans_lt hvp)).trans (above_z hq ((hzv.trans_lt hvp).trans hpq)).symm
    exact hpq.ne same
  rcases Finset.mem_union.mp hvG with hvG | hve
  · exact Finset.mem_union_left _ ((Finset.mem_insert.mp (Finset.mem_of_mem_erase hvG)).resolve_left
      (fun heq => hvz.asymm (heq ▸ h.z_lt_tip i)))
  · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hve,
      (Finset.mem_insert.mp (path.support he hve)).resolve_left (fun heq => hvz.ne heq)⟩)

private theorem insert_z_face (h : Frame T N a b z x) (path : ArmEdges N z x edges) :
    insert z T ∈ complex T a b z x edges := by
  obtain ⟨i, e, he, hz⟩ := path.meets_z
  exact ⟨Finset.insert_nonempty _ _, T ∪ e, arm_comparison h he, Finset.insert_subset_iff.mpr
    ⟨Finset.mem_union_right _ hz, Finset.subset_union_left⟩⟩

/-- Simultaneously move all fresh vertices to the chosen vertex of the core. -/
def fold (N : Finset V) (t₀ v : V) : V := if v ∈ N then t₀ else v

/-- A comparison facet carries the compressed vertices and the entire core.
The vertex support also records where the fold can land. -/
private theorem drop_carrier (h : Frame T N a b z x) (path : ArmEdges N z x edges)
    {G : Finset V} (hG : Facet T a b z x edges G) :
    ∃ H, Facet T a b z x edges H ∧ T ⊆ H ∧
      dropTwoGreatest G ⊆ H ∧ dropTwoGreatest G ⊆ insert z T ∪ N := by
  cases hG with
  | @core t ht =>
    rw [drop_insert_tips h.tips_ne (fun _ hv => (core_lt_tips h hv).1)
      (fun _ hv => (core_lt_tips h hv).2)]
    obtain ⟨_, H, hH, hsub⟩ := insert_z_face h path
    have hcore := Finset.insert_subset_insert z (Finset.erase_subset t T)
    exact ⟨H, hH, (Finset.subset_insert _ _).trans hsub, hcore.trans hsub,
      hcore.trans Finset.subset_union_left⟩
  | @central t ht =>
    rw [drop_insert_tips h.tips_ne (fun _ hv => (central_lt_tips h hv).1)
      (fun _ hv => (central_lt_tips h hv).2)]
    obtain ⟨i, e, he, hx⟩ := path.meets_x
    have hsub : T.erase t ⊆ T := Finset.erase_subset _ _
    exact ⟨T ∪ e, arm_comparison h he, Finset.subset_union_left,
      Finset.insert_subset_iff.mpr
        ⟨Finset.mem_union_right _ hx, hsub.trans Finset.subset_union_left⟩,
      Finset.insert_subset_iff.mpr ⟨Finset.mem_union_right _ h.x_mem,
        hsub.trans ((Finset.subset_insert _ _).trans Finset.subset_union_left)⟩⟩
  | @arm i e u he hu =>
    have hsub := drop_arm_subset h path he u
    exact ⟨T ∪ e, arm_comparison h he, Finset.subset_union_left,
      hsub.trans (Finset.union_subset_union (fun _ hv => hv) Finset.inter_subset_left),
      hsub.trans (Finset.union_subset_union (Finset.subset_insert _ _) Finset.inter_subset_right)⟩

/-- The two explicit ambient contiguities on the original base. The second
step sends the entire first image to the constant map at `z`. -/
theorem compressed_fold (h : Frame T N a b z x) (path : ArmEdges N z x edges) (ht₀ : t₀ ∈ T) :
    let K := complex T a b z x edges
    let A := compressed (T.card + 2) K
    ImagesContiguous A K id (fold N t₀) ∧ ImagesContiguous A K (fold N t₀) (fun _ => z) := by
  let K := complex T a b z x edges
  let A := compressed (T.card + 2) K
  change ImagesContiguous A K id (fold N t₀) ∧ ImagesContiguous A K (fold N t₀) (fun _ => z)
  have carrier {s : Finset V} (hs : s ∈ A) :
      ∃ H, Facet T a b z x edges H ∧ T ⊆ H ∧ s ⊆ H ∧ s ⊆ insert z T ∪ N := by
    obtain ⟨_, G, ⟨_, F, hF, hGF⟩, hG, hdrop⟩ := hs
    have same : G = F :=
      Finset.eq_of_subset_of_card_le hGF ((facet_card h path hF).trans hG.symm).le
    subst G
    obtain ⟨H, hH, hTH, hFH, hFN⟩ := drop_carrier h path hF
    exact ⟨H, hH, hTH, hdrop.trans hFH, hdrop.trans hFN⟩
  have mem_fold {v : V} {S : Finset V} (hT : T ⊆ S) (hv : v ∈ S ∪ N) :
      fold N t₀ v ∈ S := by
    by_cases hN : v ∈ N
    · simpa only [fold, ite_eq_left hN] using hT ht₀
    · simpa only [fold, ite_eq_right hN] using (Finset.mem_union.mp hv).resolve_right hN
  constructor
  · intro s hs
    obtain ⟨H, hH, hTH, hSH, _⟩ := carrier hs
    rw [Finset.image_id]
    exact ⟨hs.1.mono Finset.subset_union_left, H, hH, Finset.union_subset hSH
      (Finset.image_subset_iff.mpr fun v hv => mem_fold hTH (Finset.mem_union_left _ (hSH hv)))⟩
  · intro s hs
    obtain ⟨_, _, _, _, hSN⟩ := carrier hs
    rw [Finset.image_const hs.1]
    exact (K.isRelLowerSet_faces (insert_z_face h path)).2
      (Finset.union_subset (Finset.image_subset_iff.mpr fun _ hv =>
        mem_fold (Finset.subset_insert _ _) (hSN hv))
        (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)))
      ((hs.1.image _).mono Finset.subset_union_left)

/-- The compressed faces contract in the ambient two-arm complex. -/
theorem compressed_contracts (h : Frame T N a b z x) (path : ArmEdges N z x edges) (ht₀ : t₀ ∈ T) :
    let K := complex T a b z x edges
    ReflTransGen (ImagesContiguous (compressed (T.card + 2) K) K) id (fun _ => z) :=
  let steps := compressed_fold h path ht₀
  (ReflTransGen.single steps.1).tail steps.2

/-- The relative derived cone over the original complex has a stable two-cover. -/
theorem two_cover [Fintype V] {o : V} (h : Frame T N a b z x) (path : ArmEdges N z x edges)
    (ht₀ : t₀ ∈ T) (fresh : Fresh o (complex T a b z x edges)) :
    ∃ depth : ℕ, ConeCoverAt o (complex T a b z x edges) (depth + 2) 2 := by
  apply two_cover_of_compressed_contraction fresh _ _ (compressed_contracts h path ht₀)
  · intro s
    obtain ⟨hn, G, hG, hsub⟩ := (upperBaseInclusion _ s).property
    exact ⟨G, ⟨hn.mono hsub, G, hG, Finset.Subset.rfl⟩, facet_card h path hG, hsub⟩
  · exact ((complex T a b z x edges).isRelLowerSet_faces (insert_z_face h path)).2
      (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)) (Finset.singleton_nonempty _)

end

run_cmd do
  for decl in [``facet_card, ``compressed_fold, ``compressed_contracts, ``two_cover] do
    let axioms ← Lean.collectAxioms decl
    unless axioms.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError "Unexpected axioms for {decl}: {axioms}"
    Lean.logInfo m!"Axiom audit for {decl}: {axioms}"

end D5.S3.Topology.StableCategory.JoinAttachments.RelativeConeCentralRetriangulation
