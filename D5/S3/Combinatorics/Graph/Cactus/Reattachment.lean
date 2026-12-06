/- GID: D5/S3/Combinatorics/Graph/Cactus/Reattachment
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Cactus/Reattachment
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected]
   utility: none
   digest: Moving a branch to a best root strictly improves the count. -/

import D5.S3.Combinatorics.Graph.Cactus.MarkedAttachments
import D5.S3.Combinatorics.Graph.Cactus.CycleGraft
import D5.S3.Combinatorics.Graph.Cactus.CycleEdgeFamilies

/-! # Strict branch reattachment

Moving a branch to a maximum rooted-count vertex strictly increases the total when the old root differs and the branch is nontrivial.
This contributes to the maximum direction of §5.3(3) in
https://arxiv.org/pdf/2612.02504v1#page=17.
Lemma 32 gives the total-count comparison.
See `Library/Combinatorics/alghafridossouolory2026connectedsets.md`.

admission_basis: escape-witness.
-/

set_option autoImplicit false

open SimpleGraph
open D5.S3.Combinatorics.Graph.Cactus
open CycleGraft MarkedAttachments CycleEdgeFamilies

namespace D5.S3.Combinatorics.Graph.Cactus.Reattachment

variable {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
variable {a r : V} {L R : Set V}

noncomputable abbrev total (G : SimpleGraph V) (U : Set V := Set.univ) := Nat.card (ConnectedSets G U)
noncomputable abbrev rooted (G : SimpleGraph V) (a : V) (U : Set V := Set.univ) := Nat.card (RootedSets G a U)
noncomputable abbrev joint (G : SimpleGraph V) (a r : V) (U : Set V) :=
  Nat.card (MarkedSets G U (insert a {r}))

noncomputable def movedSide (a r : V) (R : Set V) : Set V := by
  classical
  exact (Equiv.swap a r) ⁻¹' R

noncomputable def move (G : SimpleGraph V) (a r : V) (L R : Set V) : SimpleGraph V := by
  classical
  exact {
    Adj := fun u v => (u ∈ L ∧ v ∈ L ∧ G.Adj u v) ∨
      (u ∈ movedSide a r R ∧ v ∈ movedSide a r R ∧
        G.Adj (Equiv.swap a r u) (Equiv.swap a r v))
    symm := ⟨fun _ _ h => h.imp (fun h => ⟨h.2.1,h.1,h.2.2.symm⟩)
      (fun h => ⟨h.2.1,h.1,h.2.2.symm⟩)⟩
    loopless := ⟨fun u h => h.elim (fun h => G.loopless.irrefl u h.2.2)
      (fun h => G.loopless.irrefl _ h.2.2)⟩ }

section Move
open scoped Classical

private theorem moved_mem (u : V) :
    u ∈ movedSide a r R ↔ Equiv.swap a r u ∈ R := Iff.rfl

theorem move_cover (cut : OneCut G a L R) (hcover : L ∪ R = Set.univ) (hr : r ∈ L) :
    L ∪ movedSide a r R = Set.univ := by
  apply Set.eq_univ_of_forall
  intro u
  by_cases hu : u ∈ L
  · exact Or.inl hu
  · have hR : u ∈ R := ((Set.eq_univ_iff_forall.mp hcover) u).resolve_left hu
    exact Or.inr ((moved_mem u).2 (by
      simpa [Equiv.swap_apply_of_ne_of_ne (ne_of_mem_of_not_mem cut.left hu).symm
        (ne_of_mem_of_not_mem hr hu).symm] using hR))

theorem move_cut (cut : OneCut G a L R) (hr : r ∈ L) :
    OneCut (move G a r L R) r L (movedSide a r R) := by
  have hinter {u : V} (hu : u ∈ L) (hR : u ∈ movedSide a r R) : u = r := by
    apply (Equiv.swap a r).injective
    rw [Equiv.swap_apply_right]
    apply cut.inter _ ((moved_mem u).1 hR)
    by_cases ha : u = a
    · simpa [ha] using hr
    by_cases hu' : u = r
    · simpa [hu'] using cut.left
    simpa [Equiv.swap_apply_of_ne_of_ne ha hu'] using hu
  exact ⟨hr,(moved_mem r).2 (by simpa using cut.right),(fun _ hu hv => hinter hu hv),
    fun _ _ hu hv h => h.elim (fun h => Or.inr (hinter h.2.1 hv))
      (fun h => Or.inl (hinter hu h.1))⟩

noncomputable def move_leftIso (cut : OneCut G a L R) (hr : r ∈ L) :
    G.induce L ≃g (move G a r L R).induce L where
  toEquiv := Equiv.refl _
  map_rel_iff' := by
    intro u v
    change (move G a r L R).Adj u.val v.val ↔ G.Adj u.val v.val
    constructor
    · intro h
      rcases h with h | h
      · exact h.2.2
      · exact (h.2.2.ne (congrArg (Equiv.swap a r) (show (u : V) = (v : V) from
          ((move_cut cut hr).inter u.property h.1).trans
            ((move_cut cut hr).inter v.property h.2.1).symm))).elim
    · intro h
      exact Or.inl ⟨u.property,v.property,h⟩

noncomputable def move_rightIso (cut : OneCut G a L R) (hr : r ∈ L) :
    G.induce R ≃g (move G a r L R).induce (movedSide a r R) where
  toEquiv := {
    toFun := fun u => ⟨Equiv.swap a r u,(moved_mem _).2 (by simp)⟩
    invFun := fun u => ⟨Equiv.swap a r u,(moved_mem _).1 u.property⟩
    left_inv := fun u => Subtype.ext (Equiv.swap_apply_self _ _ _)
    right_inv := fun u => Subtype.ext (Equiv.swap_apply_self _ _ _) }
  map_rel_iff' := by
    intro u v
    let s := Equiv.swap a r
    have hu : s u ∈ movedSide a r R := (moved_mem _).2 (by simp [s])
    have hv : s v ∈ movedSide a r R := (moved_mem _).2 (by simp [s])
    change (move G a r L R).Adj (s u) (s v) ↔ G.Adj u.val v.val
    constructor
    · intro h
      rcases h with h | h
      · exact (h.2.2.ne (((move_cut cut hr).inter h.1 hu).trans
          ((move_cut cut hr).inter h.2.1 hv).symm)).elim
      · simpa [s] using h.2.2
    · intro h
      exact Or.inr ⟨hu,hv,by simpa [s] using h⟩

theorem move_preserves [Finite V] (cut : OneCut G a L R) (hr : r ∈ L)
    (hcover : L ∪ R = Set.univ) :
    let H := move G a r L R
    (G.Connected ↔ H.Connected) ∧ (EdgeCactus G ↔ EdgeCactus H) ∧
      ∀ k, (cyclesOfLength G k).ncard = (cyclesOfLength H k).ncard := by
  dsimp only
  have c' := move_cut cut hr
  have U' := move_cover cut hcover hr
  let eL := move_leftIso cut hr
  let eR := move_rightIso cut hr
  refine ⟨?_,?_,fun k => ?_⟩
  · have h₁ := cut.connected_iff
    have h₂ := c'.connected_iff
    rw [hcover, G.induceUnivIso.connected_iff] at h₁
    rw [U', (move G a r L R).induceUnivIso.connected_iff] at h₂
    exact h₁.trans ((and_congr eL.connected_iff eR.connected_iff).trans h₂.symm)
  · rw [edgeCactus_at_cut cut hcover,edgeCactus_at_cut c' U',
      edgeCactus_iso eL,edgeCactus_iso eR]
  · rw [cycle_count_at_cut cut hcover k,cycle_count_at_cut c' U' k,
      cycle_count_iso eL,cycle_count_iso eR]

end Move

theorem marked_iso {U : Set V} {U' : Set W}
    (e : G.induce U ≃g G'.induce U') (M : Set U) :
    Nat.card (MarkedSets G U (Subtype.val '' M)) =
      Nat.card (MarkedSets G' U' ((fun x : U => (e x).val) '' M)) :=
  (Nat.card_congr (markedCoreEquiv (SimpleGraph.Iso.refl : G.induce U ≃g G.induce U) M)).trans
    (Nat.card_congr (markedCoreEquiv e.symm M)).symm

private theorem marked_empty {T : Type*} (K : SimpleGraph T) (S : Set T) :
    Nat.card (MarkedSets K S ∅) = total K S :=
  Nat.card_congr (Equiv.subtypeEquivRight fun S => by simp)

theorem total_iso {U : Set V} {U' : Set W} (e : G.induce U ≃g G'.induce U') :
    total G U = total G' U' := by
  simpa only [Set.image_empty,marked_empty] using marked_iso e ∅

theorem rooted_iso {U : Set V} {U' : Set W} (e : G.induce U ≃g G'.induce U') (x : U) :
    rooted G x.val U = rooted G' (e x).val U' := by
  simpa only [Set.image_singleton,card_marked_root] using marked_iso e {x}

theorem rooted_mul (cut : OneCut G a L R) :
    rooted G a (L ∪ R) = rooted G a L * rooted G a R :=
  rooted_count_at_cut G a L R cut.left cut.right (fun _ hu hv => cut.inter hu hv) (fun _ _ hu hv h => cut.edge hu hv h)

theorem rooted_add [Finite V] (cut : OneCut G a L R) (hr : r ∈ L) :
    rooted G r (L ∪ R) = rooted G r L + (rooted G a R - 1) * joint G a r L := by
  simpa only [card_marked_root] using cut.marked_count (Set.singleton_subset_iff.mpr hr)
    (Set.singleton_nonempty r)

theorem joint_lt_rooted [Finite V] (ha : a ∈ L) (hne : a ≠ r) :
    joint G a r L < rooted G a L := by
  let f : MarkedSets G L (insert a {r}) → RootedSets G a L := fun S =>
    ⟨S.val,S.property.1,S.property.2.1 (Set.mem_insert _ _),S.property.2.2⟩
  classical
  let := Fintype.ofFinite (MarkedSets G L (insert a {r}))
  let := Fintype.ofFinite (RootedSets G a L)
  rw [joint,rooted,Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  apply Fintype.card_lt_of_injective_not_surjective f
  · intro S T h
    exact Subtype.ext (congrArg (fun t : RootedSets G a L => t.val) h)
  · intro h
    obtain ⟨S,hS⟩ := h (singletonRoot ha : RootedSets G a L)
    have he : S.val = {a} := congrArg Subtype.val hS
    exact hne ((Set.mem_singleton_iff.mp (he ▸ S.property.2.1 (by simp))).symm)

theorem one_lt_rooted [Finite V] (ha : a ∈ L) (hc : (G.induce L).Connected)
    {b : V} (hb : b ∈ L) (hne : b ≠ a) : 1 < rooted G a L := by
  let f : Bool → RootedSets G a L := fun b =>
    if b then ⟨L,Set.Subset.rfl,ha,hc⟩ else singletonRoot ha
  have hf : Function.Injective f := by
    intro x y h
    have hp : L ≠ {a} := fun he => hne (Set.mem_singleton_iff.mp (he ▸ hb))
    cases x <;> cases y <;> simp_all [f,singletonRoot,Subtype.mk.injEq]
  have h := Nat.card_le_card_of_injective f hf
  simp at h
  exact h

open scoped Classical in
theorem move_counts [Finite V] (cut : OneCut G a L R)
    (hr : r ∈ L) (hcover : L ∪ R = Set.univ) :
    let H := move G a r L R
    let v := rooted G a R - 1
    total H + v * rooted G a L = total G + v * rooted G r L ∧
      rooted H r = rooted G a R * rooted G r L ∧
      rooted G r = rooted G r L + v * joint G a r L := by
  dsimp only
  have c' := move_cut cut hr
  have U' := move_cover cut hcover hr
  have hL := total_iso (move_leftIso cut hr)
  have hR := total_iso (move_rightIso cut hr)
  have hrootL : rooted G r L = rooted (move G a r L R) r L :=
    rooted_iso (move_leftIso cut hr) ⟨r,hr⟩
  have hrootR : rooted G a R = rooted (move G a r L R) r (movedSide a r R) := by
    simpa [move_rightIso] using rooted_iso (move_rightIso cut hr) ⟨a,cut.right⟩
  refine ⟨?_,?_,?_⟩
  · have h₁ := cut.total_count
    have h₂ := c'.total_count
    rw [hcover] at h₁
    rw [U'] at h₂
    change total G + 1 = total G L + total G R +
      (rooted G a L - 1) * (rooted G a R - 1) at h₁
    change total (move G a r L R) + 1 =
      total (move G a r L R) L + total (move G a r L R) (movedSide a r R) +
      (rooted (move G a r L R) r L - 1) *
        (rooted (move G a r L R) r (movedSide a r R) - 1) at h₂
    rw [← hL,← hR,← hrootL,← hrootR] at h₂
    have shift (s : ℕ) (hs : 1 ≤ s) (v : ℕ) : v * s = (s-1)*v + v := by
      conv_lhs => rw [← Nat.sub_add_cancel hs]
      ring
    have hxa : 1 ≤ rooted G a L := rooted_pos cut.left
    have hyr : 1 ≤ rooted G r L := rooted_pos hr
    rw [shift _ hxa _, shift _ hyr _]
    omega
  · rw [← U', rooted_mul c',← hrootL,← hrootR,Nat.mul_comm]
  · simpa only [hcover] using rooted_add cut hr

theorem move_strict [Finite V] (cut : OneCut G a L R) (hr : r ∈ L)
    (hcover : L ∪ R = Set.univ) (hne : a ≠ r) (hbranch : 1 < rooted G a R)
    (hmax : rooted G a ≤ rooted G r) :
    total G < total (move G a r L R) ∧
      rooted G r < rooted (move G a r L R) r := by
  have ⟨hN,hnew,hold⟩ := move_counts cut hr hcover
  have ha := rooted_mul cut
  rw [hcover] at ha
  have hz := joint_lt_rooted (G := G) cut.left hne
  have hv : 0 < rooted G a R - 1 := by omega
  have hm := Nat.mul_lt_mul_of_pos_left hz hv
  have he (t : ℕ) : rooted G a R * t = t + (rooted G a R - 1)*t := by
    have hs : 1 ≤ rooted G a R := by omega
    conv_lhs => rw [← Nat.sub_add_cancel hs]
    ring
  rw [ha, Nat.mul_comm (rooted G a L), he, hold] at hmax
  have hxy : rooted G a L < rooted G r L := by omega
  have hzr : joint G a r L < rooted G r L := hz.trans hxy
  have hgain := Nat.mul_lt_mul_of_pos_left hxy hv
  have hrgain := Nat.mul_lt_mul_of_pos_left hzr hv
  rw [hnew, he, hold]
  omega

theorem reattachment_rooted_gain [Finite V] {a r : V} {L R : Set V}
    (cut : OneCut G a L R) (hr : r ∈ L) (hcover : L ∪ R = Set.univ) :
    rooted (move G a r L R) r - rooted G r =
      (rooted G a R - 1) * (rooted G r L - joint G a r L) := by
  obtain ⟨_,hnew,hold⟩ := move_counts cut hr hcover
  have hpos : 1 ≤ rooted G a R := rooted_pos cut.right
  have he : rooted G a R * rooted G r L =
      rooted G r L + (rooted G a R - 1) * rooted G r L := by
    conv_lhs => rw [← Nat.sub_add_cancel hpos]
    ring
  rw [hnew,hold,he,Nat.mul_sub]
  omega

end D5.S3.Combinatorics.Graph.Cactus.Reattachment
