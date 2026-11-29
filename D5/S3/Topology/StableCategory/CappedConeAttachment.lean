/- GID: D5/S3/Topology/StableCategory/CappedConeAttachment
   generality: G
   mirror-B: D5/B/S3/Topology/StableCategory/CappedConeAttachment
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Carry a categorical red and blue partition over a capped cone glued on a simplex. -/

import D5.S3.Topology.StableCategory.DynamicConeTrace
import D5.S3.Topology.StableCategory.MixedSimplexChart
import D5.S3.Topology.StableCategory.RelativeRedContraction

/-! Blue traces through a simplex bridge and its attached core cone. -/

set_option autoImplicit false

namespace D5.S3.Topology.StableCategory.BridgeCoreColour

open BarycentricGraphDistance (Face)
open ConnectedCategoryGraft (Categorical)
open FacetClusterFold (facesIn)
open MixedSimplexChart (simplex)
open DynamicConeTrace (trace extendedBlue)

private theorem blue_in_union {V : Type} [DecidableEq V]
    {A R C : PreAbstractSimplicialComplex V} {W : Finset V} {b : V}
    {Blue : Set (Face A)} (held : Blue ⊆ facesIn A R) :
    extendedBlue R C W b Blue ⊆ facesIn A (R ⊔ C) :=
  fun _ h => h.elim (fun hn => Or.inl (held hn)) (fun hn => Or.inr hn.1)

private theorem categorical_bridge {V : Type} [DecidableEq V]
    {A R Core : PreAbstractSimplicialComplex V} (I : Finset V) (v b : V)
    (hI : I ∈ R) (hb : b ∈ I) (hv : ({v} : Finset V) ∉ R)
    (bridgeIn : simplex (insert v I) ≤ A) (coreIn : Core ≤ A)
    (coreCone : ∀ F ∈ Core, insert b F ∈ Core)
    (oldCore : ∀ x : V, ({x} : Finset V) ∈ R → ({x} : Finset V) ∈ Core → x ∈ I)
    (oldBlue : Set (Face A)) (oldLower : IsLowerSet oldBlue)
    (oldIn : oldBlue ⊆ facesIn A R) (oldCat : Categorical oldBlue)
    (singleBlue : ∀ s : Face A, s.val ∈ R → s.val.card = 1 → s ∈ oldBlue) :
    let Q := insert v I
    let P := R ⊔ (Core ⊔ simplex Q)
    ∃ Blue : Set (Face A), IsLowerSet Blue ∧ Categorical Blue ∧
      Blue ⊆ facesIn A P ∧ Blue ∩ facesIn A R = oldBlue ∧
      (∀ s : Face A, s.val ∈ P → s.val ∉ R → Disjoint s.val I → s ∈ Blue) ∧
      (∀ gate : Face A, gate.val = I → gate ∈ oldBlue →
        facesIn A P \ facesIn A R ⊆ Blue) ∧
      (∀ s : Face A, s.val ∈ P → s.val.card = 1 → s ∈ Blue) := by
  classical
  dsimp only
  let Q := insert v I
  let C := simplex Q
  let R1 := R ⊔ C
  let C2 := Core ⊔ C
  let P := R ⊔ C2
  let Blue1 := extendedBlue R C I b oldBlue
  let Blue2 := extendedBlue R1 C2 Q b Blue1
  have hIQ : I ⊆ Q := Finset.subset_insert _ _
  have hbQ : b ∈ Q := hIQ hb
  have memC {s : Finset V} (hne : s.Nonempty) (hs : s ⊆ Q) : s ∈ C := ⟨hne, hs⟩
  have h1share (x : V) (hxR : ({x} : Finset V) ∈ R) (hxC : ({x} : Finset V) ∈ C) :
      x ∈ I := by
    rcases Finset.mem_insert.mp ((show ({x} : Finset V) ⊆ Q from hxC.2)
      (Finset.mem_singleton_self x)) with rfl | hx
    · exact (hv hxR).elim
    · exact hx
  have h1cone (F : Finset V) (hF : F ∈ C) : insert b F ∈ C :=
    memC ⟨b, Finset.mem_insert_self _ _⟩
      (Finset.insert_subset_iff.mpr ⟨hbQ, hF.2⟩)
  have h1 := DynamicConeTrace.dynamic_extension bridgeIn I b hb h1share h1cone
    oldBlue oldIn oldLower
  have hblue1In : Blue1 ⊆ facesIn A R1 := blue_in_union oldIn
  have hblue1 : Categorical Blue1 := h1.2.2.2.2.1 oldCat
  have h2share (x : V) (hxR : ({x} : Finset V) ∈ R1) (hxC : ({x} : Finset V) ∈ C2) :
      x ∈ Q := by
    rcases hxR with hxR | hxR
    · rcases hxC with hxC | hxC
      · exact hIQ (oldCore x hxR hxC)
      · exact hxC.2 (Finset.mem_singleton_self x)
    · exact hxR.2 (Finset.mem_singleton_self x)
  have h2cone (F : Finset V) (hF : F ∈ C2) : insert b F ∈ C2 :=
    hF.elim (fun h => Or.inl (coreCone F h)) (fun h => Or.inr (h1cone F h))
  have h2 := DynamicConeTrace.dynamic_extension (sup_le coreIn bridgeIn)
    Q b hbQ h2share h2cone Blue1 hblue1In h1.1
  have hu : R1 ⊔ C2 = P := by
    dsimp [R1, C2, P]
    simp only [sup_assoc, sup_left_comm, sup_idem]
  have hblue2In : Blue2 ⊆ facesIn A P := hu ▸ blue_in_union hblue1In
  have retain1 (s : Face A) (hs : s ∈ oldBlue) : s ∈ Blue1 := Or.inl hs
  have retain2 (s : Face A) (hs : s ∈ Blue1) : s ∈ Blue2 := Or.inl hs
  have restrict2 : Blue2 ∩ facesIn A R = oldBlue := by
    ext s
    constructor
    · rintro ⟨hs, hR⟩
      have hR1 : s.val ∈ R1 := Or.inl hR
      have hs1 : s ∈ Blue1 := h2.2.1 ▸ ⟨hs, hR1⟩
      exact h1.2.1 ▸ ⟨hs1, hR⟩
    · intro hs
      exact ⟨retain2 s (retain1 s hs), oldIn hs⟩
  have oneR : ({b} : Finset V) ∈ R :=
    (R.isRelLowerSet_faces hI).2 (Finset.singleton_subset_iff.mpr hb)
      (Finset.singleton_nonempty _)
  let one : Face A := ⟨{b}, bridgeIn (memC (Finset.singleton_nonempty _)
    (Finset.singleton_subset_iff.mpr hbQ))⟩
  have oneBlue : one ∈ oldBlue := singleBlue one oneR (Finset.card_singleton _)
  have pointTrace {s : Face A} (hs : Disjoint s.val I) :
      one.val = trace I b s.val := by
    simp [one, trace, Finset.disjoint_iff_inter_eq_empty.mp hs]
  have blueBridge (s : Face A) (hs : s.val ∈ C) (hR : s.val ∉ R)
      (hd : Disjoint s.val I) : s ∈ Blue1 :=
    Or.inr ⟨hs, hR, one, oneBlue, pointTrace hd⟩
  let pair : Face A := ⟨{b, v}, bridgeIn (memC ⟨b, Finset.mem_insert_self _ _⟩
    (Finset.insert_subset_iff.mpr ⟨hbQ, Finset.singleton_subset_iff.mpr
      (Finset.mem_insert_self _ _)⟩))⟩
  have pairBlue : pair ∈ Blue1 := by
    apply Or.inr
    refine ⟨?_, ?_, one, oneBlue, ?_⟩
    · exact memC (Finset.insert_nonempty _ _) (Finset.insert_subset_iff.mpr
        ⟨hbQ, Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)⟩)
    · intro h
      exact hv ((R.isRelLowerSet_faces h).2 (Finset.singleton_subset_iff.mpr (by simp [pair]))
        (Finset.singleton_nonempty _))
    · have hvI : v ∉ I := fun h => hv ((R.isRelLowerSet_faces hI).2
          (Finset.singleton_subset_iff.mpr h) (Finset.singleton_nonempty _))
      ext x
      simp [trace, pair, one, hb, hvI]
  have hmiss (s : Face A) (hs : s.val ∈ P) (ho : s.val ∉ R)
      (hi : Disjoint s.val I) : s ∈ Blue2 := by
    by_cases hr1 : s.val ∈ R1
    · exact retain2 s (blueBridge s (hr1.resolve_left ho) ho hi)
    · have hs2 : s.val ∈ C2 := hs.resolve_left ho
      have traceQ : trace Q b s.val ⊆ Q :=
        Finset.insert_subset_iff.mpr ⟨hbQ, Finset.inter_subset_right⟩
      let q : Face A := ⟨trace Q b s.val, bridgeIn (memC
        ⟨b, Finset.mem_insert_self _ _⟩ traceQ)⟩
      have hqp : q ≤ pair := by
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact Finset.mem_insert_self _ _
        · obtain ⟨hsx, hqx⟩ := Finset.mem_inter.mp hx
          rcases Finset.mem_insert.mp hqx with rfl | hxi
          · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          · exact (Finset.disjoint_left.mp hi hsx hxi).elim
      exact Or.inr ⟨hs2, hr1, q, h1.1 hqp pairBlue, rfl⟩
  refine ⟨Blue2, h2.1, h2.2.2.2.2.1 hblue1, hblue2In, restrict2, hmiss, ?_, ?_⟩
  · rintro gate hg hbg s ⟨hs, hR⟩
    have allQ (t : Face A) (ht : t.val ∈ C) : t ∈ Blue1 := by
      by_cases hR : t.val ∈ R
      · have htg : t ≤ gate := by
          change t.val ⊆ gate.val
          rw [hg]
          intro x hx
          have oneSub := Finset.singleton_subset_iff.mpr hx
          exact h1share x ((R.isRelLowerSet_faces hR).2 oneSub (Finset.singleton_nonempty _))
            ((C.isRelLowerSet_faces ht).2 oneSub (Finset.singleton_nonempty _))
        exact retain1 t (oldLower htg hbg)
      · have hsub : trace I b t.val ⊆ I :=
          Finset.insert_subset_iff.mpr ⟨hb, Finset.inter_subset_right⟩
        let q : Face A := ⟨trace I b t.val, bridgeIn (memC
          ⟨b, Finset.mem_insert_self _ _⟩ (hsub.trans hIQ))⟩
        have hqg : q ≤ gate := by
          change trace I b t.val ⊆ gate.val
          rw [hg]
          exact hsub
        exact Or.inr ⟨ht, hR, q, oldLower hqg hbg, rfl⟩
    by_cases hR1 : s.val ∈ R1
    · rcases hR1 with hsR | hsC
      · exact (hR hsR).elim
      · exact retain2 s (allQ s hsC)
    · have hsC2 : s.val ∈ C2 := hs.resolve_left (fun h => hR1 (Or.inl h))
      have qIn : trace Q b s.val ∈ C := memC ⟨b, Finset.mem_insert_self _ _⟩
        (Finset.insert_subset_iff.mpr ⟨hbQ, Finset.inter_subset_right⟩)
      let q : Face A := ⟨trace Q b s.val, bridgeIn qIn⟩
      exact Or.inr ⟨hsC2, hR1, q, allQ q qIn, rfl⟩
  · intro s hs hcard
    by_cases hR : s.val ∈ R
    · exact retain2 s (retain1 s (singleBlue s hR hcard))
    · apply hmiss s hs hR
      rcases Finset.card_eq_one.mp hcard with ⟨x, hx⟩
      rw [hx]
      simp only [Finset.disjoint_singleton_left]
      exact fun h => hR (hx ▸ (R.isRelLowerSet_faces hI).2
        (Finset.singleton_subset_iff.mpr h) (Finset.singleton_nonempty _))

end D5.S3.Topology.StableCategory.BridgeCoreColour

namespace D5.S3.Topology.StableCategory.CappedConeAttachment

open BarycentricGraphDistance (Face)
open ConnectedCategoryGraft (Categorical)
open FacetClusterFold (facesIn)
open MixedSimplexChart (simplex)
open Relation (EqvGen)
open RelativeRedContraction (categorical_of_cap_attachment)
open BridgeCoreColour (categorical_bridge)

variable {V I : Type} [DecidableEq V] [Finite I]

/-- Extending along one gate preserves a categorical partition when faces
beyond the bridge and core are covered by private marks of distinct caps. -/
theorem extends_categorical_partition
    {A R B Core : PreAbstractSimplicialComplex V}
    (U : Finset V) (v b : V) (hU : U ∈ R) (hb : b ∈ U)
    (hv : ({v} : Finset V) ∉ R) (hR : R ≤ A) (hB : B ≤ A)
    (bridgeIn : simplex (insert v U) ≤ B) (coreIn : Core ≤ B)
    (coreCone : ∀ F ∈ Core, insert b F ∈ Core)
    (shared : ∀ x : V, ({x} : Finset V) ∈ R → ({x} : Finset V) ∈ B → x ∈ U)
    (singleCore : ∀ x : V, ({x} : Finset V) ∈ B → ({x} : Finset V) ∈ Core)
    (mark cap : I → Face A)
    (private_mark : ∀ i, (mark i).val ∉ R)
    (mark_le_cap : ∀ i, mark i ≤ cap i) (capIn : ∀ i, (cap i).val ∈ B)
    (bounded : ∀ i {s : Face A}, s.val ∈ B → mark i ≤ s → s ≤ cap i)
    (different_caps : ∀ i j, mark i ≤ cap j → i = j)
    (every_cap : ∀ s : Face A, s.val ∈ B → s.val ∉ Core ⊔ simplex (insert v U) →
      ∃ i, mark i ≤ s)
    (connected : ∀ i p, EqvGen (· ≤ ·) (cap i) p)
    (oldBlue : Set (Face A)) (oldLower : IsLowerSet oldBlue)
    (oldIn : oldBlue ⊆ facesIn A R) (oldCat : Categorical oldBlue)
    (oldRed : Categorical (facesIn A R \ oldBlue))
    (singleBlue : ∀ s : Face A, s.val ∈ R → s.val.card = 1 → s ∈ oldBlue) :
    ∃ Blue : Set (Face A), IsLowerSet Blue ∧ Blue ⊆ facesIn A (R ⊔ B) ∧
      Categorical Blue ∧ Categorical (facesIn A (R ⊔ B) \ Blue) ∧
      (∀ s : Face A, s.val ∈ R ⊔ B → s.val.card = 1 → s ∈ Blue) := by
  classical
  let Q := simplex (insert v U)
  let P := R ⊔ (Core ⊔ Q)
  let J := R ⊔ B
  let gate : Face A := ⟨U, hR hU⟩
  obtain ⟨Blue, lower, blueCat, blueIn, restrictBlue, miss, gateBlue, single⟩ :=
    categorical_bridge U v b hU hb hv (bridgeIn.trans hB) (coreIn.trans hB)
      coreCone (fun x hx hcx => shared x hx (coreIn hcx))
      oldBlue oldLower oldIn oldCat singleBlue
  let Red := facesIn A J \ Blue
  have bodyLe : P ≤ J := sup_le_sup le_rfl (sup_le coreIn bridgeIn)
  have oldRedEq : {s ∈ Red | s.val ∈ R} = facesIn A R \ oldBlue := by
    ext s
    constructor
    · rintro ⟨hs, hR⟩
      refine ⟨hR, fun hsO => hs.2 ?_⟩
      have hsI : s ∈ Blue ∩ facesIn A R := restrictBlue.symm ▸ hsO
      exact hsI.1
    · rintro ⟨hsR, hsB⟩
      refine ⟨⟨Or.inl hsR, fun hBlue => hsB ?_⟩, hsR⟩
      exact restrictBlue ▸ ⟨hBlue, hsR⟩
  have oldBelow {s t : Face A} (hr : s.val ∈ R) (hb : t.val ∈ B)
      (hst : s ≤ t) : s ≤ gate := by
    intro x hx
    exact shared x
      ((R.isRelLowerSet_faces hr).2 (Finset.singleton_subset_iff.mpr hx)
        (Finset.singleton_nonempty _))
      ((B.isRelLowerSet_faces hb).2 (Finset.singleton_subset_iff.mpr (hst hx))
        (Finset.singleton_nonempty _))
  have redInBody (s : Face A) (hs : s ∈ Red) (hP : s.val ∈ P) (hO : s.val ∉ R) :
      gate ∈ Red ∧ (s.val ∩ gate.val).Nonempty := by
    have hNotBlue : gate ∉ Blue := by
      intro hg
      have hgOld : gate ∈ oldBlue := restrictBlue ▸ ⟨hg, hU⟩
      exact hs.2 (gateBlue gate rfl hgOld ⟨hP, hO⟩)
    refine ⟨⟨Or.inl hU, hNotBlue⟩, ?_⟩
    by_contra h
    exact hs.2 (miss s hP hO (Finset.disjoint_iff_inter_eq_empty.mpr
      (by simpa only [Finset.nonempty_iff_ne_empty, not_not] using h)))
  have hasMark (s : Face A) (hs : s ∈ Red) (hP : s.val ∉ P) :
      ∃ i, mark i ≤ s :=
    every_cap s (hs.1.resolve_left (fun ho => hP (Or.inl ho)))
      (fun ho => hP (Or.inr ho))
  have redCat : Categorical Red := by
    apply categorical_of_cap_attachment Red gate hU mark cap private_mark
    · intro i s hs hm
      have sn : s.val ∉ R := fun hr => private_mark i ((R.isRelLowerSet_faces hr).2 hm
        (A.isRelLowerSet_faces (mark i).property).1)
      exact bounded i (hs.1.resolve_left sn) hm
    · exact different_caps
    · intro s t htr hs ht hst
      exact oldBelow hs (htr.1.resolve_left ht) hst
    · intro s hs ho
      by_cases hP : s.val ∈ P
      · exact Or.inl (redInBody s hs hP ho)
      · exact Or.inr (hasMark s hs hP)
    · intro i hi s hs hsc
      by_cases hP : s.val ∈ P
      · by_cases ho : s.val ∈ R
        · have hsB : s.val ∈ B := (B.isRelLowerSet_faces (capIn i)).2 hsc
            (A.isRelLowerSet_faces s.property).1
          have hsg : s ≤ gate := oldBelow ho hsB le_rfl
          rcases hi with hi | hi
          · have hgB : gate ∈ Blue := by
              by_contra h
              exact hi ⟨Or.inl hU, h⟩
            have hgOld : gate ∈ oldBlue := restrictBlue ▸ ⟨hgB, hU⟩
            have hsOld := oldLower hsg hgOld
            exact (hs.2 ((show s ∈ Blue ∩ facesIn A R from restrictBlue.symm ▸ hsOld).1)).elim
          · obtain ⟨x, hx⟩ := (A.isRelLowerSet_faces s.property).1
            exact (Finset.disjoint_left.mp hi (hsc hx) (hsg hx)).elim
        · obtain ⟨hg, x, hx⟩ := redInBody s hs hP ho
          obtain ⟨hsx, hgx⟩ := Finset.mem_inter.mp hx
          exact (hi.elim (fun h => h hg) (fun h => Finset.disjoint_left.mp h (hsc hsx) hgx)).elim
      · obtain ⟨j, hj⟩ := hasMark s hs hP
        exact different_caps j i (hj.trans hsc) ▸ hj
    · exact oldRedEq.symm ▸ oldRed
    · exact connected
  refine ⟨Blue, lower, fun _ hs => bodyLe (blueIn hs), blueCat, redCat, ?_⟩
  intro s hs hcard
  apply single s ?_ hcard
  rcases hs with hs | hs
  · exact Or.inl hs
  · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hcard
    exact Or.inr (Or.inl (hx ▸ singleCore x (hx ▸ hs)))

end D5.S3.Topology.StableCategory.CappedConeAttachment
