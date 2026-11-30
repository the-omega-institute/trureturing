/- GID: D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeElementaryCollapse
   generality: I
   mirror-B: D5/B/S3/Topology/StableCategory/JoinAttachments/RelativeConeElementaryCollapse
   mirror-E: none(waiver:no-computational-evidence)
   anchors: []
   utility: none
   digest: The relative derived cone has a specified elementary collapse to its actual apex. -/

import D5.S3.Geometry.FiniteRelativeConeCollapse
import D5.S3.Topology.StableCategory.JoinAttachments.RelativeConeFacePartition
import Mathlib.Order.Prod.Lex.Basic

/-!
Elementary collapse of the first relative derived cone. For a nonempty old
support, pair each flag omitting the exterior label of that support with
the flag obtained by inserting that label. After removing these pairs, the
whole exterior subcomplex collapses to the exterior label of the apex.
-/

set_option autoImplicit false

namespace D5.S3.Geometry.FiniteRelativeSimplicialCollapse

open FiniteElementaryCollapse (CollapsePair)

/-- A finite collection of proposed pairs gives a collapse onto `L` if it
covers every non-retained face and every coface from another pair has higher
priority. The resulting sequence uses only the specified pairs. -/
private theorem exists_sequence_of_ranked_pairs
    {W I R : Type*} [Fintype W] [DecidableEq W] [Finite I] [LinearOrder R]
    {K L : PreAbstractSimplicialComplex W} (hLK : L ≤ K)
    (lower : I → Finset W) (pivot : I → W) (rank : I → R)
    (hfresh : ∀ i, pivot i ∉ lower i)
    (hlower : ∀ i, lower i ∈ K)
    (hupper : ∀ i, insert (pivot i) (lower i) ∈ K)
    (hout : ∀ i, lower i ∉ L)
    (hcover : ∀ s ∈ K, s ∉ L →
      ∃ i, s = lower i ∨ s = insert (pivot i) (lower i))
    (hpriority : ∀ ⦃i j⦄, i ≠ j → lower i ⊆ insert (pivot j) (lower j) →
      rank i < rank j) :
    ∃ S : Sequence K L, ∀ P ∈ S.pairs, ∃ i, P.lower = lower i ∧ P.apex = pivot i := by
  classical
  let _ : Fintype I := Fintype.ofFinite I
  let upper (i : I) := insert (pivot i) (lower i)
  have sub (i : I) : lower i ⊆ upper i := Finset.subset_insert _ _
  have disjoint {i j : I} (hne : i ≠ j) {s : Finset W}
      (hi : s = lower i ∨ s = upper i) (hj : s = lower j ∨ s = upper j) : False := by
    have bounds {k : I} (hk : s = lower k ∨ s = upper k) :
        lower k ⊆ s ∧ s ⊆ upper k := by
      rcases hk with rfl | rfl
      · exact ⟨Finset.Subset.refl _, sub k⟩
      · exact ⟨sub k, Finset.Subset.refl _⟩
    have hi' := bounds hi
    have hj' := bounds hj
    exact lt_asymm (hpriority hne (hi'.1.trans hj'.2))
      (hpriority hne.symm (hj'.1.trans hi'.2))
  suffices step : ∀ n : ℕ, ∀ M : PreAbstractSimplicialComplex W, M.faces.ncard = n →
      L ≤ M → M ≤ K → (∀ i, lower i ∈ M ↔ upper i ∈ M) →
      ∃ S : Sequence M L, ∀ P ∈ S.pairs, ∃ i, P.lower = lower i ∧ P.apex = pivot i from
    step _ K rfl hLK le_rfl (fun i => ⟨fun _ => hupper i, fun _ => hlower i⟩)
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro M hn hLM hMK hpaired
    by_cases hML : M ≤ L
    · have he : M = L := le_antisymm hML hLM
      subst M
      exact ⟨.refl L, by simp [Sequence.pairs]⟩
    · have hex : ∃ s : Finset W, s ∈ M ∧ s ∉ L := by
        by_contra h
        apply hML
        intro s hs
        by_contra hsL
        exact h ⟨s, hs, hsL⟩
      let candidates : Finset I := Finset.univ.filter (fun i => lower i ∈ M)
      have mem_candidates (i : I) : i ∈ candidates ↔ lower i ∈ M := by
        simp [candidates]
      have hne : candidates.Nonempty := by
        obtain ⟨s, hs, hsL⟩ := hex
        obtain ⟨i, rfl | rfl⟩ := hcover s (hMK hs) hsL
        · exact ⟨i, (mem_candidates i).2 hs⟩
        · exact ⟨i, (mem_candidates i).2 ((hpaired i).2 hs)⟩
      obtain ⟨i, hi, hmax⟩ := candidates.exists_max_image rank hne
      have hiM : lower i ∈ M := (mem_candidates i).1 hi
      have hiNe : (lower i).Nonempty := (M.isRelLowerSet_faces hiM).1
      have hfree : ∀ t ∈ M, lower i ⊂ t → t = upper i := by
        intro t ht hit
        have hsub := (Finset.ssubset_iff_subset_ne.mp hit).1
        have htL : t ∉ L := fun h => hout i ((L.isRelLowerSet_faces h).2 hsub hiNe)
        obtain ⟨j, hj⟩ := hcover t (hMK ht) htL
        have hjM : lower j ∈ M := by
          rcases hj with rfl | rfl
          · exact ht
          · exact (hpaired j).2 ht
        have hbelow : t ⊆ upper j := by
          rcases hj with rfl | rfl
          · exact sub j
          · exact Finset.Subset.refl _
        have he : i = j := by
          by_contra hij
          exact (not_lt_of_ge (hmax j ((mem_candidates j).2 hjM)))
            (hpriority hij (hsub.trans hbelow))
        subst j
        exact hj.resolve_left (fun h => (Finset.ssubset_iff_subset_ne.mp hit).2 h.symm)
      let P : CollapsePair W :=
        { ambient := M
          lower := lower i
          apex := pivot i
          lower_nonempty := hiNe
          apex_notMem := hfresh i
          upper_mem := (hpaired i).1 hiM
          free := hfree }
      have hretainL : L ≤ P.retained := by
        intro t ht
        exact ⟨hLM ht, fun h => hout i ((L.isRelLowerSet_faces ht).2 h hiNe)⟩
      have hretainPair (j : I) : lower j ∈ P.retained ↔ upper j ∈ P.retained := by
        by_cases he : j = i
        · subst j
          rw [P.mem_retained_iff, P.mem_retained_iff]
          change (lower i ∈ M ∧ lower i ≠ lower i ∧ lower i ≠ upper i) ↔
            (upper i ∈ M ∧ upper i ≠ lower i ∧ upper i ≠ upper i)
          simp
        · have same {s : Finset W} (hs : s = lower j ∨ s = upper j) :
              s ∈ P.retained ↔ s ∈ M := by
            exact ⟨fun hm => P.retained_le hm, fun hm => (P.mem_retained_iff s).2
              ⟨hm, fun e => disjoint he hs (Or.inl e),
                fun e => disjoint he hs (Or.inr e)⟩⟩
          exact (same (Or.inl rfl)).trans ((hpaired j).trans (same (Or.inr rfl)).symm)
      have hproper : P.retained.faces ⊂ M.faces := by
        refine Set.ssubset_iff_subset_ne.mpr ⟨fun _ ht => ht.1, ?_⟩
        intro he
        have hiRet : lower i ∈ P.retained.faces := he.symm ▸ hiM
        exact hiRet.2 (Finset.Subset.refl _)
      have hcount : P.retained.faces.ncard < n := by
        rw [← hn]
        exact Set.ncard_lt_ncard hproper (Set.toFinite M.faces)
      obtain ⟨T, hT⟩ := ih _ hcount P.retained rfl hretainL
        (P.retained_le.trans hMK) hretainPair
      refine ⟨Sequence.step P T, ?_⟩
      intro Q hQ
      change Q ∈ P :: T.pairs at hQ
      rcases List.mem_cons.mp hQ with rfl | hQ
      · exact ⟨i, rfl, rfl⟩
      · exact hT Q hQ

end D5.S3.Geometry.FiniteRelativeSimplicialCollapse

namespace D5.S3.Topology.StableCategory.JoinAttachments.RelativeConeElementaryCollapse

open Finset
open D5.S3.Geometry.FiniteRelativeSimplicialCollapse
  (AugmentedFace Fresh Sequence augmented_downward cone apex_mem_cone
    exists_sequence_of_ranked_pairs)
open D5.S3.Geometry.FiniteComponentClosure (vertexComplex)
open D5.S3.Topology.RelativeDerivedContiguity (OutsideFace mixedSimplex relativeDerived)
open D5.S3.Topology.StableCategory.JoinAttachments.RelativeConeFacePartition
  (AugFace coneFaceIso exteriorIso old)

noncomputable section

local instance (priority := 2000) (X : Type*) : DecidableEq X := Classical.decEq X

variable {V : Type} [Fintype V] {J : PreAbstractSimplicialComplex V} {o : V}

abbrev Label (J : PreAbstractSimplicialComplex V) (o : V) :=
  V ⊕ OutsideFace (cone o J) J

abbrev derivedCone (J : PreAbstractSimplicialComplex V) (o : V) :=
  relativeDerived (cone o J) J

local instance labelFintype : Fintype (Label J o) := Fintype.ofFinite _
local instance augFaceBot : OrderBot (AugFace J) :=
  Subtype.orderBot (show AugmentedFace J (∅ : Finset V) from Or.inl rfl)

private def emptyOld (J : PreAbstractSimplicialComplex V) : AugFace J :=
  ⟨∅, Or.inl rfl⟩

/-- Restrict the old supports to a lower set, keeping the original exterior
labels and mixed-simplex condition. -/
def oldRestriction (I : Set (AugFace J)) (hI : IsLowerSet I) :
    PreAbstractSimplicialComplex (Label J o) where
  faces := {s | s ∈ derivedCone J o ∧ ∃ a ∈ I, a.val = s.toLeft}
  isRelLowerSet_faces := by
    rintro s ⟨hs, a, haI, ha⟩
    refine ⟨((derivedCone J o).isRelLowerSet_faces hs).1, ?_⟩
    intro t hts ht
    have hsub : t.toLeft ⊆ a.val := by
      rw [ha]
      exact Finset.toLeft_subset_toLeft hts
    let b : AugFace J := ⟨t.toLeft, augmented_downward a.property hsub⟩
    exact ⟨((derivedCone J o).isRelLowerSet_faces hs).2 hts ht,
      b, hI (show b ≤ a from hsub) haI, rfl⟩

/-- All pure exterior faces of the actual relative derived cone. -/
def pureExterior (J : PreAbstractSimplicialComplex V) (o : V) :
    PreAbstractSimplicialComplex (Label J o) where
  faces := {s | s ∈ derivedCone J o ∧ s.toLeft = ∅}
  isRelLowerSet_faces := by
    rintro s ⟨hs, hleft⟩
    refine ⟨((derivedCone J o).isRelLowerSet_faces hs).1, ?_⟩
    intro t hts ht
    have hsub := Finset.toLeft_subset_toLeft hts
    rw [hleft] at hsub
    exact ⟨((derivedCone J o).isRelLowerSet_faces hs).2 hts ht,
      Finset.subset_empty.mp hsub⟩

/-- The retained faces are exactly the nonempty flags on the exterior labels. -/
theorem mem_pureExterior_iff {s : Finset (Label J o)} :
    s ∈ pureExterior J o ↔
      s.Nonempty ∧ s.toLeft = ∅ ∧ IsChain (· ≤ ·) (s.toRight : Set (OutsideFace (cone o J) J)) := by
  constructor
  · intro hs
    exact ⟨hs.1.1, hs.2, hs.1.2.2.1⟩
  · rintro ⟨hne, hold, hchain⟩
    refine ⟨⟨hne, ?_, hchain, ?_⟩, hold⟩
    · intro h
      rw [hold] at h
      exact (Finset.not_nonempty_empty h).elim
    · intro c _
      rw [hold]
      exact Finset.empty_subset c.val

private theorem toLeft_insert_exterior (b : OutsideFace (cone o J) J)
    (s : Finset (Label J o)) : (insert (Sum.inr b) s).toLeft = s.toLeft := by
  ext w
  simp

/-- Insert an exterior label lying below the whole existing flag and containing
the old support in its carrier. -/
private theorem insert_right_mem {s : Finset (Label J o)} (hs : s ∈ derivedCone J o)
    (b : OutsideFace (cone o J) J) (hmin : ∀ c ∈ s.toRight, b ≤ c)
    (hcarrier : s.toLeft ⊆ b.val) :
    insert (Sum.inr b) s ∈ derivedCone J o := by
  change s.Nonempty ∧ mixedSimplex J Subtype.val s.toLeft (s.toRight : Set (OutsideFace (cone o J) J)) at hs
  change (insert (Sum.inr b) s).Nonempty ∧ mixedSimplex J Subtype.val
    (insert (Sum.inr b) s).toLeft ((insert (Sum.inr b) s).toRight : Set (OutsideFace (cone o J) J))
  have hright : (insert (Sum.inr b) s).toRight = insert b s.toRight := by
    ext c
    simp
  rw [toLeft_insert_exterior, hright, Finset.coe_insert]
  refine ⟨Finset.insert_nonempty _ _, hs.2.1, ?_, ?_⟩
  · exact hs.2.2.1.insert (fun c hc _ => Or.inl (hmin c hc))
  · intro c hc
    rcases Set.mem_insert_iff.mp hc with rfl | hc
    · exact hcarrier
    · exact hs.2.2.2 c hc

/-- The matching vertex is the barycenter label with carrier `insert o s.toLeft`. -/
def matchingVertex (fresh : Fresh o J) {s : Finset (Label J o)}
    (hs : s ∈ derivedCone J o) : Label J o :=
  Sum.inr ((exteriorIso fresh).symm (old (coneFaceIso fresh ⟨s, hs⟩)))

private theorem matchingVertex_eq_of_toLeft_eq (fresh : Fresh o J)
    {s t : Finset (Label J o)} (hs : s ∈ derivedCone J o) (ht : t ∈ derivedCone J o)
    (h : s.toLeft = t.toLeft) :
    matchingVertex fresh hs = matchingVertex fresh ht := by
  exact congrArg (fun a : AugFace J => Sum.inr ((exteriorIso fresh).symm a))
    (Subtype.ext h)

private theorem matchingVertex_insert (fresh : Fresh o J)
    {s : Finset (Label J o)} (hs : s ∈ derivedCone J o) :
    insert (matchingVertex fresh hs) s ∈ derivedCone J o := by
  let e := exteriorIso fresh
  let x := coneFaceIso fresh ⟨s, hs⟩
  change insert (Sum.inr (e.symm (old x))) s ∈ derivedCone J o
  apply insert_right_mem hs
  · intro c hc
    apply e.le_iff_le.mp
    rw [e.apply_symm_apply]
    exact x.property.2.2 (e c) (Finset.mem_map.mpr ⟨c, hc, rfl⟩)
  · change s.toLeft ⊆ insert o s.toLeft
    exact Finset.subset_insert _ _

/-- The first phase deletes just the pairs whose old support is nonempty.
Its endpoint contains every pure exterior face, so each intermediate
retained complex contains all those faces as well. -/
theorem exists_oldRestriction_exterior_sequence (fresh : Fresh o J)
    (I : Set (AugFace J)) (hI : IsLowerSet I)
    (hempty : (⟨∅, Or.inl rfl⟩ : AugFace J) ∈ I) :
    ∃ S : Sequence (oldRestriction (o := o) I hI) (pureExterior J o),
      ∀ P ∈ S.pairs, ∃ hP : P.lower ∈ derivedCone J o,
        P.lower.toLeft.Nonempty ∧ P.apex = matchingVertex fresh hP := by
  let K := oldRestriction (o := o) I hI
  let L := pureExterior J o
  have hLK : L ≤ K := by
    intro s hs
    exact ⟨hs.1, emptyOld J, hempty, hs.2.symm⟩
  let Lower := {s : Finset (Label J o) // ∃ hs : s ∈ K,
    s.toLeft.Nonempty ∧ matchingVertex fresh hs.1 ∉ s}
  letI : Finite Lower := Finite.of_injective
    (fun p : Lower => p.val) Subtype.val_injective
  let lower (p : Lower) := p.val
  have lower_mem (p : Lower) : lower p ∈ K := by
    obtain ⟨hp, _, _⟩ := p.property
    exact hp
  have old_nonempty (p : Lower) : (lower p).toLeft.Nonempty := by
    obtain ⟨_, hp, _⟩ := p.property
    exact hp
  let pivot (p : Lower) := matchingVertex fresh (lower_mem p).1
  have hpivot (p : Lower) : pivot p ∉ lower p := by
    obtain ⟨_, _, hp⟩ := p.property
    exact hp
  let rank (p : Lower) : ℕ ×ₗ ℕ := toLex ((lower p).toLeft.card, (lower p).toRight.card)
  have hup (p : Lower) : insert (pivot p) (lower p) ∈ K := by
    obtain ⟨a, ha, he⟩ := (lower_mem p).2
    exact ⟨matchingVertex_insert fresh (lower_mem p).1, a, ha, by
      simpa only [pivot, matchingVertex, toLeft_insert_exterior] using he⟩
  have hout (p : Lower) : lower p ∉ L := fun h => (old_nonempty p).ne_empty h.2
  have hcover (s : Finset (Label J o)) (hs : s ∈ K) (hsL : s ∉ L) :
      ∃ p, s = lower p ∨ s = insert (pivot p) (lower p) := by
    have hOld : s.toLeft.Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr (fun he => hsL ⟨hs.1, he⟩)
    let v := matchingVertex fresh hs.1
    by_cases hv : v ∈ s
    · let t := s.erase v
      have he : insert v t = s := Finset.insert_erase hv
      have hold : t.toLeft = s.toLeft := by
        simpa only [v, matchingVertex, toLeft_insert_exterior] using
          congrArg (fun f : Finset (Label J o) => f.toLeft) he
      have htOld : t.toLeft.Nonempty := hold.symm ▸ hOld
      obtain ⟨w, hw⟩ := htOld
      have ht : t ∈ K := (K.isRelLowerSet_faces hs).2 (Finset.erase_subset _ _)
        ⟨Sum.inl w, Finset.mem_toLeft.mp hw⟩
      have hv' : matchingVertex fresh ht.1 = v :=
        matchingVertex_eq_of_toLeft_eq fresh ht.1 hs.1 hold
      let p : Lower := ⟨t, ht, ⟨w, hw⟩, by
        rw [hv']
        exact Finset.notMem_erase _ _⟩
      refine ⟨p, Or.inr ?_⟩
      change s = insert (matchingVertex fresh (lower_mem p).1) t
      rw [matchingVertex_eq_of_toLeft_eq fresh (lower_mem p).1 hs.1 hold]
      exact he.symm
    · exact ⟨⟨s, hs, hOld, hv⟩, Or.inl rfl⟩
  have hpriority {p q : Lower} (hpq : p ≠ q)
      (hsub : lower p ⊆ insert (pivot q) (lower q)) : rank p < rank q := by
    have hold : (lower p).toLeft ⊆ (lower q).toLeft := by
      simpa only [pivot, matchingVertex, toLeft_insert_exterior] using
        Finset.toLeft_subset_toLeft hsub
    apply Prod.Lex.toLex_lt_toLex.mpr
    by_cases he : (lower p).toLeft = (lower q).toLeft
    · right
      refine ⟨congrArg Finset.card he, ?_⟩
      have hv : pivot p = pivot q :=
        matchingVertex_eq_of_toLeft_eq fresh (lower_mem p).1 (lower_mem q).1 he
      have hlower : lower p ⊆ lower q := by
        intro w hw
        rcases Finset.mem_insert.mp (hsub hw) with hwv | hwq
        · exact False.elim (hpivot p (by rwa [hv, ← hwv]))
        · exact hwq
      have hright := Finset.toRight_subset_toRight hlower
      apply Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hright, ?_⟩)
      intro heRight
      apply hpq
      apply Subtype.ext
      change lower p = lower q
      calc
        lower p = (lower p).toLeft.disjSum (lower p).toRight :=
          Finset.toLeft_disjSum_toRight.symm
        _ = (lower q).toLeft.disjSum (lower q).toRight := by rw [he, heRight]
        _ = lower q := Finset.toLeft_disjSum_toRight
    · exact Or.inl (Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hold, he⟩))
  obtain ⟨S, hS⟩ := exists_sequence_of_ranked_pairs hLK lower pivot rank
    hpivot lower_mem hup hout hcover (fun _ _ hne hsub => hpriority hne hsub)
  refine ⟨S, ?_⟩
  intro P hP
  obtain ⟨p, he, hv⟩ := hS P hP
  have hmem : P.lower ∈ derivedCone J o := he.symm ▸ (lower_mem p).1
  refine ⟨hmem, he.symm ▸ old_nonempty p, hv.trans ?_⟩
  exact matchingVertex_eq_of_toLeft_eq fresh (lower_mem p).1 hmem
    (congrArg (fun s : Finset (Label J o) => s.toLeft) he.symm)

private def exteriorApex (fresh : Fresh o J) : OutsideFace (cone o J) J :=
  ⟨{o}, apex_mem_cone o J, fun hs => fresh _ hs (Finset.mem_singleton_self _)⟩

/-- The apex in the relative derived cone is the exterior vertex indexed by
the original singleton cone face. -/
def actualApex (fresh : Fresh o J) : Label J o := Sum.inr (exteriorApex fresh)

private theorem actualApex_mem_pureExterior (fresh : Fresh o J) :
    ({actualApex fresh} : Finset (Label J o)) ∈ pureExterior J o := by
  let a := exteriorApex fresh
  refine mem_pureExterior_iff.mpr ⟨Finset.singleton_nonempty _, ?_, ?_⟩
  · change ({Sum.inr a} : Finset (Label J o)).toLeft = ∅
    ext w
    simp
  · have hr : ({Sum.inr a} : Finset (Label J o)).toRight = {a} := by
      ext c
      simp
    change IsChain (· ≤ ·) (({Sum.inr a} : Finset (Label J o)).toRight : Set (OutsideFace (cone o J) J))
    rw [hr, Finset.coe_singleton]
    exact IsChain.singleton

/-- Insertion of the actual apex preserves all pure exterior flags. -/
theorem pureExterior_insert_apex (fresh : Fresh o J)
    {s : Finset (Label J o)} (hs : s ∈ pureExterior J o) :
    insert (actualApex fresh) s ∈ pureExterior J o := by
  let a := exteriorApex fresh
  have ea : exteriorIso fresh a = emptyOld J := by
    apply Subtype.ext
    change ({o} : Finset V).erase o = ∅
    simp
  have hmin (c : OutsideFace (cone o J) J) : a ≤ c := by
    apply (exteriorIso fresh).le_iff_le.mp
    rw [ea]
    exact Finset.empty_subset _
  change insert (Sum.inr a) s ∈ derivedCone J o ∧
    (insert (Sum.inr a) s).toLeft = ∅
  exact ⟨insert_right_mem hs.1 a (fun c _ => hmin c)
      (by rw [hs.2]; exact Finset.empty_subset _),
    (toLeft_insert_exterior a s).trans hs.2⟩

/-- The second phase collapses the entire exterior cone to its actual apex. -/
theorem exists_exterior_apex_sequence (fresh : Fresh o J) :
    Nonempty (Sequence (pureExterior J o) (vertexComplex (actualApex fresh))) := by
  apply D5.S3.Geometry.FiniteRelativeConeCollapse.exists_sequence (v := actualApex fresh)
  · intro s hs
    change s ∈ ({({actualApex fresh} : Finset (Label J o))} : Set _) at hs
    rw [Set.mem_singleton_iff.mp hs]
    exact actualApex_mem_pureExterior fresh
  · exact Set.mem_singleton _
  · exact fun _ hs => pureExterior_insert_apex fresh hs
  · intro s hs
    change s ∈ ({({actualApex fresh} : Finset (Label J o))} : Set _) at hs
    rw [Set.mem_singleton_iff.mp hs]
    change insert (actualApex fresh) {actualApex fresh} ∈
      ({({actualApex fresh} : Finset (Label J o))} : Set _)
    simp

/-- The unrestricted first phase starts at the literal derived cone and
preserves the complete exterior subcomplex in each frame. -/
theorem exists_relativeDerived_exterior_sequence (fresh : Fresh o J) :
    ∃ S : Sequence (derivedCone J o) (pureExterior J o),
      ∀ P ∈ S.pairs, ∃ hP : P.lower ∈ derivedCone J o,
        P.lower.toLeft.Nonempty ∧ P.apex = matchingVertex fresh hP := by
  let I : Set (AugFace J) := Set.univ
  have hI : IsLowerSet I := isLowerSet_univ
  have he : oldRestriction (o := o) I hI = derivedCone J o := by
    apply le_antisymm
    · exact fun _ hs => hs.1
    · intro s hs
      exact ⟨hs, old (coneFaceIso fresh ⟨s, hs⟩), Set.mem_univ _, rfl⟩
  obtain ⟨S, hS⟩ :=
    exists_oldRestriction_exterior_sequence fresh I hI (Set.mem_univ _)
  refine ⟨S.cast he rfl, ?_⟩
  intro P hP
  exact hS P (by simpa only [Sequence.pairs_cast] using hP)

/-- Concatenate the two sequences on the original vertex labels. -/
theorem exists_relativeDerived_apex_sequence (fresh : Fresh o J) :
    Nonempty (Sequence (relativeDerived (cone o J) J)
      (vertexComplex (actualApex fresh))) := by
  obtain ⟨S, _⟩ := exists_relativeDerived_exterior_sequence fresh
  obtain ⟨T⟩ := exists_exterior_apex_sequence fresh
  exact ⟨S.append T⟩

end

end D5.S3.Topology.StableCategory.JoinAttachments.RelativeConeElementaryCollapse

open D5.S3.Topology.StableCategory.JoinAttachments.RelativeConeElementaryCollapse in
#print axioms exists_oldRestriction_exterior_sequence

open D5.S3.Topology.StableCategory.JoinAttachments.RelativeConeElementaryCollapse in
#print axioms exists_relativeDerived_apex_sequence
