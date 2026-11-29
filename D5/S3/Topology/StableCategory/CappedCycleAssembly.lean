/- GID: D5/S3/Topology/StableCategory/CappedCycleAssembly
   generality: G
   mirror-B: D5/B/S3/Topology/StableCategory/CappedCycleAssembly
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Relative local folds assemble a categorical support and unique cofacets contract the red region. -/

import D5.S3.Topology.StableCategory.AmbientMarkSupport
import D5.S3.Topology.StableCategory.TwoCentreIntervalFolds
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Choose

/-! Assemble relative folds and contract the red region of a capped-cycle chain. -/

set_option autoImplicit false

namespace D5.S3.Topology.StableCategory.CappedCycleAssembly

section TerminalFaceFold

open SupportedVertexFold (Delete)
open Relation (ReflTransGen)

variable {V : Type*} [DecidableEq V]

/-- A conical induced support can be folded to any contained face. The
intermediate simplex retains the chosen apex even when the final face
omits it. -/
theorem deletions_to_face {K : PreAbstractSimplicialComplex V}
    {S T : Finset V} {p : V} (hp : p ∈ S)
    (hT : T ∈ K) (hTS : T ⊆ S)
    (cone : ∀ F ∈ K, F ⊆ S → insert p F ∈ K) :
    ReflTransGen (Delete K) S T := by
  let U := insert p T
  have hU : U ∈ K := cone T hT hTS
  have hUS : U ⊆ S := Finset.insert_subset_iff.mpr ⟨hp, hTS⟩
  have hpU : p ∈ U := Finset.mem_insert_self _ _
  have trim (A : Finset V) (hUA : U ⊆ A) (hAS : A ⊆ S) :
      ReflTransGen (Delete K) A U := by
    revert hUA hAS
    refine Finset.strongInductionOn A ?_
    intro A ih hUA hAS
    by_cases he : A = U
    · rw [he]
    have outside : ¬ A ⊆ U := fun h => he (Finset.Subset.antisymm h hUA)
    obtain ⟨x, hx, hxu⟩ := Finset.not_subset.mp outside
    have hpA := hUA hpU
    have hpx : p ≠ x := fun h => hxu (h ▸ hpU)
    have step : Delete K A (A.erase x) :=
      ⟨x, p, hx, hpA, hpx, rfl, fun F hF hFA _ => cone F hF (hFA.trans hAS)⟩
    exact .head step (ih _ (Finset.erase_ssubset hx) (Finset.subset_erase.mpr ⟨hUA, hxu⟩)
      ((Finset.erase_subset _ _).trans hAS))
  have last : ReflTransGen (Delete K) U T := by
    by_cases hpT : p ∈ T
    · change ReflTransGen (Delete K) (insert p T) T
      rw [Finset.insert_eq_of_mem hpT]
    obtain ⟨q, hq⟩ := (K.isRelLowerSet_faces hT).1
    have hqU : q ∈ U := Finset.mem_insert_of_mem hq
    have hqp : q ≠ p := fun h => hpT (h ▸ hq)
    refine .single ⟨p, q, hpU, hqU, hqp, ?_, ?_⟩
    · change T = (insert p T).erase p
      rw [Finset.erase_insert hpT]
    · intro F _ hFU _
      exact (K.isRelLowerSet_faces hU).2 (Finset.insert_subset_iff.mpr ⟨hqU, hFU⟩)
        (Finset.insert_nonempty _ _)
  exact (trim S hUS (Finset.Subset.refl _)).trans last

end TerminalFaceFold

section CappedTerminalSupport

open CappedCycleSupport TwoCentreIntervalFolds
open SupportedVertexFold (Delete facesOn relative_fence_of_deletions)
open RelativeCoverNecessity (RelativeOrderFence)
open Relation (ReflTransGen)

variable {n : ℕ}

private theorem pivot_of_tips_in_trim (hn : 6 ≤ n) {S : Finset (Vertex n)}
    {s i : ZMod n} {k : ℕ} (hk : k ≤ 3)
    (left : Sum.inr (i - 1) ∈ trim s k S) (right : Sum.inr (i + 1) ∈ trim s k S) :
    i = s + 1 := by
  classical
  let : NeZero n := ⟨by omega⟩
  obtain ⟨a, hak, ha⟩ : ∃ a < k, i - 1 = s + (a : ZMod n) :=
    (Finset.mem_filter.mp left).2
  obtain ⟨b, hbk, hb⟩ : ∃ b < k, i + 1 = s + (b : ZMod n) :=
    (Finset.mem_filter.mp right).2
  have he : s + (a : ZMod n) + 2 = s + (b : ZMod n) := by
    rw [← ha, ← hb, ← one_add_one_eq_two, ← add_assoc, sub_add_cancel]
  have hcast : ((a + 2 : ℕ) : ZMod n) = (b : ZMod n) :=
    add_left_cancel (by simpa only [Nat.cast_add, Nat.cast_ofNat, add_assoc] using he)
  have hval := congrArg ZMod.val hcast
  rw [ZMod.val_natCast_of_lt (show a + 2 < n by omega),
    ZMod.val_natCast_of_lt (show b < n by omega)] at hval
  have ha0 : a = 0 := by omega
  rw [ha0, Nat.cast_zero, add_zero] at ha
  rw [← ha, sub_add_cancel]

/-- On at most three consecutive selected link positions, only the middle cap
can retain both tips. Any retained centre of that cap can anchor the final
fold to the desired face, including when the face omits the anchor. -/
theorem fold_trim_to_face {h3 : 3 ∣ n} (hn : 6 ≤ n)
    {s : ZMod n} {k : ℕ} (hk : k ≤ 3) {S T : Finset (Vertex n)} {p : Vertex n}
    (hpC : p ∈ centres n) (hpS : p ∈ S) (hp : p ≠ residueCentre h3 (s + 1))
    (hT : T ∈ cappedCycle h3) (hsub : T ⊆ trim s k S) :
    ReflTransGen (Delete (cappedCycle h3)) (trim s k S) T := by
  classical
  have hpTrim : p ∈ trim s k S := by
    obtain ⟨q, rfl⟩ : ∃ q : ZMod 3, (Sum.inl q : Vertex n) = p := by
      simpa [centres] using hpC
    exact Finset.mem_filter.mpr ⟨hpS, trivial⟩
  refine deletions_to_face hpTrim hT hsub ?_
  intro F hF hFS
  by_cases hasLink : ∃ x : ZMod n, Sum.inr x ∈ F
  · obtain ⟨x, hx⟩ := hasLink
    have htip (i : ZMod n) (he : p = residueCentre h3 i) :
        Sum.inr (i - 1) ∉ trim s k S ∨ Sum.inr (i + 1) ∉ trim s k S := by
      by_contra h
      have hL : Sum.inr (i - 1) ∈ trim s k S := by
        by_contra hL
        exact h (.inl hL)
      have hR : Sum.inr (i + 1) ∈ trim s k S := by
        by_contra hR
        exact h (.inr hR)
      exact hp ((pivot_of_tips_in_trim hn hk hL hR) ▸ he)
    exact (insert_centre_mem_of_missing_tips hpC hpTrim
      (fun i he _ => htip i he) ⟨hF, hFS⟩ hx).1
  · have hFC : F ⊆ centres n := by
      intro v hv
      cases v with
      | inl q => simp [centres]
      | inr x => exact (hasLink ⟨x, hv⟩).elim
    refine ⟨Finset.insert_nonempty _ _, s, .inl ?_⟩
    exact (Finset.insert_subset_iff.mpr ⟨hpC, hFC⟩).trans
      (fun v hv => by simp [coreFacet, hv])

private theorem anchor_exists {h3 : 3 ∣ n}
    {S : Finset (Vertex n)} (i : ZMod n)
    (htwo : ∃ p q : ZMod 3, (Sum.inl p : Vertex n) ∈ S ∧ Sum.inl q ∈ S ∧ p ≠ q) :
    ∃ p : Vertex n, p ∈ centres n ∧ p ∈ S ∧ p ≠ residueCentre h3 i := by
  obtain ⟨p, q, hp, hq, hne⟩ := htwo
  by_cases he : (Sum.inl p : Vertex n) = residueCentre h3 i
  · exact ⟨Sum.inl q, by simp [centres], hq, fun heq => hne (Sum.inl.inj (he.trans heq.symm))⟩
  · exact ⟨Sum.inl p, by simp [centres], hp, he⟩

/-- Retract the support to its retained face when the cap pivot is missing
and its two tips are protected. All intermediate maps fix the retained
face, even when it omits the centre used in the final collapse. -/
theorem relative_fence_of_missing_pivot {h3 : 3 ∣ n} (hn : 6 ≤ n)
    {S T : Finset (Vertex n)} (c : ZMod n)
    (htwo : ∃ p q : ZMod 3, (Sum.inl p : Vertex n) ∈ S ∧ Sum.inl q ∈ S ∧ p ≠ q)
    (hc : Sum.inr c ∉ S) (hcentre : residueCentre h3 c ∈ S)
    (hl : Sum.inr (c - 1) ∈ S) (hr : Sum.inr (c + 1) ∈ S)
    (hT : T ∈ cappedCycle h3) (hsub : T ⊆ trim (c - 1) 3 S) :
    RelativeOrderFence (facesOn (cappedCycle h3) S) (facesOn (cappedCycle h3) T) := by
  obtain ⟨p, hpC, hpS, hp⟩ := anchor_exists (h3 := h3) c htwo
  have protect := tip_folds hn c S htwo hc hcentre hl hr
  have finish := fold_trim_to_face hn (by decide : 3 ≤ 3) hpC hpS
    (by rwa [sub_add_cancel]) hT hsub
  exact relative_fence_of_deletions _ (protect.trans finish)

end CappedTerminalSupport

section FoldGluing

open SupportedVertexFold (Delete facesOn relative_fence_of_deletions)
open BarycentricGraphDistance (Face)
open ConnectedCategoryGraft (Categorical)
open RelativeCoverNecessity (FixedOrderMaps)
open Relation (ReflTransGen)

variable {V : Type*} [DecidableEq V]

/-- Fold the selected vertices of the attached complex, with the old
support fixed. Two vertex traces ensure that the new fold applies also
to all incident faces in the union. -/
theorem deletions_of_union {R K : PreAbstractSimplicialComplex V}
    {E S T : Finset V} (hTE : T ⊆ E)
    (old_on_new : ∀ v ∈ E, ({v} : Finset V) ∈ K → v ∈ T)
    (new_on_old : ∀ v ∈ S, ({v} : Finset V) ∈ R → v ∈ T)
    (selected : ∀ v ∈ S, ({v} : Finset V) ∈ K)
    (path : ReflTransGen (Delete K) S T) : ReflTransGen (Delete (R ⊔ K)) (E ∪ S) E := by
  have retained {A B : Finset V} (chain : ReflTransGen (Delete K) A B) : B ⊆ A := by
    induction chain with
    | refl => exact Finset.Subset.refl _
    | tail _ step ih =>
      obtain ⟨x, _, _, _, _, rfl, _⟩ := step
      exact (Finset.erase_subset _ _).trans ih
  induction path using ReflTransGen.head_induction_on with
  | refl =>
    rw [Finset.union_eq_left.mpr hTE]
  | @head A B step rest ih =>
    obtain ⟨x, p, hx, hp, hpx, rfl, grow⟩ := step
    have hxT : x ∉ T := fun h => Finset.notMem_erase _ _ (retained rest h)
    have hxE : x ∉ E := fun h => hxT (old_on_new x h (selected x hx))
    have hxR : ({x} : Finset V) ∉ R := fun h => hxT (new_on_old x hx h)
    have localStep : Delete (R ⊔ K) (E ∪ A) (E ∪ A.erase x) := by
      refine ⟨x, p, Finset.mem_union.mpr (.inr hx), Finset.mem_union.mpr (.inr hp),
        hpx, ?_, ?_⟩
      · ext v
        simp only [Finset.mem_union, Finset.mem_erase]
        constructor
        · rintro (hv | ⟨hv, ha⟩)
          · exact ⟨fun he => hxE (he ▸ hv), .inl hv⟩
          · exact ⟨hv, .inr ha⟩
        · rintro ⟨hv, he | ha⟩
          · exact .inl he
          · exact .inr ⟨hv, ha⟩
      · intro F hF hFA hxF
        have hFK : F ∈ K := by
          rcases (show F ∈ R ∨ F ∈ K from hF) with hR | hK
          · exact (hxR ((R.isRelLowerSet_faces hR).2
              (Finset.singleton_subset_iff.mpr hxF) (Finset.singleton_nonempty x))).elim
          · exact hK
        have hFA' : F ⊆ A := by
          intro v hv
          rcases Finset.mem_union.mp (hFA hv) with hE | ha
          · have hK := (K.isRelLowerSet_faces hFK).2
              (Finset.singleton_subset_iff.mpr hv) (Finset.singleton_nonempty v)
            exact Finset.mem_of_mem_erase (retained rest (old_on_new v hE hK))
          · exact ha
        exact (le_sup_right : K ≤ R ⊔ K) (grow F hFK hFA' hxF)
    exact .head localStep (ih (fun v hv => new_on_old v (Finset.mem_of_mem_erase hv))
      (fun v hv => selected v (Finset.mem_of_mem_erase hv)))

/-- After pruning an attachment, the induced complex on the old support
has the same faces as before the attachment. Its previous fold sequence
therefore continues inside the enlarged ambient complex. -/
theorem deletions_through_attachment {R K : PreAbstractSimplicialComplex V}
    {E S T final : Finset V} (hTE : T ⊆ E) (hTR : T ∈ R)
    (old_on_new : ∀ v ∈ E, ({v} : Finset V) ∈ K → v ∈ T)
    (new_on_old : ∀ v ∈ S, ({v} : Finset V) ∈ R → v ∈ T)
    (selected : ∀ v ∈ S, ({v} : Finset V) ∈ K)
    (attached : ReflTransGen (Delete K) S T)
    (retained : ReflTransGen (Delete R) E final) :
    ReflTransGen (Delete (R ⊔ K)) (E ∪ S) final := by
  have agrees {F : Finset V} (hF : F ∈ R ⊔ K) (hFE : F ⊆ E) : F ∈ R := by
    rcases (show F ∈ R ∨ F ∈ K from hF) with hFR | hFK
    · exact hFR
    · obtain ⟨hne, lower⟩ := K.isRelLowerSet_faces hFK
      have hFT : F ⊆ T := fun v hv =>
        old_on_new v (hFE hv) (lower (Finset.singleton_subset_iff.mpr hv)
          (Finset.singleton_nonempty v))
      exact (R.isRelLowerSet_faces hTR).2 hFT hne
  have lift : ReflTransGen (Delete (R ⊔ K)) E final := by
    have induction_result : ReflTransGen (Delete (R ⊔ K)) E final ∧ final ⊆ E := by
      induction retained with
      | refl => exact ⟨.refl, Finset.Subset.refl _⟩
      | tail _ step ih =>
        obtain ⟨x, p, hx, hp, hpx, rfl, grow⟩ := step
        have thisStep : Delete (R ⊔ K) _ _ :=
          ⟨x, p, hx, hp, hpx, rfl, fun F hF hFS hxF =>
            (le_sup_left : R ≤ R ⊔ K) (grow F (agrees hF (hFS.trans ih.2)) hFS hxF)⟩
        exact ⟨.tail ih.1 thisStep, (Finset.erase_subset _ _).trans ih.2⟩
    exact induction_result.1
  exact (deletions_of_union hTE old_on_new new_on_old selected attached).trans lift

/-- Attach pieces successively along faces and prune their support in
reverse. Each attachment contributes the two exact vertex traces used
by the relative local fold. -/
theorem categorical_of_attached_supports
    (m : ℕ) (K B : ℕ → PreAbstractSimplicialComplex V)
    (W S T : ℕ → Finset V) {p : V}
    (p_face : ({p} : Finset V) ∈ K 0)
    (initial : ReflTransGen (Delete (K 0)) (W 0) {p})
    (next_ambient : ∀ i < m, K (i + 1) = K i ⊔ B i)
    (next_support : ∀ i < m, W (i + 1) = W i ∪ S i)
    (gate : ∀ i < m, T i ∈ K i ∧ T i ⊆ W i)
    (old_on_new : ∀ i < m, ∀ v ∈ W i, ({v} : Finset V) ∈ B i → v ∈ T i)
    (new_on_old : ∀ i < m, ∀ v ∈ S i, ({v} : Finset V) ∈ K i → v ∈ T i)
    (selected : ∀ i < m, ∀ v ∈ S i, ({v} : Finset V) ∈ B i)
    (local_folds : ∀ i < m, ReflTransGen (Delete (B i)) (S i) (T i)) :
    Categorical (facesOn (K m) (W m)) := by
  have path (i : ℕ) (hi : i ≤ m) : ReflTransGen (Delete (K i)) (W i) {p} := by
    induction i with
    | zero => exact initial
    | succ i ih =>
      have him : i < m := hi
      rw [next_ambient i him, next_support i him]
      exact deletions_through_attachment (gate i him).2 (gate i him).1
        (old_on_new i him) (new_on_old i him) (selected i him) (local_folds i him)
        (ih (Nat.le_of_lt him))
  have contains_initial (i : ℕ) (hi : i ≤ m) : K 0 ≤ K i := by
    induction i with
    | zero => exact le_rfl
    | succ i ih =>
      have him : i < m := hi
      rw [next_ambient i him]
      exact (ih (Nat.le_of_lt him)).trans le_sup_left
  obtain ⟨f, hf, lands⟩ := relative_fence_of_deletions _ (path m le_rfl)
  let anchor : Face (K m) := ⟨{p}, contains_initial m le_rfl p_face⟩
  let A := facesOn (K m) (W m)
  let E := facesOn (K m) {p}
  have forget {a b : FixedOrderMaps A E}
      (rel : Relation.EqvGen (fun a b : FixedOrderMaps A E => a.val ≤ b.val) a b) :
      Relation.EqvGen (· ≤ ·) a.val b.val := by
    induction rel with
    | rel _ _ h => exact .rel _ _ h
    | refl => exact .refl _
    | symm _ _ _ ih => exact .symm _ _ ih
    | trans _ _ _ _ _ ih₁ ih₂ => exact .trans _ _ _ ih₁ ih₂
  have related := forget hf
  exact ⟨anchor, .trans _ _ _ related (.rel _ _ fun x => lands x)⟩

end FoldGluing

section UniqueCofacetReduction

open AmbientMarkSupport (categorical_aboveMarks_of_hitting_supports)
open BarycentricGraphDistance (Face)
open ConnectedCategoryGraft (Categorical)
open MarkCofaceNerve
  (NerveFace aboveMarks cofacetNerve mem_cofacetNerve_iff_common_cofacet unionMarks)
open Relation (EqvGen)

variable {V : Type*} [DecidableEq V] {K : PreAbstractSimplicialComplex V}

def HitsSupport (W : Finset V) (e : Face K) : Prop := (e.val ∩ W).Nonempty

/-- An isolated mark shares no maximal cofacet with another mark. -/
def IsolatedMark (E : Finset (Face K)) (e : Face K) : Prop :=
  ∀ c : Face K, IsMax c → e ≤ c → ¬ ∃ m ∈ E, m ≠ e ∧ m ≤ c

theorem singleton_of_isolatedMark [Finite (Face K)] {E : Finset (Face K)}
    {e : Face K} {s : NerveFace K E} (hiso : IsolatedMark E e) (he : e ∈ s.val) :
    s.val = {e} := by
  obtain ⟨_, hE, c, hcmax, hc⟩ := mem_cofacetNerve_iff_common_cofacet.mp s.property
  have hmax : IsMax c := fun d hcd => le_of_eq (hcmax d hcd)
  refine Finset.Subset.antisymm ?_ (Finset.singleton_subset_iff.mpr he)
  intro m hm
  apply Finset.mem_singleton.mpr
  by_contra hme
  exact hiso c hmax (hc e he) ⟨m, hE hm, hme, hc m hm⟩

/-- Replace all nonisolated marks disjoint from `W` at once. The union of a
face with its image gives the middle step of the nerve fence. Any unhit mark
in the image was already an isolated singleton in the original nerve. -/
theorem exists_simultaneous_mark_deletion [Finite (Face K)]
    (E : Finset (Face K)) (W : Finset V)
    (unique : ∀ e ∈ E, ¬ HitsSupport W e → ∃! c : Face K, IsMax c ∧ e ≤ c)
    (shared : ∀ e ∈ E, ¬ HitsSupport W e → ∀ c : Face K, IsMax c → e ≤ c →
      (∃ m ∈ E, m ≠ e ∧ m ≤ c) → ∃ w ∈ E, w ≤ c ∧ HitsSupport W w) :
    ∃ (f : Face K → Face K) (q mid : NerveFace K E →o NerveFace K E),
      (∀ e ∈ E, HitsSupport W e ∨ IsolatedMark E e → f e = e) ∧
      (∀ s, (q s).val = s.val.image f) ∧
      (∀ s, (mid s).val = s.val ∪ (q s).val) ∧
      OrderHom.id ≤ mid ∧ q ≤ mid ∧
      ∀ s e, e ∈ (q s).val → ¬ HitsSupport W e →
        IsolatedMark E e ∧ s.val = {e} ∧ (q s).val = {e} := by
  classical
  have replacement (e : Face K) : ∃ r : Face K,
      (e ∈ E → r ∈ E) ∧
      (∀ c : Face K, IsMax c → e ≤ c → r ≤ c) ∧
      (HitsSupport W e ∨ IsolatedMark E e → r = e) ∧
      (e ∈ E → ¬ HitsSupport W r → r = e ∧ IsolatedMark E e) := by
    by_cases he : e ∈ E
    · by_cases hkeep : HitsSupport W e ∨ IsolatedMark E e
      · exact ⟨e, fun _ => he, fun _ _ h => h, fun _ => rfl,
          fun _ hmiss => ⟨rfl, hkeep.resolve_left hmiss⟩⟩
      · have hmiss : ¬ HitsSupport W e := fun h => hkeep (Or.inl h)
        have hshared : ∃ c : Face K, IsMax c ∧ e ≤ c ∧ ∃ m ∈ E, m ≠ e ∧ m ≤ c := by
          by_contra h
          exact hkeep (Or.inr (fun c hmax hec hm => h ⟨c, hmax, hec, hm⟩))
        obtain ⟨c, hcmax, hec, hm⟩ := hshared
        obtain ⟨w, hw, hwc, hhit⟩ := shared e he hmiss c hcmax hec hm
        obtain ⟨d, _, hd⟩ := unique e he hmiss
        refine ⟨w, fun _ => hw, ?_, fun h => (hkeep h).elim, fun _ h => (h hhit).elim⟩
        intro c' hc'max hec'
        have hc' : c' = c := (hd c' ⟨hc'max, hec'⟩).trans (hd c ⟨hcmax, hec⟩).symm
        rwa [hc']
    · exact ⟨e, fun h => (he h).elim, fun _ _ h => h, fun _ => rfl,
        fun h _ => (he h).elim⟩
  choose f hfE hfCarrier hfFixed hfSurvives using replacement
  have carried (s : NerveFace K E) :
      s.val.image f ∈ cofacetNerve K E ∧ s.val ∪ s.val.image f ∈ cofacetNerve K E := by
    obtain ⟨hs, hE, c, hcmax, hc⟩ := mem_cofacetNerve_iff_common_cofacet.mp s.property
    have hmax : IsMax c := fun d hcd => le_of_eq (hcmax d hcd)
    have hImageE : s.val.image f ⊆ E := by
      intro w hw
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hw
      exact hfE e (hE he)
    have hImageC : ∀ w ∈ s.val.image f, w ≤ c := by
      intro w hw
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hw
      exact hfCarrier e c hmax (hc e he)
    refine ⟨mem_cofacetNerve_iff_common_cofacet.mpr ⟨hs.image f, hImageE, c, hcmax, hImageC⟩,
      mem_cofacetNerve_iff_common_cofacet.mpr ?_⟩
    refine ⟨Finset.Nonempty.mono Finset.subset_union_left hs,
      Finset.union_subset hE hImageE, c, hcmax, ?_⟩
    intro w hw
    exact (Finset.mem_union.mp hw).elim (hc w) (hImageC w)
  let q : NerveFace K E →o NerveFace K E :=
    ⟨fun s => ⟨s.val.image f, (carried s).1⟩, fun _ _ h => Finset.image_subset_image h⟩
  let mid : NerveFace K E →o NerveFace K E :=
    ⟨fun s => ⟨s.val ∪ s.val.image f, (carried s).2⟩,
      fun _ _ h => Finset.union_subset_union h (Finset.image_subset_image h)⟩
  refine ⟨f, q, mid, fun e _ => hfFixed e, fun _ => rfl, fun _ => rfl,
    fun _ => Finset.subset_union_left, fun _ => Finset.subset_union_right, ?_⟩
  intro s w hw hmiss
  change w ∈ s.val.image f at hw
  obtain ⟨e, he, hfe⟩ := Finset.mem_image.mp hw
  have hsE := (mem_cofacetNerve_iff_common_cofacet.mp s.property).2.1
  have hmissImage : ¬ HitsSupport W (f e) := by simpa only [hfe] using hmiss
  obtain ⟨hfixed, hiso⟩ := hfSurvives e (hsE he) hmissImage
  have hwe : w = e := hfe.symm.trans hfixed
  rw [hwe]
  have hs := singleton_of_isolatedMark (s := s) hiso he
  refine ⟨hiso, hs, ?_⟩
  change s.val.image f = {e}
  rw [hs, Finset.image_singleton, hfixed]

/-- Use `W` on the components whose reduced marks hit it, and one vertex of
the mark on each isolated unhit component. -/
theorem categorical_aboveMarks_of_unique_cofacets [Finite (Face K)]
    (E : Finset (Face K)) (W : Finset V)
    (unique : ∀ e ∈ E, ¬ HitsSupport W e → ∃! c : Face K, IsMax c ∧ e ≤ c)
    (shared : ∀ e ∈ E, ¬ HitsSupport W e → ∀ c : Face K, IsMax c → e ≤ c →
      (∃ m ∈ E, m ≠ e ∧ m ≤ c) → ∃ w ∈ E, w ≤ c ∧ HitsSupport W w)
    (supportCat : Categorical {s : Face K | s.val ⊆ W})
    (p : Face K) (connected : ∀ c : Face K, EqvGen (· ≤ ·) c p) :
    Categorical (aboveMarks E) := by
  classical
  obtain ⟨_, q, mid, _, _, _, up, down, unhit⟩ :=
    exists_simultaneous_mark_deletion E W unique shared
  have hq : EqvGen (· ≤ ·) OrderHom.id q :=
    .trans _ _ _ (.rel _ _ up) (.symm _ _ (.rel _ _ down))
  let label (s : NerveFace K E) : Option (Face K) :=
    if h : ∃ e ∈ (q s).val, ¬ HitsSupport W e then some h.choose else none
  have labelEq ⦃s t : NerveFace K E⦄ (hst : s ≤ t) : label s = label t := by
    by_cases ht : ∃ e ∈ (q t).val, ¬ HitsSupport W e
    · obtain ⟨e, he, hmiss⟩ := ht
      have htSingleton := (unhit t e he hmiss).2.1
      have hsNonempty := ((cofacetNerve K E).isRelLowerSet_faces s.property).1
      have hsSubset : s.val ⊆ ({e} : Finset (Face K)) := by
        rw [← htSingleton]
        exact hst
      have hsSingleton := hsNonempty.subset_singleton_iff.mp hsSubset
      exact congrArg label (Subtype.ext (hsSingleton.trans htSingleton.symm))
    · have hs : ¬ ∃ e ∈ (q s).val, ¬ HitsSupport W e := by
        rintro ⟨e, he, hmiss⟩
        exact ht ⟨e, q.monotone hst he, hmiss⟩
      simp only [label, dif_neg hs, dif_neg ht]
  let vertex (e : Face K) : V := ((K.isRelLowerSet_faces e.property).1).choose
  have vertex_mem (e : Face K) : vertex e ∈ e.val :=
    ((K.isRelLowerSet_faces e.property).1).choose_spec
  let support : Option (Face K) → Finset V
    | none => W
    | some e => {vertex e}
  have mark_le_union (s : NerveFace K E) {e : Face K} (he : e ∈ s.val) :
      e.val ⊆ (unionMarks K E s).val :=
    Finset.subset_biUnion_of_mem Subtype.val he
  have hit (s : NerveFace K E) : ((unionMarks K E (q s)).val ∩ support (label s)).Nonempty := by
    by_cases hs : ∃ e ∈ (q s).val, ¬ HitsSupport W e
    · rw [show label s = some hs.choose from dif_pos hs]
      exact ⟨vertex hs.choose, Finset.mem_inter.mpr
        ⟨mark_le_union (q s) hs.choose_spec.1 (vertex_mem hs.choose), Finset.mem_singleton_self _⟩⟩
    · rw [show label s = none from dif_neg hs]
      obtain ⟨e, he⟩ := ((cofacetNerve K E).isRelLowerSet_faces (q s).property).1
      have heHit : HitsSupport W e := by
        by_contra hmiss
        exact hs ⟨e, he, hmiss⟩
      obtain ⟨v, hv⟩ := heHit
      obtain ⟨hve, hvW⟩ := Finset.mem_inter.mp hv
      exact ⟨v, Finset.mem_inter.mpr ⟨mark_le_union (q s) he hve, hvW⟩⟩
  have categoricalSupport (i : Option (Face K)) : Categorical {s : Face K | s.val ⊆ support i} := by
    cases i with
    | none => exact supportCat
    | some e =>
        let a : Face K := ⟨{vertex e}, (K.isRelLowerSet_faces e.property).2
          (Finset.singleton_subset_iff.mpr (vertex_mem e)) (Finset.singleton_nonempty _)⟩
        exact ⟨a, .rel _ _ (fun s => s.property)⟩
  exact categorical_aboveMarks_of_hitting_supports E q hq label labelEq support
    hit categoricalSupport p connected

end UniqueCofacetReduction

end D5.S3.Topology.StableCategory.CappedCycleAssembly
