/- GID: D5/S3/Geometry/Convex/Resolution/Shrinkability
   generality: G
   mirror-B: D5/B/S3/Geometry/Convex/Resolution/Shrinkability
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Shrinkable fibres are exactly the proper nonsingleton sets satisfying the two rooted-support tests. -/

import D5.S3.Geometry.Convex.Resolution.Basic

/-!
A nonsingleton resolution fibre is over a globally extreme base point.
Its internal rooted supports remain inside the fibre, and external rooted
supports satisfy vertex replacement. Conversely, these two conditions
construct a resolution with the proposed fibre and singleton other fibres.
Cantone, Doignon, Giarlotta and Watson, *Resolutions of Convex Geometries*,
arXiv:2103.01581v1, Problem 4.7 (journal Problem 47).
-/

set_option autoImplicit false

namespace D5.S3.Geometry.Convex

open Finset

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [DecidableEq E]

/-- The internal closure identity. -/
theorem internal_closure_identity {X S A : Finset E}
    (hSX : S ⊆ X) (hAX : A ⊆ X) (hI : Internal X S) :
    close X A ∩ S = close S (A ∩ S) := by
  ext r
  simp only [Finset.mem_inter, mem_close]
  constructor
  · rintro ⟨⟨hrX, hrH⟩, hrS⟩
    refine ⟨hrS, ?_⟩
    by_cases hrA : r ∈ A
    · exact subset_convexHull ℝ _ (Finset.mem_inter.mpr ⟨hrA, hrS⟩)
    · obtain ⟨C, hCA, hC⟩ := exists_rootedSimplex hrX hAX hrA hrH
      exact convexHull_mono (Finset.subset_inter hCA (hI hC hrS)) hC.support_mem
  · rintro ⟨hrS, hrH⟩
    exact ⟨⟨hSX hrS, convexHull_mono Finset.inter_subset_left hrH⟩, hrS⟩

/-- Collapsing all points of the proposed fibre to a representative. -/
def collapse (S : Finset E) (s : E) (x : E) : E := if x ∈ S then s else x

def projection (S : Finset E) (s : E) (A : Finset E) : Finset E :=
  A.image (collapse S s)

theorem mem_projection {S A : Finset E} {s x : E} (hs : s ∈ S) :
    x ∈ projection S s A ↔ (x ∈ A ∧ x ∉ S) ∨ (x = s ∧ (A ∩ S).Nonempty) := by
  simp only [projection, Finset.mem_image, collapse]
  constructor
  · rintro ⟨y, hy, hxy⟩
    by_cases hyS : y ∈ S
    · right
      exact ⟨(ite_eq_left hyS ▸ hxy).symm, ⟨y, Finset.mem_inter.mpr ⟨hy, hyS⟩⟩⟩
    · left
      rw [ite_eq_right hyS] at hxy
      exact hxy ▸ ⟨hy, hyS⟩
  · rintro (⟨hxA, hxS⟩ | ⟨rfl, t, ht⟩)
    · exact ⟨x, hxA, ite_eq_right hxS⟩
    · exact ⟨t, (Finset.mem_inter.mp ht).1, ite_eq_left (Finset.mem_inter.mp ht).2⟩

theorem projection_subset {X S A : Finset E} {s : E} (hs : s ∈ S)
    (hAX : A ⊆ X) : projection S s A ⊆ insert s (X \ S) := by
  intro x hx
  rcases (mem_projection hs).mp hx with ⟨hxA, hxS⟩ | ⟨rfl, _⟩
  · exact Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hAX hxA, hxS⟩)
  · exact Finset.mem_insert_self _ _

theorem representative_extreme {X S : Finset E} {s : E}
    (hSX : S ⊆ X) (hs : s ∈ S) (hI : Internal X S) :
    extreme (insert s (X \ S)) s := by
  refine ⟨Finset.mem_insert_self _ _, ?_⟩
  have hnot : s ∉ X \ S := by simp [hs]
  rw [Finset.erase_insert hnot]
  intro hh
  obtain ⟨C, hCsub, hC⟩ := exists_rootedSimplex (hSX hs) Finset.sdiff_subset hnot hh
  have hempty : C = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro c hc
    exact (Finset.mem_sdiff.mp (hCsub hc)).2 (hI hC hs hc)
  simpa [hempty, convexHull_empty] using hC.support_mem

/-- The external closure identity, using the already compiled equivalence for T2. -/
theorem external_closure_identity {X S A : Finset E} {s : E}
    (hSX : S ⊆ X) (hAX : A ⊆ X) (hs : s ∈ S) (hR : Replacement X S) :
    close X A \ S = close (X \ S) (projection S s A) := by
  have hT := (t2_iff_replacement hSX).mpr hR
  ext r
  simp only [Finset.mem_sdiff, mem_close]
  constructor
  · rintro ⟨⟨hrX, hrH⟩, hrS⟩
    refine ⟨⟨hrX, hrS⟩, ?_⟩
    by_cases hrA : r ∈ A
    · exact subset_convexHull ℝ _ ((mem_projection hs).mpr (Or.inl ⟨hrA, hrS⟩))
    · obtain ⟨C, hCA, hC⟩ := exists_rootedSimplex hrX hAX hrA hrH
      by_cases hCS : (C ∩ S).Nonempty
      · obtain ⟨v, hv, hreplace⟩ := hR hC hrS hCS
        apply convexHull_mono (s := (↑(insert s (C.erase v)) : Set E)) _ (hreplace s hs)
        intro x hx
        rcases Finset.mem_insert.mp hx with rfl | hx
        · exact (mem_projection hs).mpr (Or.inr ⟨rfl, by
            obtain ⟨t, ht⟩ := hCS
            exact ⟨t, Finset.mem_inter.mpr ⟨hCA (Finset.mem_inter.mp ht).1, (Finset.mem_inter.mp ht).2⟩⟩⟩)
        · obtain ⟨hne, hxC⟩ := Finset.mem_erase.mp hx
          exact (mem_projection hs).mpr (Or.inl ⟨hCA hxC, fun hxS => by
            have hh := Finset.mem_inter.mpr ⟨hxC, hxS⟩
            rw [hv] at hh
            exact hne (Finset.mem_singleton.mp hh)⟩)
      · apply convexHull_mono (s := (C : Set E)) _ hC.support_mem
        intro x hx
        exact (mem_projection hs).mpr (Or.inl ⟨hCA hx, fun hxS => hCS ⟨x, Finset.mem_inter.mpr ⟨hx, hxS⟩⟩⟩)
  · rintro ⟨⟨hrX, hrS⟩, hrH⟩
    refine ⟨⟨hrX, ?_⟩, hrS⟩
    by_cases hrA : r ∈ A
    · exact subset_convexHull ℝ _ hrA
    · by_cases hAS : (A ∩ S).Nonempty
      · let D := insert r A
        have hrD : D.erase r = A := Finset.erase_insert hrA
        have hDX : D ⊆ X := Finset.insert_subset hrX hAX
        have hDS : (D ∩ S).Nonempty := by
          obtain ⟨t, ht⟩ := hAS
          exact ⟨t, Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_inter.mp ht).1, (Finset.mem_inter.mp ht).2⟩⟩
        by_contra hn
        have he : extreme D r := ⟨Finset.mem_insert_self _ _, by simpa [hrD] using hn⟩
        apply (hT D hDX hDS r he hrS).2
        apply convexHull_mono (s := (projection S s A : Set E)) _ hrH
        intro x hx
        rcases (mem_projection hs).mp hx with ⟨hxA, _⟩ | ⟨rfl, _⟩
        · exact Finset.mem_erase.mpr ⟨fun e => hrA (e ▸ hxA), Finset.mem_union_left _ (Finset.mem_insert_of_mem hxA)⟩
        · exact Finset.mem_erase.mpr ⟨fun e => hrS (e ▸ hs), Finset.mem_union_right _ hs⟩
      · apply convexHull_mono (s := (projection S s A : Set E)) _ hrH
        intro x hx
        rcases (mem_projection hs).mp hx with ⟨hxA, _⟩ | ⟨_, hh⟩
        · exact hxA
        · exact (hAS hh).elim

theorem canonical_fibre {X S : Finset E} {s : E} (hSX : S ⊆ X) (hs : s ∈ S) :
    fibre X (collapse S s) s = S := by
  ext x
  simp only [mem_fibre, collapse]
  by_cases hx : x ∈ S
  · simp [hx, hSX hx]
  · simp [hx, show x ≠ s from fun h => hx (h ▸ hs)]

theorem canonical_other_fibre {X S : Finset E} {s b : E}
    (hs : s ∈ S) (hb : b ≠ s) :
    fibre X (collapse S s) b ⊆ {b} := by
  intro x hx
  have hh := (mem_fibre.mp hx).2
  by_cases hxS : x ∈ S
  · simp [collapse, hxS, hb.symm] at hh
  · simpa [collapse, hxS] using hh

theorem close_on_subsingleton {F A : Finset E} {b : E}
    (hF : F ⊆ {b}) (hA : A ⊆ F) : close F A = A := by
  apply Finset.Subset.antisymm _ (subset_close hA)
  intro x hx
  have hxb := Finset.mem_singleton.mp (hF (mem_close.mp hx).1)
  have hne : A.Nonempty := by
    by_contra hn
    have hempty : A = ∅ := Finset.not_nonempty_iff_eq_empty.mp hn
    simpa [hempty] using (mem_close.mp hx).2
  obtain ⟨a, ha⟩ := hne
  have hab := Finset.mem_singleton.mp (hF (hA ha))
  exact (hxb.trans hab.symm) ▸ ha

theorem canonical_projection_ground {X S : Finset E} {s : E}
    (hSX : S ⊆ X) (hs : s ∈ S) :
    X.image (collapse S s) = insert s (X \ S) := by
  ext x
  change x ∈ projection S s X ↔ _
  rw [mem_projection hs]
  simp only [Finset.mem_insert, Finset.mem_sdiff]
  have hne : (X ∩ S).Nonempty := ⟨s, Finset.mem_inter.mpr ⟨hSX hs, hs⟩⟩
  simp [hne, or_comm]

/-- Direct construction of a resolution of the affine geometry, with one
    possible non-singleton fibre, over a representative in S. -/
noncomputable def canonical_resolution {X S : Finset E} {s : E}
    (hSX : S ⊆ X) (hs : s ∈ S) (hI : Internal X S) (hR : Replacement X S) :
    Resolution X E where
  Y := insert s (X \ S)
  p := collapse S s
  surj := canonical_projection_ground hSX hs
  base := affineGeometry _
  fibers := fun b => affineGeometry _
  resolves := by
    intro A hAX
    let Y := insert s (X \ S)
    let P := projection S s A
    have hPY : P ⊆ Y := projection_subset hs hAX
    have he := representative_extreme hSX hs hI
    have hsH : s ∈ close Y P ↔ s ∈ P := by
      constructor
      · intro h
        by_contra hn
        apply he.2
        apply convexHull_mono (s := (P : Set E)) _ (mem_close.mp h).2
        intro x hx
        exact Finset.mem_erase.mpr ⟨fun eq => hn (eq ▸ hx), hPY hx⟩
      · intro h; exact subset_close hPY h
    have hbase : close Y P = P ↔ close (X \ S) P = A \ S := by
      constructor
      · intro hh
        ext x
        simp only [mem_close, Finset.mem_sdiff]
        constructor
        · rintro ⟨⟨hxX, hxS⟩, hxH⟩
          have hx : x ∈ close Y P := mem_close.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hxX, hxS⟩), hxH⟩
          rw [hh] at hx
          rcases (mem_projection hs).mp hx with h | ⟨rfl, _⟩
          · exact h
          · exact (hxS hs).elim
        · rintro ⟨hxA, hxS⟩
          exact ⟨⟨hAX hxA, hxS⟩, subset_convexHull ℝ _ ((mem_projection hs).mpr (Or.inl ⟨hxA, hxS⟩))⟩
      · intro hh
        apply Finset.Subset.antisymm _ (subset_close hPY)
        intro x hx
        by_cases hxs : x = s
        · subst x
          exact hsH.mp hx
        · obtain ⟨hxY, hxH⟩ := mem_close.mp hx
          have hxO := (Finset.mem_insert.mp hxY).resolve_left hxs
          have hx' : x ∈ close (X \ S) P := mem_close.mpr ⟨hxO, hxH⟩
          rw [hh] at hx'
          exact (mem_projection hs).mpr (Or.inl (Finset.mem_sdiff.mp hx'))
    have hwhole (b : E) (hb : b ∈ P) (hn : b ∈ close Y (P.erase b)) :
        fibre X (collapse S s) b ⊆ A := by
      by_cases hbs : b = s
      · subst b
        exact (he.2 (convexHull_mono (fun x hx => Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, hPY (Finset.mem_of_mem_erase hx)⟩) (mem_close.mp hn).2)).elim
      · have hbA : b ∈ A := by
          rcases (mem_projection hs).mp hb with hh | ⟨eq, _⟩
          · exact hh.1
          · exact (hbs eq).elim
        intro x hx
        have hxb := Finset.mem_singleton.mp (canonical_other_fibre hs hbs hx)
        exact hxb ▸ hbA
    have htrace : (∀ b ∈ P, close (fibre X (collapse S s) b) (A ∩ fibre X (collapse S s) b) =
          A ∩ fibre X (collapse S s) b) ↔ close S (A ∩ S) = A ∩ S := by
      constructor
      · intro hh
        by_cases hAS : (A ∩ S).Nonempty
        · have h := hh s ((mem_projection hs).mpr (Or.inr ⟨rfl, hAS⟩))
          simpa [canonical_fibre hSX hs] using h
        · simp [Finset.not_nonempty_iff_eq_empty.mp hAS, close_empty]
      · intro hh b hb
        by_cases hbs : b = s
        · subst b
          simpa [canonical_fibre hSX hs] using hh
        · exact close_on_subsingleton (canonical_other_fibre hs hbs) Finset.inter_subset_right
    change close X A = A ↔ close Y P = P ∧
      (∀ b ∈ P, close (fibre X (collapse S s) b) (A ∩ fibre X (collapse S s) b) =
        A ∩ fibre X (collapse S s) b) ∧
      (∀ b ∈ P, b ∈ close Y (P.erase b) → fibre X (collapse S s) b ⊆ A)
    rw [hbase, htrace]
    have hinside := internal_closure_identity hSX hAX hI
    have houtside := external_closure_identity hSX hAX hs hR
    constructor
    · intro h
      exact ⟨houtside.symm.trans (congrArg (fun T => T \ S) h),
        hinside.symm.trans (congrArg (fun T => T ∩ S) h), hwhole⟩
    · rintro ⟨ho, hi, _⟩
      calc
        close X A = (close X A \ S) ∪ (close X A ∩ S) := (Finset.sdiff_union_inter _ _).symm
        _ = A \ S ∪ (A ∩ S) := by rw [houtside, hinside, ho, hi]
        _ = A := Finset.sdiff_union_inter _ _

namespace Resolution

variable {B : Type*} [DecidableEq B] {X : Finset E} (R : Resolution X B)

/-- Theorem 4.3: a non-singleton fibre of a resolution of an affine geometry lies
    over a globally extreme base point. The base is an arbitrary finite convex geometry. -/
theorem nonsingleton_fibre_extreme {b : B} (hb : b ∈ R.Y)
    (hbig : 1 < (fibre X R.p b).card) :
    b ∉ R.base.cl (R.Y.erase b) := by
  intro hn
  obtain ⟨a, ha, c, hc, hac⟩ := Finset.one_lt_card.mp hbig
  obtain ⟨haX, hap⟩ := mem_fibre.mp ha
  obtain ⟨hcX, hcp⟩ := mem_fibre.mp hc
  let T := R.pullback (R.Y.erase b)
  have hTX : T ⊆ X := fun _ h => (R.mem_pullback.mp h).1
  have hTim : T.image R.p = R.Y.erase b := R.image_pullback (Finset.erase_subset _ _)
  have hmiss : b ∉ T.image R.p := by rw [hTim]; exact Finset.notMem_erase _ _
  have hbcl : b ∈ R.base.cl (T.image R.p) := by rwa [hTim]
  have haT : a ∉ T := by
    intro h
    exact hmiss (Finset.mem_image.mpr ⟨a, h, hap⟩)
  have haH := (mem_close.mp (R.whole_fibre_of_generated hTX hbcl hmiss ha)).2
  obtain ⟨C, hCT, hC⟩ := exists_rootedSimplex haX hTX haT haH
  have hmC : b ∉ C.image R.p :=
    fun h => hmiss (Finset.image_subset_image hCT h)
  have hbC : b ∈ R.base.cl (C.image R.p) := by
    rw [← R.projection_closure hC.support_subset]
    exact Finset.mem_image.mpr ⟨a, mem_close.mpr ⟨haX, hC.support_mem⟩, hap⟩
  have hcH := (mem_close.mp (R.whole_fibre_of_generated hC.support_subset hbC hmC hc)).2
  obtain ⟨t, ht, hc'⟩ := rooted_exchange hC hcH
  let D := C.erase t
  have hDX : D ⊆ X := (Finset.erase_subset _ _).trans hC.support_subset
  have hmD : b ∉ D.image R.p :=
    fun h => hmC (Finset.image_subset_image (Finset.erase_subset _ _) h)
  have hno : b ∉ R.base.cl (D.image R.p) := by
    intro h
    exact hC.minimal t ht (mem_close.mp (R.whole_fibre_of_generated hDX h hmD ha)).2
  let U := insert a D
  have hUX : U ⊆ X := Finset.insert_subset haX hDX
  have hUim : U.image R.p = insert b (D.image R.p) := by simp [U, hap]
  have hbU : b ∈ U.image R.p := by rw [hUim]; exact Finset.mem_insert_self _ _
  have heU : b ∉ R.base.cl ((U.image R.p).erase b) := by
    rwa [hUim, Finset.erase_insert hmD]
  let P := R.base.cl (U.image R.p)
  have hbP : b ∈ P := R.base.extensive (R.image_subset hUX) hbU
  have heP := R.base.extreme_stable (R.image_subset hUX) hbU heU
  have haCl : (R.fibers b).Closed {a} := by
    have h := R.singleton_fibre_closed haX
    rwa [hap] at h
  have hW := R.withTrace_closed (R.base.closed_cl (U.image R.p)) hbP heP haCl
    (Finset.singleton_nonempty a)
  have hUW : U ⊆ R.withTrace P b {a} := by
    intro x hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact R.mem_withTrace.mpr (Or.inr (Finset.mem_singleton_self _))
    · have hxU : x ∈ U := Finset.mem_insert_of_mem hx
      refine R.mem_withTrace.mpr (Or.inl ⟨hDX hx, R.base.extensive (R.image_subset hUX)
        (Finset.mem_image_of_mem _ hxU), ?_⟩)
      intro hxb
      exact hmD (Finset.mem_image.mpr ⟨x, hx, hxb⟩)
  have hcW := close_mono X hUW (mem_close.mpr ⟨hcX, hc'⟩)
  rw [hW] at hcW
  rcases R.mem_withTrace.mp hcW with h | h
  · exact h.2.2 hcp
  · exact hac (Finset.mem_singleton.mp h).symm

/-- Internal rooted supports are forced by the genuine resolution semantics. -/
theorem internal_of_extreme_fibre {b : B} (hb : b ∈ R.Y)
    (he : b ∉ R.base.cl (R.Y.erase b)) :
    Internal X (fibre X R.p b) := by
  intro r C hC hrF
  let F := fibre X R.p b
  let A := C ∩ F
  have hrp := (mem_fibre.mp hrF).2
  have hrC : r ∈ close X C := mem_close.mpr ⟨hC.root_mem, hC.support_mem⟩
  have hbcl : b ∈ R.base.cl (C.image R.p) := by
    rw [← R.projection_closure hC.support_subset]
    exact Finset.mem_image.mpr ⟨r, hrC, hrp⟩
  have hbim : b ∈ C.image R.p := by
    by_contra hn
    apply he
    exact R.base.mono (show C.image R.p ⊆ R.Y.erase b from fun x hx => Finset.mem_erase.mpr ⟨fun e => hn (e ▸ hx),
      R.image_subset hC.support_subset hx⟩) hbcl
  have hAne : A.Nonempty := by
    obtain ⟨x, hx, hxp⟩ := Finset.mem_image.mp hbim
    exact ⟨x, Finset.mem_inter.mpr ⟨hx, mem_fibre.mpr ⟨hC.support_subset hx, hxp⟩⟩⟩
  have hAF : A ⊆ F := Finset.inter_subset_right
  have hAX : A ⊆ X := hAF.trans (R.fibre_subset b)
  let D := (R.fibers b).cl A
  have hAD : A ⊆ D := (R.fibers b).extensive hAF
  have hDne : D.Nonempty := hAne.mono hAD
  have hW := R.withTrace_closed R.base.closed_ground hb he ((R.fibers b).closed_cl A) hDne
  have hCW : C ⊆ R.withTrace R.Y b D := by
    intro x hx
    by_cases hxb : R.p x = b
    · exact R.mem_withTrace.mpr (Or.inr (hAD (Finset.mem_inter.mpr ⟨hx,
        mem_fibre.mpr ⟨hC.support_subset hx, hxb⟩⟩)))
    · exact R.mem_withTrace.mpr (Or.inl ⟨hC.support_subset hx,
        R.image_subset hC.support_subset (Finset.mem_image_of_mem _ hx), hxb⟩)
  have hrW := close_mono X hCW hrC
  rw [hW] at hrW
  have hrD : r ∈ D := by
    rcases R.mem_withTrace.mp hrW with h | h
    · exact (h.2.2 hrp).elim
    · exact h
  have hclosedA := (R.resolves _ (close_subset X A)).mp (close_idem X A)
  have hbimA : b ∈ (close X A).image R.p := by
    obtain ⟨x, hx⟩ := hAne
    exact Finset.mem_image.mpr ⟨x, subset_close hAX hx, (mem_fibre.mp (hAF hx)).2⟩
  have hDclose : D ⊆ close X A ∩ F :=
    (R.fibers b).cl_le_closed (Finset.subset_inter (subset_close hAX) hAF)
      (hclosedA.2.1 b hbimA)
  intro x hx
  by_contra hxf
  apply hC.minimal x hx
  apply convexHull_mono (s := (A : Set E)) _ (mem_close.mp (Finset.mem_inter.mp (hDclose hrD)).1).2
  intro y hy
  obtain ⟨hyC, hyF⟩ := Finset.mem_inter.mp hy
  exact Finset.mem_erase.mpr ⟨fun eq => hxf (eq ▸ hyF), hyC⟩

theorem necessary {b : B} (hb : b ∈ R.Y) (hbig : 1 < (fibre X R.p b).card) :
    Internal X (fibre X R.p b) ∧ Replacement X (fibre X R.p b) :=
  ⟨R.internal_of_extreme_fibre hb (R.nonsingleton_fibre_extreme hb hbig),
    (t2_iff_replacement (R.fibre_subset b)).mp (R.t2_of_fibre b)⟩

end Resolution

universe u

/-- Shrinkability means appearing as a fibre of size at least two in a
    genuine resolution with base size at least two. Labels can be chosen
    in any type of the same universe as the ambient point type. -/
def Shrinkable {E : Type u} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
    (X S : Finset E) : Prop :=
  ∃ (B : Type u) (_ : DecidableEq B) (R : Resolution X B) (b : B),
    b ∈ R.Y ∧ 1 < R.Y.card ∧ fibre X R.p b = S ∧ 1 < S.card

/-- Problem 4.7, for every eligible proposed fibre. -/
theorem shrinkable_iff_internal_replacement {X S : Finset E}
    (hSX : S ⊆ X) (hbig : 1 < S.card) (hproper : S.card < X.card) :
    Shrinkable X S ↔ Internal X S ∧ Replacement X S := by
  constructor
  · rintro ⟨B, inst, R, b, hb, _, hf, _⟩
    have h := R.necessary hb (show 1 < (fibre X R.p b).card by rwa [hf])
    rwa [hf] at h
  · rintro ⟨hI, hR⟩
    obtain ⟨s, hs⟩ := Finset.card_pos.mp (lt_trans Nat.zero_lt_one hbig)
    let R := canonical_resolution hSX hs hI hR
    have hY : 1 < R.Y.card := by
      change 1 < (insert s (X \ S)).card
      have hnot : s ∉ X \ S := by simp [hs]
      rw [Finset.card_insert_of_notMem hnot]
      have hcard := Finset.card_sdiff_add_card_eq_card hSX
      omega
    exact ⟨E, inferInstance, R, s, Finset.mem_insert_self _ _, hY,
      canonical_fibre hSX hs, hbig⟩

/-- The original endpoint including the necessary and sufficient size range. -/
theorem shrinkable_iff {X S : Finset E} :
    Shrinkable X S ↔ S ⊆ X ∧ 1 < S.card ∧ S.card < X.card ∧
      Internal X S ∧ Replacement X S := by
  constructor
  · rintro ⟨B, inst, R, b, hb, hY, hf, hbig⟩
    have hsub := R.fibre_subset b
    have hlt := R.fibre_card_lt hY b
    have h := R.necessary hb (show 1 < (fibre X R.p b).card by rwa [hf])
    rw [hf] at hsub hlt h
    exact ⟨hsub, hbig, hlt, h⟩
  · rintro ⟨hSX, hbig, hproper, h⟩
    exact (shrinkable_iff_internal_replacement hSX hbig hproper).mpr h

/-- An arbitrary-universe resolution witness produces shrinkability in the
    ambient universe via the proved canonical construction. -/
theorem Resolution.shrinkable_of_fibre {B : Type*} [DecidableEq B] {X : Finset E}
    (R : Resolution X B) {b : B} (hb : b ∈ R.Y) (hY : 1 < R.Y.card)
    (hbig : 1 < (fibre X R.p b).card) : Shrinkable X (fibre X R.p b) :=
  (shrinkable_iff_internal_replacement (R.fibre_subset b) hbig (R.fibre_card_lt hY b)).mpr
    (R.necessary hb hbig)

end D5.S3.Geometry.Convex
