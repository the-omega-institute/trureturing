/- GID: D5/S3/Topology/CoveringProperties/StaynovaQuasiLindelofProduct
   generality: G
   mirror-B: D5/B/S3/Topology/CoveringProperties/StaynovaQuasiLindelofProduct
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The unit interval preserves quasi-Lindelöfness under products. -/

import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.UnitInterval

/-!
# Staynova's unit-interval product question

Definition 1.2 of Petra Staynova, *A Note on Quasi-Lindelöf Spaces*,
arXiv:1212.2869v1, is the covering property below. The exact interval product
statement answers the question after Proposition 1.12.
-/

open Set TopologicalSpace
open scoped Topology

namespace D5.S3.Topology.CoveringProperties.StaynovaQuasiLindelofProduct

/-- Every ambient-open cover of a closed set has a countable subfamily whose
union has ambient closure containing that closed set. -/
def IsQuasiLindelof (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ F : Set X, IsClosed F →
    ∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U) → F ⊆ ⋃₀ 𝒰 →
      ∃ 𝒱 ⊆ 𝒰, 𝒱.Countable ∧ F ⊆ closure (⋃₀ 𝒱)

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A closed set restricted to a compact vertical slice has closed first projection. -/
private theorem isClosed_compactSliceProjection {F : Set (X × Y)} (hF : IsClosed F)
    {K : Set Y} (hK : IsCompact K) :
    IsClosed {x : X | ∃ y : K, (x, (y : Y)) ∈ F} := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let includeSlice : X × K → X × Y := Prod.map id Subtype.val
  have hClosed : IsClosed (includeSlice ⁻¹' F) :=
    hF.preimage (continuous_id.prodMap continuous_subtype_val)
  convert isClosedMap_fst_of_compactSpace _ hClosed using 1
  ext x
  constructor
  · rintro ⟨y, hy⟩
    exact ⟨(x, y), hy, rfl⟩
  · rintro ⟨⟨_, y⟩, hy, rfl⟩
    exact ⟨y, hy⟩

/-- A countable selection from the original cover meets each open horizontal
neighborhood of a projected point at some height in the slice. -/
private theorem select_compactSlice (hX : IsQuasiLindelof X)
    {F : Set (X × Y)} (hF : IsClosed F) {𝒰 : Set (Set (X × Y))}
    (hOpen : ∀ U ∈ 𝒰, IsOpen U) (hCover : F ⊆ ⋃₀ 𝒰)
    {K : Set Y} (hK : IsCompact K) :
    ∃ 𝒱 ⊆ 𝒰, 𝒱.Countable ∧
      ∀ ⦃x : X⦄, (∃ y : K, (x, (y : Y)) ∈ F) →
        ∀ O : Set X, IsOpen O → x ∈ O →
          ∃ a ∈ O, ∃ b ∈ K, (a, b) ∈ ⋃₀ 𝒱 := by
  let sectionAt : K × 𝒰 → Set X := fun i ↦
    (fun x ↦ (x, (i.1 : Y))) ⁻¹' (i.2 : Set (X × Y))
  have hSectionsOpen : ∀ W ∈ range sectionAt, IsOpen W := by
    rintro _ ⟨i, rfl⟩
    exact (hOpen _ i.2.property).preimage (continuous_id.prodMk continuous_const)
  have hSectionsCover : {x : X | ∃ y : K, (x, (y : Y)) ∈ F} ⊆
      ⋃₀ range sectionAt := by
    rintro x ⟨y, hxy⟩
    obtain ⟨U, hU, hxyU⟩ := mem_sUnion.mp (hCover hxy)
    let i : K × 𝒰 := (y, ⟨U, hU⟩)
    exact mem_sUnion.mpr ⟨sectionAt i, mem_range_self i, hxyU⟩
  obtain ⟨W, hWsub, hWcount, hWclosure⟩ :=
    hX _ (isClosed_compactSliceProjection hF hK) _ hSectionsOpen hSectionsCover
  -- Choose one pair of height and cover member for each selected section.
  have hSurj : (univ : Set (K × 𝒰)).SurjOn sectionAt W := by
    simpa only [SurjOn, image_univ] using hWsub
  obtain ⟨J, _, hJinj, hJimage⟩ := hSurj.exists_subset_injOn_image_eq
  have hJcount : J.Countable :=
    countable_of_injective_of_countable_image hJinj (hJimage.symm ▸ hWcount)
  let coverMember : K × 𝒰 → Set (X × Y) := fun i ↦ i.2.val
  refine ⟨coverMember '' J, ?_, hJcount.image coverMember, ?_⟩
  · rintro _ ⟨i, _, rfl⟩
    exact i.2.property
  · intro x hx O hO hxO
    obtain ⟨a, haO, haW⟩ := mem_closure_iff.mp (hWclosure hx) O hO hxO
    obtain ⟨S, hS, haS⟩ := mem_sUnion.mp haW
    have hSImage : S ∈ sectionAt '' J := hJimage.symm ▸ hS
    obtain ⟨i, hi, rfl⟩ := hSImage
    exact ⟨a, haO, i.1.val, i.1.property,
      mem_sUnion.mpr ⟨coverMember i, mem_image_of_mem coverMember hi, haS⟩⟩

/-- A quasi-Lindelöf space times a space with a countable compact network is
quasi-Lindelöf. The network refines each open neighborhood at each of its points. -/
private theorem IsQuasiLindelof.prod_of_compactNetwork (hX : IsQuasiLindelof X)
    {ι : Type*} [Countable ι] (K : ι → Set Y) (hK : ∀ i, IsCompact (K i))
    (hNetwork : ∀ (y : Y) (V : Set Y), IsOpen V → y ∈ V →
      ∃ i, y ∈ K i ∧ K i ⊆ V) :
    IsQuasiLindelof (X × Y) := by
  intro F hF 𝒰 hOpen hCover
  choose selected hSelectedSub hSelectedCount hSelectedMeets using
    fun i ↦ select_compactSlice hX hF hOpen hCover (hK i)
  refine ⟨⋃ i, selected i, ?_, countable_iUnion hSelectedCount, ?_⟩
  · exact iUnion_subset hSelectedSub
  · rintro ⟨x, y⟩ hxy
    apply mem_closure_iff.mpr
    intro N hN hxyN
    obtain ⟨O, V, hO, hV, hxO, hyV, hRect⟩ := isOpen_prod_iff.mp hN x y hxyN
    obtain ⟨i, hyK, hKV⟩ := hNetwork y V hV hyV
    obtain ⟨a, haO, b, hbK, hbSelected⟩ :=
      hSelectedMeets i ⟨⟨y, hyK⟩, hxy⟩ O hO hxO
    obtain ⟨U, hU, habU⟩ := mem_sUnion.mp hbSelected
    exact ⟨(a, b), hRect ⟨haO, hKV hbK⟩,
      mem_sUnion.mpr ⟨U, mem_iUnion.mpr ⟨i, hU⟩, habU⟩⟩

/-- The closures of a countable base give a compact network in a compact
regular space. -/
private theorem exists_seq_compactNetwork [SecondCountableTopology Y] [CompactSpace Y]
    [RegularSpace Y] :
    ∃ K : ℕ → Set Y, (∀ n, IsCompact (K n)) ∧
      ∀ (y : Y) (V : Set Y), IsOpen V → y ∈ V → ∃ n, y ∈ K n ∧ K n ⊆ V := by
  obtain ⟨B, hB⟩ := exists_seq_basis Y
  refine ⟨fun n ↦ closure (B n), fun _ ↦ isClosed_closure.isCompact, ?_⟩
  intro y V hV hyV
  obtain ⟨C, hCy, hCClosed, hCV⟩ := exists_mem_nhds_isClosed_subset (hV.mem_nhds hyV)
  obtain ⟨_, ⟨n, rfl⟩, hyB, hBC⟩ := hB.mem_nhds_iff.mp hCy
  exact ⟨n, subset_closure hyB, (closure_minimal hBC hCClosed).trans hCV⟩

private theorem IsQuasiLindelof.homeomorph (hX : IsQuasiLindelof X) (e : X ≃ₜ Y) :
    IsQuasiLindelof Y := by
  intro F hF 𝒰 hOpen hCover
  let pull : Set Y → Set X := fun U ↦ e ⁻¹' U
  have hPullOpen : ∀ U ∈ pull '' 𝒰, IsOpen U := by
    rintro _ ⟨U, hU, rfl⟩
    exact (hOpen U hU).preimage e.continuous
  have hPullCover : pull F ⊆ ⋃₀ (pull '' 𝒰) := by
    intro x hx
    obtain ⟨U, hU, hxU⟩ := mem_sUnion.mp (hCover hx)
    exact mem_sUnion.mpr ⟨pull U, mem_image_of_mem pull hU, hxU⟩
  obtain ⟨W, hWSub, hWCount, hWClosure⟩ :=
    hX (pull F) (hF.preimage e.continuous) (pull '' 𝒰) hPullOpen hPullCover
  refine ⟨Set.image e '' W, ?_, hWCount.image (Set.image e), ?_⟩
  · rintro _ ⟨S, hS, rfl⟩
    obtain ⟨U, hU, rfl⟩ := hWSub hS
    simpa only [pull, image_preimage_eq U e.surjective] using hU
  · rw [← image_sUnion, ← e.image_closure]
    intro y hy
    have hx : e.symm y ∈ pull F := by simpa [pull] using hy
    exact ⟨e.symm y, hWClosure hx, e.apply_symm_apply y⟩

/-- Staynova's question with the interval as the first factor and the source's
Hausdorff convention on the quasi-Lindelöf factor. -/
theorem staynova_unitInterval_prod [T2Space X] (hX : IsQuasiLindelof X) :
    ∀ F : Set (unitInterval × X), IsClosed F →
      ∀ 𝒰 : Set (Set (unitInterval × X)), (∀ U ∈ 𝒰, IsOpen U) → F ⊆ ⋃₀ 𝒰 →
        ∃ 𝒱 : Set (Set (unitInterval × X)),
          𝒱 ⊆ 𝒰 ∧ 𝒱.Countable ∧ F ⊆ closure (⋃₀ 𝒱) := by
  obtain ⟨K, hK, hNetwork⟩ := exists_seq_compactNetwork (Y := unitInterval)
  exact (hX.prod_of_compactNetwork K hK hNetwork).homeomorph (Homeomorph.prodComm X unitInterval)

end D5.S3.Topology.CoveringProperties.StaynovaQuasiLindelofProduct
