/- GID: D5/S3/Combinatorics/Graph/Forts/DisjointCopyParameters
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Forts/DisjointCopyParameters
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Disjoint copies multiply fort packing and, when the seed forcing values agree, both forcing numbers. -/

import D5.S3.Combinatorics.Graph.Forts.DisjointCopies
import Mathlib.Data.Fintype.BigOperators

/-! Minimal forts and additive parameters of finite disjoint copies. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.Forts.DisjointCopies

open D5.S3.Combinatorics.GeneralizedPetersen.ZeroForcingThreeFinite (IsFort)
open D5.S3.Combinatorics.GeneralizedPetersen.ZeroForcingThree (zeroForcingNumber)
open MojallalQuestion61 (FeasibleWeight fractionalZeroForcing)
open scoped BigOperators

variable {ι V : Type*} [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Fort packing additivity for identical copies, as in Mojallal, Lemma 2.2. -/
theorem fortPackingNumber_graph :
    fortPackingNumber (graph ι G) = Fintype.card ι * fortPackingNumber G := by
  classical
  apply le_antisymm
  · apply fortPackingNumber_le (graph ι G)
    intro P hP
    have hcopy (F : {F // F ∈ P}) :
        ∃ i : ι, ∃ T : Finset V, IsFort G T ∧ T.map (vertex i) ⊆ F.val :=
      fort_contains_copy G (hP.1 F.val F.property)
    let index (F : {F // F ∈ P}) : ι := (hcopy F).choose
    let localFort (F : {F // F ∈ P}) : Finset V := (hcopy F).choose_spec.choose
    have hlocal (F : {F // F ∈ P}) :
        IsFort G (localFort F) ∧ (localFort F).map (vertex (index F)) ⊆ F.val :=
      (hcopy F).choose_spec.choose_spec
    have hd (F T : {F // F ∈ P}) (he : index F = index T)
        (hne : F ≠ T) : Disjoint (localFort F) (localFort T) := by
      apply Finset.disjoint_left.mpr
      intro v hvF hvT
      have hF := (hlocal F).2 (Finset.mem_map_of_mem _ hvF)
      have hT := (hlocal T).2 (Finset.mem_map_of_mem _ hvT)
      rw [← he] at hT
      have hne' : F.val ≠ T.val := fun heq => hne (Subtype.ext heq)
      exact Finset.disjoint_left.mp (hP.2 F.property T.property hne') hF hT
    let Q (i : ι) : Finset (Finset V) :=
      (Finset.univ.filter fun F : {F // F ∈ P} => index F = i).image localFort
    have hQ (i : ι) : IsFortPacking G (Q i) := by
      constructor
      · intro F hF
        obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp hF
        exact (hlocal T).1
      · intro F hF T hT hne
        obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hF
        obtain ⟨W, hW, rfl⟩ := Finset.mem_image.mp hT
        exact hd U W ((Finset.mem_filter.mp hU).2.trans (Finset.mem_filter.mp hW).2.symm)
          (fun he => hne (congrArg localFort he))
    let select (F : {F // F ∈ P}) : Σ i : ι, {T // T ∈ Q i} :=
      ⟨index F, ⟨localFort F, Finset.mem_image.mpr
        ⟨F, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩⟩⟩
    have hinj : Function.Injective select := by
      intro F T he
      have hindex : index F = index T := congrArg Sigma.fst he
      have hfort : localFort F = localFort T :=
        congrArg (fun p : Σ i : ι, {U // U ∈ Q i} => p.2.val) he
      by_contra hne
      obtain ⟨v, hv⟩ := (hlocal F).1.1
      exact Finset.disjoint_left.mp (hd F T hindex hne) hv (hfort ▸ hv)
    calc
      P.card ≤ Fintype.card (Σ i : ι, {T // T ∈ Q i}) := by
        simpa using Fintype.card_le_of_injective select hinj
      _ = ∑ i : ι, (Q i).card := by simp [Fintype.card_sigma]
      _ ≤ ∑ _i : ι, fortPackingNumber G :=
        Finset.sum_le_sum fun i _ => packing_card_le_fortPackingNumber G (hQ i)
      _ = Fintype.card ι * fortPackingNumber G := by simp
  · obtain ⟨P, hP, hcard⟩ := exists_maximum_packing G
    let lift (p : ι × {F // F ∈ P}) : Finset (ι × V) :=
      p.2.val.map (vertex p.1)
    have hinj : Function.Injective lift := by
      rintro ⟨i, F⟩ ⟨j, T⟩ he
      obtain ⟨v, hv⟩ := (hP.1 F.val F.property).1
      have hm : vertex i v ∈ lift (i, F) := Finset.mem_map_of_mem _ hv
      rw [he] at hm
      obtain ⟨_, _, hw⟩ := Finset.mem_map.mp hm
      have hij : j = i := congrArg Prod.fst hw
      subst j
      have hFT : F = T := Subtype.ext (Finset.map_injective (vertex i) he)
      subst T
      rfl
    have hpack : IsFortPacking (graph ι G) (Finset.univ.image lift) := by
      constructor
      · intro F hF
        obtain ⟨⟨i, T⟩, _, rfl⟩ := Finset.mem_image.mp hF
        exact map_isFort G i (hP.1 T.val T.property)
      · intro F hF T hT hne
        obtain ⟨⟨i, U⟩, _, rfl⟩ := Finset.mem_image.mp hF
        obtain ⟨⟨j, W⟩, _, rfl⟩ := Finset.mem_image.mp hT
        apply Finset.disjoint_left.mpr
        intro x hx hy
        obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hx
        obtain ⟨w, hw, he⟩ := Finset.mem_map.mp hy
        have hij : j = i := congrArg Prod.fst he
        subst j
        have hvw : w = v := (vertex i).injective he
        subst w
        have hUW : U.val ≠ W.val := by
          intro heq
          exact hne (congrArg (Finset.map (vertex i)) heq)
        exact Finset.disjoint_left.mp (hP.2 U.property W.property hUW) hv hw
    simpa [Finset.card_image_of_injective _ hinj, Fintype.card_prod, hcard] using
      packing_card_le_fortPackingNumber (graph ι G) hpack

private theorem zeroForcingNumber_graph_upper :
    zeroForcingNumber (graph ι G) ≤ Fintype.card ι * zeroForcingNumber G := by
  obtain ⟨S, hS, hcard⟩ := exists_minimum_transversal G
  let U := (Finset.univ : Finset ι) ×ˢ S
  have hU : IsFortTransversal (graph ι G) U := by
    intro F hF
    obtain ⟨i, T, hT, hTF⟩ := fort_contains_copy G hF
    obtain ⟨v, hv⟩ := hS hT
    exact ⟨(i, v), Finset.mem_inter.mpr
      ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, (Finset.mem_inter.mp hv).1⟩,
        hTF (Finset.mem_map_of_mem (vertex i) (Finset.mem_inter.mp hv).2)⟩⟩
  simpa [U, Finset.card_product, hcard] using
    zeroForcingNumber_le_transversal_card (graph ι G) hU

private theorem fractionalZeroForcingNumber_graph_lower :
    (Fintype.card ι : ℝ) * fractionalZeroForcing G ≤
      fractionalZeroForcing (graph ι G) := by
  apply le_fractionalZeroForcingNumber (graph ι G)
  intro w hw
  have hcover (i : ι) : FeasibleWeight G (fun v => w (i, v)) := by
    refine ⟨fun v => hw.1 (i, v), ?_⟩
    intro F hF
    have hvertex (v : V) : vertex i v = (i, v) := rfl
    simpa only [Finset.sum_map, hvertex] using hw.2 _ (map_isFort G i hF)
  calc
    (Fintype.card ι : ℝ) * fractionalZeroForcing G =
        ∑ _i : ι, fractionalZeroForcing G := by simp [nsmul_eq_mul]
    _ ≤ ∑ i : ι, ∑ v : V, w (i, v) := Finset.sum_le_sum fun i _ =>
      fractionalZeroForcingNumber_le_cover_cost G (hcover i)
    _ = ∑ v, w v := (Fintype.sum_prod_type w).symm

/-- The equal-forcing case of additivity over identical copies (Mojallal, Lemma 2.2). -/
theorem integral_forcingNumbers_graph
    (h : fractionalZeroForcing G = (zeroForcingNumber G : ℝ)) :
    fractionalZeroForcing (graph ι G) =
        (Fintype.card ι : ℝ) * fractionalZeroForcing G ∧
      zeroForcingNumber (graph ι G) = Fintype.card ι * zeroForcingNumber G := by
  have hu := zeroForcingNumber_graph_upper (ι := ι) G
  have hl := fractionalZeroForcingNumber_graph_lower (ι := ι) G
  rw [h] at hl ⊢
  have hmid := fractionalZeroForcingNumber_le_zeroForcingNumber (graph ι G)
  have huc : (zeroForcingNumber (graph ι G) : ℝ) ≤
      (Fintype.card ι : ℝ) * (zeroForcingNumber G : ℝ) := by exact_mod_cast hu
  have hlc : Fintype.card ι * zeroForcingNumber G ≤ zeroForcingNumber (graph ι G) := by
    exact_mod_cast (hl.trans hmid)
  exact ⟨le_antisymm (hmid.trans huc) hl, le_antisymm hu hlc⟩

end D5.S3.Combinatorics.Graph.Forts.DisjointCopies
