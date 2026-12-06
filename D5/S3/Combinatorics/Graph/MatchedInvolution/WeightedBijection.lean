/- GID: D5/S3/Combinatorics/Graph/MatchedInvolution/WeightedBijection
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/MatchedInvolution/WeightedBijection
   mirror-E: none(waiver:deficit-eight-mathematical-proof)
   anchors: []
   utility: none
   digest: Ordinary support classes correspond bijectively to allowed connected-component multiplicities with bounded total vertex weight. -/

import D5.S3.Combinatorics.Graph.MatchedInvolution.WeightedComponents

namespace AndresRezan
open SimpleGraph
open scoped BigOperators

def AllowedMultiplicities (b d : ℕ) :=
  {m : ConnectedTypes d → ℕ // Allowed m ∧ edgeWeight m = d ∧ vertexWeight m ≤ b}

def supportOrder {b d : ℕ} : SupportClasses b d → ℕ :=
  Quotient.lift (fun a ↦ a.val.1.val) (by
    rintro a b ⟨i⟩
    simpa using Fintype.card_congr i.toEquiv)

noncomputable def decomposeSupport {b d : ℕ} (x : SupportGraphs b d) :
    AllowedMultiplicities b d := by
  let m := multiplicities x.property.1 x.property.2.1.le
  let i := assembleMultiplicitiesIso x.property.1 x.property.2.1.le
  have hv : x.val.1.val = vertexWeight m := by
    simpa only [Nat.card_fin, assemble_vertices] using Nat.card_congr i.toEquiv
  refine ⟨m, (allowed_iff_hasEdgeFree _ _).mpr x.property.2.2, ?_, ?_⟩
  · simpa only [x.property.2.1, assemble_edges] using (Nat.card_congr i.mapEdgeSet).symm
  · exact hv ▸ Nat.le_of_lt_succ x.val.1.isLt

noncomputable def assembleSupport {b d : ℕ} (x : AllowedMultiplicities b d) :
    SupportGraphs b d := by
  let m := x.val
  let e := Finite.equivFinOfCardEq (assemble_vertices m)
  let i := Iso.map e (assemble m)
  refine ⟨⟨⟨vertexWeight m, Nat.lt_succ_of_le x.property.2.2⟩,
    (assemble m).map e.toEmbedding⟩, ?_, ?_, ?_⟩
  · rw [support_map, assemble_support, Set.image_univ]
    exact Set.range_eq_univ.mpr e.surjective
  · exact (Nat.card_congr i.mapEdgeSet).symm.trans ((assemble_edges m).trans x.property.2.1)
  · have he : edgeWeight m ≤ d := x.property.2.1.le
    have hp := (allowed_iff_hasEdgeFree (assemble_support m)
      ((assemble_edges m).trans_le he)).mp
    rw [multiplicities_assemble m he] at hp
    exact hasEdgeFree_of_iso i (hp x.property.1)

noncomputable def supportMultiplicityEquiv (b d : ℕ) :
    SupportClasses b d ≃ AllowedMultiplicities b d := by
  let f := Quotient.lift (s := supportIsoSetoid b d) (decomposeSupport (b := b) (d := d)) (by
    rintro a c ⟨i⟩
    exact Subtype.ext (multiplicities_iso i a.property.1 a.property.2.1.le
      c.property.1 c.property.2.1.le))
  apply Equiv.ofBijective f
  constructor
  · intro a c
    induction a using Quotient.inductionOn with
    | _ a =>
      induction c using Quotient.inductionOn with
      | _ c =>
        intro h
        have hm := congrArg Subtype.val h
        change multiplicities a.property.1 a.property.2.1.le =
          multiplicities c.property.1 c.property.2.1.le at hm
        let i := assembleMultiplicitiesIso a.property.1 a.property.2.1.le
        let j := assembleMultiplicitiesIso c.property.1 c.property.2.1.le
        exact Quotient.sound ⟨i.trans ((hm.symm ▸ j).symm)⟩
  · intro x
    let a := assembleSupport x
    let e := Finite.equivFinOfCardEq (assemble_vertices x.val)
    let i := Iso.map e (assemble x.val)
    have he : edgeWeight x.val ≤ d := x.property.2.1.le
    refine ⟨Quotient.mk _ a, Subtype.ext ?_⟩
    change multiplicities a.property.1 a.property.2.1.le = x.val
    exact (multiplicities_iso i.symm a.property.1 a.property.2.1.le
      (assemble_support x.val) ((assemble_edges x.val).trans_le he)).trans
      (multiplicities_assemble x.val he)

theorem supportMultiplicityEquiv_vertices {b d : ℕ} (a : SupportClasses b d) :
    vertexWeight ((supportMultiplicityEquiv b d a).val) = supportOrder a := by
  induction a using Quotient.inductionOn with
  | _ a =>
    change vertexWeight (multiplicities a.property.1 a.property.2.1.le) = a.val.1.val
    simpa only [Nat.card_fin, assemble_vertices] using
      (Nat.card_congr (assembleMultiplicitiesIso a.property.1 a.property.2.1.le).toEquiv).symm

noncomputable def deficitMultiplicityEquiv (n d : ℕ) (h : d ≤ n.choose 2) :
    OriginalClasses n (n.choose 2 - d) ≃ AllowedMultiplicities (min n (2 * d)) d :=
  (deficitClassEquiv n d h).symm.trans (supportMultiplicityEquiv _ _)

theorem originalCount_eq_multiplicities (n d : ℕ) (h : d ≤ n.choose 2) :
    originalCount n (n.choose 2 - d) = Nat.card (AllowedMultiplicities (min n (2 * d)) d) :=
  Nat.card_congr (deficitMultiplicityEquiv n d h)


end AndresRezan
