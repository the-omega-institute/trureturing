/- GID: D5/S3/Combinatorics/Graph/DecayRamsey/Supplier/PalettePacking
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/DecayRamsey/Supplier/PalettePacking
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Ramsey numbers and separated palette packings. -/

/-
Copyright (c) 2026 OpenAI. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI
-/

/-
Adapted from LeanPool/MulticolorTriangleRamsey.lean at
2c977d55c4bff8cde334058fee22200999d67a8b, lines 34–862.
Original source: openai/ten-proofs at 94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6.
The port separates declarations into modules and keeps their proof bodies.
The full licenses and NOTICE are in docs/reports/licenses under
openai-multicolor-triangle-ramsey-LICENSE.txt,
lean-pool-multicolor-triangle-ramsey-LICENSE.txt, and
lean-pool-multicolor-triangle-ramsey-NOTICE.txt.
Use the equivalent declaration directly when it is present in this
repository's pinned Lean dependency closure.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import OmegaBuild.Commands
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Combinatorics.Pigeonhole

compile_only_with_mathlib

/-! # Ramsey numbers and separated palette packings -/

@[expose] public section

namespace ErdosProblems.MulticolourTriangleRamsey

open Filter Finset SimpleGraph
open scoped Topology

/-- An edge coloring in which every color class is triangle-free. -/
def TriangleFree {n k : ℕ}
    (C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin k)) : Prop :=
  ∀ colour : Fin k, (C.labelGraph colour).CliqueFree 3

theorem labelGraph_pullback_embedding {U V K : Type*}
    (C : SimpleGraph.TopEdgeLabeling V K)
    (f : U ↪ V) (colour : K) :
    (C.pullback f).labelGraph colour = (C.labelGraph colour).comap f := by
  ext x y
  change
    ((C.pullback f).labelGraph colour).Adj x y ↔
      (C.labelGraph colour).Adj (f x) (f y)
  constructor
  · intro hadj
    obtain ⟨hxy, hcolour⟩ :=
      (SimpleGraph.TopEdgeLabeling.labelGraph_adj x y).mp hadj
    apply (SimpleGraph.TopEdgeLabeling.labelGraph_adj (f x) (f y)).mpr
    refine ⟨f.injective.ne hxy, ?_⟩
    simpa [SimpleGraph.EdgeLabeling.get,
      SimpleGraph.EdgeLabeling.pullback, SimpleGraph.Hom.mapEdgeSet] using hcolour
  · intro hadj
    obtain ⟨hxy, hcolour⟩ :=
      (SimpleGraph.TopEdgeLabeling.labelGraph_adj (f x) (f y)).mp hadj
    apply (SimpleGraph.TopEdgeLabeling.labelGraph_adj x y).mpr
    refine ⟨fun heq => hxy (congrArg f heq), ?_⟩
    simpa [SimpleGraph.EdgeLabeling.get,
      SimpleGraph.EdgeLabeling.pullback, SimpleGraph.Hom.mapEdgeSet] using hcolour

theorem cliqueFree_pullback_embedding {U V K : Type*}
    (C : SimpleGraph.TopEdgeLabeling V K)
    (f : U ↪ V)
    (hC : ∀ colour : K, (C.labelGraph colour).CliqueFree 3) :
    ∀ colour : K, ((C.pullback f).labelGraph colour).CliqueFree 3 := by
  intro colour T hT
  have hmap :
      ((C.pullback f).labelGraph colour).map f ≤ C.labelGraph colour := by
    rw [labelGraph_pullback_embedding]
    exact SimpleGraph.map_comap_le f (C.labelGraph colour)
  exact hC colour (T.map f) (hT.map.mono hmap)

theorem colorable_pullback_embedding {U V K : Type*} {j : ℕ}
    (C : SimpleGraph.TopEdgeLabeling V K)
    (f : U ↪ V) (colour : K)
    (hC : (C.labelGraph colour).Colorable j) :
    ((C.pullback f).labelGraph colour).Colorable j := by
  obtain ⟨label⟩ := hC
  refine ⟨SimpleGraph.Coloring.mk (fun u => label (f u)) ?_⟩
  intro u v hadj
  apply label.valid
  rw [labelGraph_pullback_embedding] at hadj
  exact hadj

theorem cliqueFree_compRight_embedding {V K K' : Type*}
    (C : SimpleGraph.TopEdgeLabeling V K)
    (e : K ↪ K')
    (hC : ∀ colour : K, (C.labelGraph colour).CliqueFree 3) :
    ∀ colour : K', ((C.compRight e).labelGraph colour).CliqueFree 3 := by
  classical
  intro colour T hT
  obtain ⟨x, y, z, hxy, hxz, hyz, _⟩ :=
    (SimpleGraph.is3Clique_iff).mp hT
  obtain ⟨hxyne, hxycolour⟩ :=
    (SimpleGraph.TopEdgeLabeling.labelGraph_adj x y).mp hxy
  change e (C.get x y hxyne) = colour at hxycolour
  let old : K := C.get x y hxyne
  have reflect {u v : V}
      (hadj : ((C.compRight e).labelGraph colour).Adj u v) :
      (C.labelGraph old).Adj u v := by
    obtain ⟨hne, hcolour⟩ :=
      (SimpleGraph.TopEdgeLabeling.labelGraph_adj u v).mp hadj
    change e (C.get u v hne) = colour at hcolour
    apply (SimpleGraph.TopEdgeLabeling.labelGraph_adj u v).mpr
    refine ⟨hne, ?_⟩
    exact e.injective (hcolour.trans hxycolour.symm)
  exact hC old {x, y, z}
    ((SimpleGraph.is3Clique_triple_iff).mpr
      ⟨reflect hxy, reflect hxz, reflect hyz⟩)

/-- Identifies all colors except one distinguished color with `Fin k`. -/
noncomputable def omittedColourEquiv (k : ℕ) (omitted : Fin (k + 1)) :
    {colour : Fin (k + 1) // colour ≠ omitted} ≃ Fin k := by
  classical
  apply Fintype.equivFinOfCardEq
  rw [Fintype.card_subtype_compl (fun colour : Fin (k + 1) =>
    colour = omitted)]
  simp

/-- Identifies the colors outside a palette of size `t` with `Fin (N - t)`. -/
noncomputable def activeColourEquiv (N t : ℕ) (P : Finset (Fin N))
    (hP : P.card = t) :
    Fin (N - t) ≃ {colour : Fin N // colour ∉ P} := by
  classical
  refine (Fintype.equivFinOfCardEq ?_).symm
  rw [Fintype.card_subtype_compl (fun colour : Fin N => colour ∈ P)]
  simp [Fintype.card_subtype, hP]

/-- The reduced-palette index of an active color. -/
noncomputable def activeColourPreimage (N t : ℕ) (P : Finset (Fin N))
    (hP : P.card = t) (colour : Fin N) (hactive : colour ∉ P) :
    Fin (N - t) :=
  (activeColourEquiv N t P hP).symm ⟨colour, hactive⟩

/-- Relabels a coloring on the active colors into the full palette. -/
noncomputable def paletteRelabel {V : Type*} {N t : ℕ}
    (C : SimpleGraph.TopEdgeLabeling V (Fin (N - t)))
    (P : Finset (Fin N)) (hP : P.card = t) :
    SimpleGraph.TopEdgeLabeling V (Fin N) :=
  C.compRight (fun colour => (activeColourEquiv N t P hP colour).val)

theorem paletteRelabel_adj_iff {V : Type*} {N t : ℕ}
    (C : SimpleGraph.TopEdgeLabeling V (Fin (N - t)))
    (P : Finset (Fin N)) (hP : P.card = t)
    (colour : Fin N) (hactive : colour ∉ P) (u v : V) :
    ((paletteRelabel C P hP).labelGraph colour).Adj u v ↔
      (C.labelGraph (activeColourPreimage N t P hP colour hactive)).Adj u v := by
  constructor
  · intro hadj
    obtain ⟨hne, hcolour⟩ :=
      (SimpleGraph.TopEdgeLabeling.labelGraph_adj u v).mp hadj
    apply (SimpleGraph.TopEdgeLabeling.labelGraph_adj u v).mpr
    refine ⟨hne, ?_⟩
    apply (activeColourEquiv N t P hP).injective
    apply Subtype.ext
    simpa [paletteRelabel, activeColourPreimage] using hcolour
  · intro hadj
    obtain ⟨hne, hcolour⟩ :=
      (SimpleGraph.TopEdgeLabeling.labelGraph_adj u v).mp hadj
    apply (SimpleGraph.TopEdgeLabeling.labelGraph_adj u v).mpr
    refine ⟨hne, ?_⟩
    change (activeColourEquiv N t P hP (C.get u v hne)).val = colour
    have heq := congrArg
      (fun old => (activeColourEquiv N t P hP old).val) hcolour
    simpa [activeColourPreimage] using heq

theorem paletteRelabel_missing_no_adj {V : Type*} {N t : ℕ}
    (C : SimpleGraph.TopEdgeLabeling V (Fin (N - t)))
    (P : Finset (Fin N)) (hP : P.card = t)
    (colour : Fin N) (hmissing : colour ∈ P) (u v : V) :
    ¬ ((paletteRelabel C P hP).labelGraph colour).Adj u v := by
  intro hadj
  obtain ⟨hne, hcolour⟩ :=
    (SimpleGraph.TopEdgeLabeling.labelGraph_adj u v).mp hadj
  have hnot : (paletteRelabel C P hP).get u v hne ∉ P :=
    (activeColourEquiv N t P hP (C.get u v hne)).property
  rw [hcolour] at hnot
  exact hnot hmissing

/-- A proper vertex label inside one active-color block. -/
noncomputable def paletteBlockLabel {V : Type*} {N t j : ℕ}
    (C : SimpleGraph.TopEdgeLabeling V (Fin (N - t)))
    (hC : ∀ colour : Fin (N - t), (C.labelGraph colour).Colorable j)
    (P : Finset (Fin N)) (hP : P.card = t)
    (colour : Fin N) (hactive : colour ∉ P) : V → Fin j :=
  fun v =>
    (Classical.choice
      (hC (activeColourPreimage N t P hP colour hactive))) v

theorem paletteBlockLabel_valid {V : Type*} {N t j : ℕ}
    (C : SimpleGraph.TopEdgeLabeling V (Fin (N - t)))
    (hC : ∀ colour : Fin (N - t), (C.labelGraph colour).Colorable j)
    (P : Finset (Fin N)) (hP : P.card = t)
    (colour : Fin N) (hactive : colour ∉ P) (u v : V)
    (hadj : ((paletteRelabel C P hP).labelGraph colour).Adj u v) :
    paletteBlockLabel C hC P hP colour hactive u ≠
      paletteBlockLabel C hC P hP colour hactive v := by
  have hold := (paletteRelabel_adj_iff C P hP colour hactive u v).mp hadj
  exact (Classical.choice
    (hC (activeColourPreimage N t P hP colour hactive))).valid hold

theorem paletteRelabel_cliqueFree {V : Type*} {N t : ℕ}
    (C : SimpleGraph.TopEdgeLabeling V (Fin (N - t)))
    (hC : ∀ colour : Fin (N - t), (C.labelGraph colour).CliqueFree 3)
    (P : Finset (Fin N)) (hP : P.card = t) (colour : Fin N) :
    ((paletteRelabel C P hP).labelGraph colour).CliqueFree 3 := by
  classical
  by_cases hactive : colour ∈ P
  · intro T hT
    obtain ⟨u, v, _, huv, _, _, _⟩ :=
      (SimpleGraph.is3Clique_iff).mp hT
    exact paletteRelabel_missing_no_adj C P hP colour hactive u v huv
  · have hgraph :
        (paletteRelabel C P hP).labelGraph colour =
          C.labelGraph (activeColourPreimage N t P hP colour hactive) := by
      ext u v
      exact paletteRelabel_adj_iff C P hP colour hactive u v
    rw [hgraph]
    exact hC _

/-- Deletes a color that is unused by an edge coloring. -/
noncomputable def deleteUnusedColour {V : Type*} {k : ℕ}
    (C : SimpleGraph.TopEdgeLabeling V (Fin (k + 1)))
    (omitted : Fin (k + 1))
    (hunused : ∀ edge : (⊤ : SimpleGraph V).edgeSet, C edge ≠ omitted) :
    SimpleGraph.TopEdgeLabeling V (Fin k) :=
  fun edge => omittedColourEquiv k omitted ⟨C edge, hunused edge⟩

theorem triangleFree_deleteUnusedColour {n k : ℕ}
    (C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin (k + 1)))
    (omitted : Fin (k + 1))
    (hunused : ∀ edge : (⊤ : SimpleGraph (Fin n)).edgeSet,
      C edge ≠ omitted)
    (hC : TriangleFree C) :
    TriangleFree (deleteUnusedColour C omitted hunused) := by
  classical
  intro colour t ht
  let lifted : Fin (k + 1) :=
    ((omittedColourEquiv k omitted).symm colour).val
  have hmono :
      (deleteUnusedColour C omitted hunused).labelGraph colour ≤
        C.labelGraph lifted := by
    intro x y hadj
    obtain ⟨hxy, hcolour⟩ :=
      (SimpleGraph.TopEdgeLabeling.labelGraph_adj x y).mp hadj
    apply (SimpleGraph.TopEdgeLabeling.labelGraph_adj x y).mpr
    refine ⟨hxy, ?_⟩
    change
      omittedColourEquiv k omitted
        ⟨C.get x y hxy, hunused ⟨s(x, y), hxy⟩⟩ = colour at hcolour
    have hvalue := congrArg
      (fun c : Fin k => ((omittedColourEquiv k omitted).symm c).val)
      hcolour
    simpa [lifted] using hvalue
  exact hC lifted t (ht.mono hmono)

/-- Every `k`-coloring of the complete graph on `n` vertices has a monochromatic triangle. -/
def ForcesMonochromaticTriangle (n k : ℕ) : Prop :=
  ∀ C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin k), ¬ TriangleFree C

theorem forcesMonochromaticTriangle_mono {m n k : ℕ}
    (hmn : m ≤ n) (hm : ForcesMonochromaticTriangle m k) :
    ForcesMonochromaticTriangle n k := by
  intro C hC
  exact hm (C.pullback (Fin.castLEEmb hmn))
    (cliqueFree_pullback_embedding C (Fin.castLEEmb hmn) hC)

theorem forcesMonochromaticTriangle_zero :
    ForcesMonochromaticTriangle 2 0 := by
  intro C _
  exact Fin.elim0 (C.get (0 : Fin 2) (1 : Fin 2) (by decide))

theorem forcesMonochromaticTriangle_succ {n k : ℕ}
    (hn : ForcesMonochromaticTriangle n k) :
    ForcesMonochromaticTriangle (1 + (k + 1) * n) (k + 1) := by
  classical
  intro C hC
  let root : Fin (1 + (k + 1) * n) := ⟨0, by omega⟩
  let others : Finset (Fin (1 + (k + 1) * n)) :=
    Finset.univ.erase root
  let edgeColour : Fin (1 + (k + 1) * n) → Fin (k + 1) :=
    fun v => if h : root ≠ v then C.get root v h else 0
  have hothers : others.card = (k + 1) * n := by
    simp [others]
  have hpigeon :
      (Finset.univ : Finset (Fin (k + 1))).card * n ≤ others.card := by
    simp [hothers]
  obtain ⟨omitted, _, hfiber⟩ :=
    Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to
      (f := edgeColour) (s := others)
      (t := (Finset.univ : Finset (Fin (k + 1))))
      (fun _ _ => Finset.mem_univ _)
      (Finset.univ_nonempty) hpigeon
  let fiber := others.filter (fun v => edgeColour v = omitted)
  have hlarge : n ≤ fiber.card := by
    simpa [fiber] using hfiber
  let embedding : Fin n ↪ Fin (1 + (k + 1) * n) :=
    ((Fin.castLEEmb hlarge).trans
      (Finset.equivFin fiber).symm.toEmbedding).trans
        (Function.Embedding.subtype (fun v => v ∈ fiber))
  have hmember (v : Fin n) : embedding v ∈ fiber := by
    exact ((Finset.equivFin fiber).symm (Fin.castLE hlarge v)).property
  have hrootedge (v : Fin n) :
      (C.labelGraph omitted).Adj root (embedding v) := by
    have hfilter := Finset.mem_filter.mp (hmember v)
    have herase : embedding v ∈ Finset.univ.erase root := by
      simpa only [others] using hfilter.1
    have hrootne : root ≠ embedding v :=
      Ne.symm (Finset.mem_erase.mp herase).1
    apply (SimpleGraph.TopEdgeLabeling.labelGraph_adj
      root (embedding v)).mpr
    refine ⟨hrootne, ?_⟩
    simpa [edgeColour, hrootne] using hfilter.2
  let restricted : SimpleGraph.TopEdgeLabeling (Fin n) (Fin (k + 1)) :=
    C.pullback embedding
  have hrestricted : TriangleFree restricted :=
    cliqueFree_pullback_embedding C embedding hC
  have hnoedge (u v : Fin n) :
      ¬ (restricted.labelGraph omitted).Adj u v := by
    intro hadj
    have horiginal : (C.labelGraph omitted).Adj (embedding u) (embedding v) := by
      have hcomap :
          restricted.labelGraph omitted =
            (C.labelGraph omitted).comap embedding :=
        labelGraph_pullback_embedding C embedding omitted
      rw [hcomap] at hadj
      exact hadj
    exact hC omitted {root, embedding u, embedding v}
      ((SimpleGraph.is3Clique_triple_iff).mpr
        ⟨hrootedge u, hrootedge v, horiginal⟩)
  have hunused :
      ∀ edge : (⊤ : SimpleGraph (Fin n)).edgeSet,
        restricted edge ≠ omitted := by
    intro edge hcolour
    rcases edge with ⟨edge, hedge⟩
    induction edge using Sym2.inductionOn with
    | _ u v =>
      exact hnoedge u v
        ((SimpleGraph.TopEdgeLabeling.labelGraph_adj u v).mpr
          ⟨hedge, hcolour⟩)
  exact hn (deleteUnusedColour restricted omitted hunused)
    (triangleFree_deleteUnusedColour restricted omitted hunused hrestricted)

theorem exists_forcesMonochromaticTriangle (k : ℕ) :
    ∃ n : ℕ, ForcesMonochromaticTriangle n k := by
  induction k with
  | zero =>
      exact ⟨2, forcesMonochromaticTriangle_zero⟩
  | succ k ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨1 + (k + 1) * n, forcesMonochromaticTriangle_succ hn⟩

/-- The least order forcing a monochromatic triangle in every `k`-edge-coloring. -/
noncomputable def triangleRamseyNumber (k : ℕ) : ℕ :=
  sInf {n : ℕ | ForcesMonochromaticTriangle n k}

theorem triangleRamseyNumber_forces (k : ℕ) :
    ForcesMonochromaticTriangle (triangleRamseyNumber k) k := by
  exact Nat.sInf_mem (exists_forcesMonochromaticTriangle k)

theorem triangleRamseyNumber_succ_le (k : ℕ) :
    triangleRamseyNumber (k + 1) ≤
      1 + (k + 1) * triangleRamseyNumber k := by
  apply Nat.sInf_le
  exact forcesMonochromaticTriangle_succ (triangleRamseyNumber_forces k)

theorem triangleRamseyNumber_factorial_upper (k : ℕ) :
    triangleRamseyNumber k ≤ 4 * k.factorial := by
  have hzero : triangleRamseyNumber 0 ≤ 2 := by
    apply Nat.sInf_le
    exact forcesMonochromaticTriangle_zero
  have hone : triangleRamseyNumber 1 + 1 ≤ 4 := by
    have hrec := triangleRamseyNumber_succ_le 0
    norm_num at hrec ⊢
    omega
  have hstrict : ∀ k : ℕ, 1 ≤ k →
      triangleRamseyNumber k + 1 ≤ 4 * k.factorial := by
    intro j hj
    induction j with
    | zero => omega
    | succ j ih =>
        by_cases hzeroj : j = 0
        · subst j
          exact hone
        · have hjpos : 1 ≤ j := by omega
          have hprev := ih hjpos
          have hrec := triangleRamseyNumber_succ_le j
          rw [Nat.factorial_succ]
          nlinarith
  by_cases hk : k = 0
  · subst k
    norm_num
    omega
  · have hbound := hstrict k (by omega)
    omega

theorem triangleFree_lt_triangleRamseyNumber {n k : ℕ}
    (C : SimpleGraph.TopEdgeLabeling (Fin n) (Fin k))
    (hC : TriangleFree C) :
    n < triangleRamseyNumber k := by
  by_contra hnot
  have hle : triangleRamseyNumber k ≤ n := by omega
  have hforcing : ForcesMonochromaticTriangle n k :=
    forcesMonochromaticTriangle_mono hle
      (triangleRamseyNumber_forces k)
  exact hforcing C hC

theorem triangleRamseyNumber_mono {k l : ℕ} (hkl : k ≤ l) :
    triangleRamseyNumber k ≤ triangleRamseyNumber l := by
  apply Nat.sInf_le
  intro C hC
  have hlarge :
      TriangleFree (C.compRight (Fin.castLEEmb hkl)) :=
    cliqueFree_compRight_embedding C (Fin.castLEEmb hkl) hC
  exact triangleRamseyNumber_forces l
    (C.compRight (Fin.castLEEmb hkl)) hlarge

theorem no_three_pairwise_palette_disagreements {α : Type*}
    (P Q R : Finset α) (colour : α)
    (hPQ : (colour ∈ P) ≠ (colour ∈ Q))
    (hQR : (colour ∈ Q) ≠ (colour ∈ R))
    (hRP : (colour ∈ R) ≠ (colour ∈ P)) : False := by
  classical
  by_cases hP : colour ∈ P <;>
    by_cases hQ : colour ∈ Q <;>
      by_cases hR : colour ∈ R <;>
        simp_all

/-- Embeds a finite index set into the colors present in one palette but not another. -/
noncomputable def differenceColourEmbedding {α : Type*} [DecidableEq α]
    (P Q : Finset α) {s : ℕ} (hcard : s ≤ (Q \ P).card) :
    Fin s ↪ α := by
  classical
  let selection : Fin s ↪ ↥(Q \ P) :=
    (Fin.castLEEmb hcard).trans (Finset.equivFin (Q \ P)).symm.toEmbedding
  exact ⟨fun i => (selection i).val,
    fun i j h => selection.injective (Subtype.ext h)⟩

theorem differenceColourEmbedding_mem {α : Type*} [DecidableEq α]
    (P Q : Finset α) {s : ℕ} (hcard : s ≤ (Q \ P).card)
    (i : Fin s) :
    differenceColourEmbedding P Q hcard i ∈ Q \ P := by
  classical
  exact ((Fin.castLEEmb hcard).trans
    (Finset.equivFin (Q \ P)).symm.toEmbedding i).property

/-- A palette family whose ordered differences all contain at least `s` colors. -/
def IsPaletteSeparated {α : Type*} [DecidableEq α]
    (s : ℕ) (family : Finset (Finset α)) : Prop :=
  ∀ P ∈ family, ∀ Q ∈ family, P ≠ Q → s ≤ (P \ Q).card

theorem paletteSeparated_insert {α : Type*} [DecidableEq α]
    {s : ℕ} {family : Finset (Finset α)} {P : Finset α}
    (hseparated : IsPaletteSeparated s family)
    (hequal : ∀ Q ∈ family, Q.card = P.card)
    (hfar : ∀ Q ∈ family, s ≤ (P \ Q).card) :
    IsPaletteSeparated s (insert P family) := by
  classical
  intro X hX Y hY hXY
  by_cases hXP : X = P
  · subst X
    by_cases hYP : Y = P
    · exact (hXY hYP.symm).elim
    · have hYfamily : Y ∈ family :=
        (Finset.mem_insert.mp hY).resolve_left hYP
      exact hfar Y hYfamily
  · have hXfamily : X ∈ family :=
      (Finset.mem_insert.mp hX).resolve_left hXP
    by_cases hYP : Y = P
    · subst Y
      rw [Finset.card_sdiff_comm (hequal X hXfamily)]
      exact hfar X hXfamily
    · have hYfamily : Y ∈ family :=
        (Finset.mem_insert.mp hY).resolve_left hYP
      exact hseparated X hXfamily Y hYfamily hXY

theorem exists_maximal_separated_palette_cover {α : Type*} [DecidableEq α]
    (ambient : Finset (Finset α)) (s : ℕ) (hs : 0 < s)
    (hequal : ∀ P ∈ ambient, ∀ Q ∈ ambient, P.card = Q.card) :
    ∃ family : Finset (Finset α),
      family ⊆ ambient ∧ IsPaletteSeparated s family ∧
        ∀ P ∈ ambient, ∃ Q ∈ family, (P \ Q).card < s := by
  classical
  let candidates := ambient.powerset.filter (IsPaletteSeparated s)
  have hcandidates : candidates.Nonempty := by
    refine ⟨∅, ?_⟩
    simp [candidates, IsPaletteSeparated]
  obtain ⟨family, hfamily, hmax⟩ :=
    Finset.exists_max_image candidates Finset.card hcandidates
  have hfamily' : family ⊆ ambient ∧ IsPaletteSeparated s family := by
    simpa [candidates] using hfamily
  refine ⟨family, hfamily'.1, hfamily'.2, ?_⟩
  intro P hP
  by_contra hnot
  have hfar : ∀ Q ∈ family, s ≤ (P \ Q).card := by
    intro Q hQ
    exact Nat.le_of_not_gt (fun hclose => hnot ⟨Q, hQ, hclose⟩)
  have hPnot : P ∉ family := by
    intro hPF
    apply hnot
    refine ⟨P, hPF, ?_⟩
    simpa using hs
  have hcards : ∀ Q ∈ family, Q.card = P.card := by
    intro Q hQ
    exact hequal Q (hfamily'.1 hQ) P hP
  have hinsert_separated : IsPaletteSeparated s (insert P family) :=
    paletteSeparated_insert hfamily'.2 hcards hfar
  have hinsert : insert P family ∈ candidates := by
    simp only [candidates, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨Finset.insert_subset hP hfamily'.1, hinsert_separated⟩
  have hmaxcard := hmax (insert P family) hinsert
  rw [Finset.card_insert_of_notMem hPnot] at hmaxcard
  omega

/-- Palettes of fixed size whose one-sided distance from a center is below `s`. -/
noncomputable def paletteBall {α : Type*} [DecidableEq α]
    (ambient : Finset (Finset α)) (Q : Finset α) (s : ℕ) :
    Finset (Finset α) := by
  classical
  exact ambient.filter (fun P => (P \ Q).card < s)

/-- The shell of `t`-element palettes at one-sided distance `d` from `Q`. -/
noncomputable def paletteShell (N t : ℕ) (Q : Finset (Fin N)) (d : ℕ) :
    Finset (Finset (Fin N)) := by
  classical
  exact ((Finset.univ : Finset (Fin N)).powersetCard t).filter
    (fun P => (P \ Q).card = d)

/-- Encodes a palette shell by the elements removed from and added to its center. -/
noncomputable def paletteShellEmbedding (N t d : ℕ)
    (Q : Finset (Fin N)) (hQ : Q.card = t) :
    ↥(paletteShell N t Q d) ↪
      (↥(Q.powersetCard d) ×
        ↥(((Finset.univ : Finset (Fin N)) \ Q).powersetCard d)) := by
  classical
  refine
    { toFun := fun P =>
        (⟨Q \ P.val, ?_⟩, ⟨P.val \ Q, ?_⟩)
      inj' := ?_ }
  · apply Finset.mem_powersetCard.mpr
    refine ⟨Finset.sdiff_subset, ?_⟩
    have hP := (Finset.mem_filter.mp P.property)
    have hPcard := (Finset.mem_powersetCard.mp hP.1).2
    rw [Finset.card_sdiff_comm (hQ.trans hPcard.symm)]
    exact hP.2
  · apply Finset.mem_powersetCard.mpr
    constructor
    · intro x hx
      exact Finset.mem_sdiff.mpr
        ⟨Finset.mem_univ x, (Finset.mem_sdiff.mp hx).2⟩
    · exact (Finset.mem_filter.mp P.property).2
  · intro P P' heq
    have hleft := congrArg (fun z => z.1.val) heq
    have hright := congrArg (fun z => z.2.val) heq
    apply Subtype.ext
    ext x
    by_cases hx : x ∈ Q
    · have hmem := Finset.ext_iff.mp hleft x
      have hnegative : x ∉ P.val ↔ x ∉ P'.val := by
        simpa [hx] using hmem
      constructor
      · intro hP
        by_contra hP'
        exact (hnegative.mpr hP') hP
      · intro hP'
        by_contra hP
        exact (hnegative.mp hP) hP'
    · have hmem := Finset.ext_iff.mp hright x
      simpa [hx] using hmem

theorem paletteShell_card_le (N t d : ℕ)
    (Q : Finset (Fin N)) (hQ : Q.card = t) :
    (paletteShell N t Q d).card ≤
      t.choose d * (N - t).choose d := by
  classical
  have hcard := Fintype.card_le_of_injective
    (paletteShellEmbedding N t d Q hQ)
    (paletteShellEmbedding N t d Q hQ).injective
  calc
    (paletteShell N t Q d).card = Fintype.card ↥(paletteShell N t Q d) :=
      (Fintype.card_coe _).symm
    _ ≤ Fintype.card
      (↥(Q.powersetCard d) ×
        ↥(((Finset.univ : Finset (Fin N)) \ Q).powersetCard d)) := hcard
    _ = t.choose d * (N - t).choose d := by
      rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe,
        Finset.card_powersetCard, Finset.card_powersetCard,
        Finset.card_sdiff_of_subset (Finset.subset_univ Q)]
      simp [hQ]

theorem palette_packing_card_le {α : Type*} [DecidableEq α]
    (ambient family : Finset (Finset α)) (s ballBound : ℕ)
    (hcover : ∀ P ∈ ambient, ∃ Q ∈ family, (P \ Q).card < s)
    (hball : ∀ Q ∈ family, (paletteBall ambient Q s).card ≤ ballBound) :
    ambient.card ≤ family.card * ballBound := by
  classical
  have hsubset : ambient ⊆ family.biUnion (fun Q => paletteBall ambient Q s) := by
    intro P hP
    obtain ⟨Q, hQ, hclose⟩ := hcover P hP
    exact Finset.mem_biUnion.mpr ⟨Q, hQ, by simp [paletteBall, hP, hclose]⟩
  calc
    ambient.card ≤ (family.biUnion (fun Q => paletteBall ambient Q s)).card :=
      Finset.card_le_card hsubset
    _ ≤ ∑ Q ∈ family, (paletteBall ambient Q s).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ _Q ∈ family, ballBound :=
      Finset.sum_le_sum fun Q hQ => hball Q hQ
    _ = family.card * ballBound := by simp

theorem paletteBall_card_le_binomial_sum (N t s : ℕ)
    (Q : Finset (Fin N)) (hQ : Q.card = t) :
    (paletteBall ((Finset.univ : Finset (Fin N)).powersetCard t) Q s).card ≤
      ∑ d ∈ Finset.range s, t.choose d * (N - t).choose d := by
  classical
  let ambient : Finset (Finset (Fin N)) :=
    (Finset.univ : Finset (Fin N)).powersetCard t
  have hsubset :
      paletteBall ambient Q s ⊆
        (Finset.range s).biUnion (fun d => paletteShell N t Q d) := by
    intro P hP
    have hP' : P ∈ ambient ∧ (P \ Q).card < s := by
      simpa [paletteBall] using hP
    apply Finset.mem_biUnion.mpr
    refine ⟨(P \ Q).card, Finset.mem_range.mpr hP'.2, ?_⟩
    simpa [paletteShell, ambient] using hP'.1
  calc
    (paletteBall ambient Q s).card ≤
        ((Finset.range s).biUnion (fun d => paletteShell N t Q d)).card :=
      Finset.card_le_card hsubset
    _ ≤ ∑ d ∈ Finset.range s, (paletteShell N t Q d).card :=
      Finset.card_biUnion_le
    _ ≤ ∑ d ∈ Finset.range s, t.choose d * (N - t).choose d := by
      exact Finset.sum_le_sum fun d _ => paletteShell_card_le N t d Q hQ

theorem exists_separated_palette_packing (N t s : ℕ) (hs : 0 < s) :
    ∃ family : Finset (Finset (Fin N)),
      family ⊆ (Finset.univ : Finset (Fin N)).powersetCard t ∧
      IsPaletteSeparated s family ∧
      N.choose t ≤ family.card *
        (∑ d ∈ Finset.range s, t.choose d * (N - t).choose d) := by
  classical
  obtain ⟨family, hfamily, hseparated, hcover⟩ :=
    exists_maximal_separated_palette_cover
      ((Finset.univ : Finset (Fin N)).powersetCard t) s hs
      (fun P hP Q hQ => (Finset.mem_powersetCard.mp hP).2.trans
        (Finset.mem_powersetCard.mp hQ).2.symm)
  refine ⟨family, hfamily, hseparated, ?_⟩
  have hpacking := palette_packing_card_le
    ((Finset.univ : Finset (Fin N)).powersetCard t) family s
    (∑ d ∈ Finset.range s, t.choose d * (N - t).choose d)
    hcover (fun Q hQ => paletteBall_card_le_binomial_sum N t s Q
      (Finset.mem_powersetCard.mp (hfamily hQ)).2)
  simpa using hpacking

/-- Embeds one selected coordinate from each of `t` blocks of width `j`. -/
def transversalCoordinateEmbedding (j t : ℕ) (choice : Fin t → Fin j) :
    Fin t ↪ Fin (j * t) where
  toFun coordinate :=
    ((finProdFinEquiv : Fin t × Fin j ≃ Fin (t * j)).trans
      (finCongr (Nat.mul_comm t j))) (coordinate, choice coordinate)
  inj' := by
    intro x y heq
    have hpairs :=
      (((finProdFinEquiv : Fin t × Fin j ≃ Fin (t * j)).trans
        (finCongr (Nat.mul_comm t j)))).injective heq
    exact congrArg Prod.fst hpairs

/-- The palette consisting of the selected coordinate in every block. -/
noncomputable def transversalPalette (j t : ℕ) (choice : Fin t → Fin j) :
    Finset (Fin (j * t)) :=
  Finset.univ.map (transversalCoordinateEmbedding j t choice)

/-- Embeds blockwise choices into their transversal palettes. -/
noncomputable def transversalPaletteEmbedding (j t : ℕ) :
    (Fin t → Fin j) ↪
      ↥((Finset.univ : Finset (Fin (j * t))).powersetCard t) := by
  classical
  refine
    { toFun := fun choice => ⟨transversalPalette j t choice, ?_⟩
      inj' := ?_ }
  · apply Finset.mem_powersetCard.mpr
    exact ⟨Finset.subset_univ _, by simp [transversalPalette]⟩
  · intro choice₁ choice₂ heq
    have hpalettes :
        transversalPalette j t choice₁ =
          transversalPalette j t choice₂ :=
      congrArg Subtype.val heq
    funext coordinate
    have hmember :
        transversalCoordinateEmbedding j t choice₁ coordinate ∈
          transversalPalette j t choice₂ := by
      rw [← hpalettes]
      exact Finset.mem_map.mpr
        ⟨coordinate, Finset.mem_univ coordinate, rfl⟩
    obtain ⟨coordinate', _, hcoordinate⟩ :=
      Finset.mem_map.mp (show
        transversalCoordinateEmbedding j t choice₁ coordinate ∈
          Finset.univ.map
            (transversalCoordinateEmbedding j t choice₂) from hmember)
    have hpairs :
        (coordinate', choice₂ coordinate') =
          (coordinate, choice₁ coordinate) := by
      exact
        (((finProdFinEquiv : Fin t × Fin j ≃ Fin (t * j)).trans
          (finCongr (Nat.mul_comm t j)))).injective hcoordinate
    have hindex : coordinate' = coordinate := congrArg Prod.fst hpairs
    subst coordinate'
    exact (congrArg Prod.snd hpairs).symm

theorem stage_palette_numerator_bound (j t : ℕ) :
    j ^ t ≤ (j * t).choose t := by
  have hcard := Fintype.card_le_of_injective
    (transversalPaletteEmbedding j t)
    (transversalPaletteEmbedding j t).injective
  calc
    j ^ t = Fintype.card (Fin t → Fin j) := by simp
    _ ≤ Fintype.card
      ↥((Finset.univ : Finset (Fin (j * t))).powersetCard t) := hcard
    _ = (j * t).choose t := by
      rw [Fintype.card_coe, Finset.card_powersetCard]
      simp

theorem choose_le_choose_of_le_half {N d s : ℕ}
    (hds : d ≤ s) (hhalf : 2 * s ≤ N) :
    N.choose d ≤ N.choose s := by
  induction hds with
  | refl => exact le_rfl
  | @step d hds ih =>
      have hprevious : 2 * d ≤ N := by omega
      exact (ih hprevious).trans
        (Nat.choose_le_succ_of_lt_half_left (by omega))

theorem factorial_exp_lower (s : ℕ) (hs : 0 < s) :
    ((s : ℝ) / Real.exp 1) ^ s ≤ (s.factorial : ℝ) := by
  have hsreal : (1 : ℝ) ≤ s := by
    exact_mod_cast hs
  have hradicand : (1 : ℝ) ≤ 2 * Real.pi * (s : ℝ) := by
    nlinarith [Real.pi_gt_three]
  have hsqrt : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi * (s : ℝ)) := by
    nlinarith [Real.sq_sqrt (show 0 ≤ 2 * Real.pi * (s : ℝ) by positivity),
      Real.sqrt_nonneg (2 * Real.pi * (s : ℝ))]
  have hpower : 0 ≤ ((s : ℝ) / Real.exp 1) ^ s := by positivity
  calc
    ((s : ℝ) / Real.exp 1) ^ s ≤
        Real.sqrt (2 * Real.pi * (s : ℝ)) *
          ((s : ℝ) / Real.exp 1) ^ s := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hsqrt) hpower]
    _ ≤ (s.factorial : ℝ) := Stirling.le_factorial_stirling s

theorem choose_le_exp_mul_div_pow (N s : ℕ) (hs : 0 < s) :
    (N.choose s : ℝ) ≤
      (Real.exp 1 * (N : ℝ) / (s : ℝ)) ^ s := by
  have hsreal : 0 < (s : ℝ) := by exact_mod_cast hs
  have hsmall : 0 < ((s : ℝ) / Real.exp 1) ^ s := by positivity
  calc
    (N.choose s : ℝ) ≤ (N : ℝ) ^ s / (s.factorial : ℝ) :=
      Nat.choose_le_pow_div s N
    _ ≤ (N : ℝ) ^ s / (((s : ℝ) / Real.exp 1) ^ s) :=
      div_le_div_of_nonneg_left (by positivity) hsmall
        (factorial_exp_lower s hs)
    _ = (Real.exp 1 * (N : ℝ) / (s : ℝ)) ^ s := by
      rw [← div_pow]
      congr 1
      field_simp

theorem palette_binomial_sum_le (N t s : ℕ)
    (hhalf : 2 * s ≤ t) (htN : t ≤ N) :
    (∑ d ∈ Finset.range s,
      t.choose d * (N - t).choose d) ≤
        s * t.choose s * N.choose s := by
  have hNhalf : 2 * s ≤ N := hhalf.trans htN
  calc
    (∑ d ∈ Finset.range s,
      t.choose d * (N - t).choose d) ≤
        ∑ _d ∈ Finset.range s, t.choose s * N.choose s := by
      apply Finset.sum_le_sum
      intro d hd
      have hds : d ≤ s := by
        have := Finset.mem_range.mp hd
        omega
      apply Nat.mul_le_mul
      · exact choose_le_choose_of_le_half hds hhalf
      · exact (Nat.choose_le_choose d (Nat.sub_le N t)).trans
          (choose_le_choose_of_le_half hds hNhalf)
    _ = s * t.choose s * N.choose s := by simp [mul_assoc]

theorem exists_stage_palette_packing_binomial (j t s : ℕ)
    (hs : 0 < s) (hj : 0 < j) (hhalf : 2 * s ≤ t) :
    ∃ family : Finset (Finset (Fin (j * t))),
      family ⊆ (Finset.univ : Finset (Fin (j * t))).powersetCard t ∧
      IsPaletteSeparated s family ∧
      j ^ t ≤ family.card *
        (s * t.choose s * (j * t).choose s) := by
  obtain ⟨family, hfamily, hseparated, hpacking⟩ :=
    exists_separated_palette_packing (j * t) t s hs
  refine ⟨family, hfamily, hseparated,
    (stage_palette_numerator_bound j t).trans (hpacking.trans ?_)⟩
  exact Nat.mul_le_mul_left _
    (palette_binomial_sum_le (j * t) t s hhalf
      (Nat.le_mul_of_pos_left t hj))

theorem exists_stage_palette_packing_exp (j a s : ℕ)
    (hj : 0 < j) (ha : 2 ≤ a) (hs : 0 < s) :
    ∃ family : Finset (Finset (Fin (j * (a * s)))),
      family ⊆
        (Finset.univ : Finset (Fin (j * (a * s)))).powersetCard (a * s) ∧
      IsPaletteSeparated s family ∧
      (j : ℝ) ^ (a * s) ≤
        (family.card : ℝ) * (s : ℝ) *
          (Real.exp 1 ^ 2 * (a : ℝ) ^ 2 * (j : ℝ)) ^ s := by
  have hhalf : 2 * s ≤ a * s := Nat.mul_le_mul_right s ha
  obtain ⟨family, hfamily, hseparated, hpacking⟩ :=
    exists_stage_palette_packing_binomial j (a * s) s hs hj hhalf
  refine ⟨family, hfamily, hseparated, ?_⟩
  have hreal :
      (j : ℝ) ^ (a * s) ≤
        (family.card : ℝ) *
          ((s * (a * s).choose s * (j * (a * s)).choose s : ℕ) : ℝ) := by
    exact_mod_cast hpacking
  have hfirst := choose_le_exp_mul_div_pow (a * s) s hs
  have hsecond := choose_le_exp_mul_div_pow (j * (a * s)) s hs
  have hbase :
      (Real.exp 1 * ((a * s : ℕ) : ℝ) / (s : ℝ)) *
        (Real.exp 1 * ((j * (a * s) : ℕ) : ℝ) / (s : ℝ)) =
          Real.exp 1 ^ 2 * (a : ℝ) ^ 2 * (j : ℝ) := by
    push_cast
    field_simp
  have hpowers :
      (Real.exp 1 * ((a * s : ℕ) : ℝ) / (s : ℝ)) ^ s *
        (Real.exp 1 * ((j * (a * s) : ℕ) : ℝ) / (s : ℝ)) ^ s =
          (Real.exp 1 ^ 2 * (a : ℝ) ^ 2 * (j : ℝ)) ^ s := by
    rw [← mul_pow, hbase]
  calc
    (j : ℝ) ^ (a * s) ≤
        (family.card : ℝ) *
          ((s * (a * s).choose s * (j * (a * s)).choose s : ℕ) : ℝ) :=
      hreal
    _ = (family.card : ℝ) * (s : ℝ) *
          ((a * s).choose s : ℝ) *
          ((j * (a * s)).choose s : ℝ) := by
      push_cast
      ring
    _ ≤ (family.card : ℝ) * (s : ℝ) *
          (Real.exp 1 * ((a * s : ℕ) : ℝ) / (s : ℝ)) ^ s *
          (Real.exp 1 * ((j * (a * s) : ℕ) : ℝ) / (s : ℝ)) ^ s := by
      gcongr
    _ = (family.card : ℝ) * (s : ℝ) *
          (Real.exp 1 ^ 2 * (a : ℝ) ^ 2 * (j : ℝ)) ^ s := by
      calc
        (family.card : ℝ) * (s : ℝ) *
            (Real.exp 1 * ((a * s : ℕ) : ℝ) / (s : ℝ)) ^ s *
            (Real.exp 1 * ((j * (a * s) : ℕ) : ℝ) / (s : ℝ)) ^ s =
          (family.card : ℝ) * (s : ℝ) *
            ((Real.exp 1 * ((a * s : ℕ) : ℝ) / (s : ℝ)) ^ s *
              (Real.exp 1 * ((j * (a * s) : ℕ) : ℝ) / (s : ℝ)) ^ s) := by
                ring
        _ = (family.card : ℝ) * (s : ℝ) *
            (Real.exp 1 ^ 2 * (a : ℝ) ^ 2 * (j : ℝ)) ^ s := by
              rw [hpowers]


end ErdosProblems.MulticolourTriangleRamsey
