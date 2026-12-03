/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/FiveCubeBipartiteGram
   generality: G
   mirror-B: none(waiver:covered-by-q9-inactive-contact-fibre-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected]
   utility: none
   digest: Positive Gram paths and connected bipartite components bound multiplicity by shore sizes. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.FiveCubeGramComponentCount
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q5SmallIncidenceShape
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.Sum

set_option autoImplicit false

namespace FiveCubeBipartiteGram

open scoped BigOperators Matrix Classical
open Q5SmallIncidenceShape
open FiveCubeGramComponentCount (Contributes)

variable {L R : Type*}

/-- The incidence graph of the entries of `B` equal to one. -/
def graph (B : Matrix L R ℝ) : SimpleGraph (Sum L R) where
  Adj := fun u v => match u, v with
    | .inl l, .inr r => B l r = 1
    | .inr r, .inl l => B l r = 1
    | .inl _, .inl _ => False
    | .inr _, .inr _ => False
  symm := ⟨by
    intro u v h
    cases u <;> cases v <;> exact h⟩
  loopless := ⟨by
    intro u h
    cases u <;> exact h⟩

def leftLabel (B : Matrix L R ℝ) (l : L) : (graph B).ConnectedComponent :=
  (graph B).connectedComponentMk (Sum.inl l)

def rightLabel (B : Matrix L R ℝ) (r : R) : (graph B).ConnectedComponent :=
  (graph B).connectedComponentMk (Sum.inr r)

abbrev LeftShore (B : Matrix L R ℝ) (t : (graph B).ConnectedComponent) :=
  {l : L // leftLabel B l = t}

abbrev RightShore (B : Matrix L R ℝ) (t : (graph B).ConnectedComponent) :=
  {r : R // rightLabel B r = t}

def componentMatrix (B : Matrix L R ℝ) (t : (graph B).ConnectedComponent) :
    Matrix (LeftShore B t) (RightShore B t) ℝ :=
  B.submatrix Subtype.val Subtype.val

theorem edge_labels (B : Matrix L R ℝ) {l : L} {r : R} (h : B l r = 1) :
    leftLabel B l = rightLabel B r :=
  SimpleGraph.ConnectedComponent.sound
    (show (graph B).Adj (Sum.inl l) (Sum.inr r) from h).reachable

private theorem entry_nonneg (B : Matrix L R ℝ)
    (h01 : ∀ l r, B l r = 0 ∨ B l r = 1) (l : L) (r : R) : 0 ≤ B l r := by
  rcases h01 l r with h | h <;> simp [h]

private theorem entry_zero_of_label_ne (B : Matrix L R ℝ)
    (h01 : ∀ l r, B l r = 0 ∨ B l r = 1) {l : L} {r : R}
    (hne : leftLabel B l ≠ rightLabel B r) : B l r = 0 :=
  (h01 l r).resolve_right fun h => hne (edge_labels B h)

section Gram

variable [Fintype L] [Fintype R]

theorem gram_nonneg (B : Matrix L R ℝ) (h01 : ∀ l r, B l r = 0 ∨ B l r = 1)
    (i j : R) : 0 ≤ (Bᵀ * B) i j := by
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply]
  exact Finset.sum_nonneg fun l _ => mul_nonneg (entry_nonneg B h01 l i) (entry_nonneg B h01 l j)

private theorem gram_pos_of_shared_row (B : Matrix L R ℝ)
    (h01 : ∀ l r, B l r = 0 ∨ B l r = 1) {l : L} {i j : R}
    (hi : B l i = 1) (hj : B l j = 1) : 0 < (Bᵀ * B) i j := by
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply]
  have hle : B l i * B l j ≤ ∑ a : L, B a i * B a j :=
    Finset.single_le_sum
      (fun a _ => mul_nonneg (entry_nonneg B h01 a i) (entry_nonneg B h01 a j))
      (Finset.mem_univ l)
  rw [hi, hj, one_mul] at hle
  exact lt_of_lt_of_le zero_lt_one hle

theorem gram_zero_of_label_ne (B : Matrix L R ℝ)
    (h01 : ∀ l r, B l r = 0 ∨ B l r = 1) (i j : R)
    (hne : rightLabel B i ≠ rightLabel B j) : (Bᵀ * B) i j = 0 := by
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply]
  apply Finset.sum_eq_zero
  intro l _
  rcases h01 l i with hi | hi
  · rw [hi, zero_mul]
  · have hj : B l j = 0 :=
      entry_zero_of_label_ne B h01 fun h => hne ((edge_labels B hi).symm.trans h)
    rw [hj, mul_zero]

/-- A walk between right vertices gives a chain of positive Gram entries.
At a left vertex the induction records the preceding right vertex and its edge. -/
theorem gram_reachable (B : Matrix L R ℝ) (h01 : ∀ l r, B l r = 0 ∨ B l r = 1)
    (t : (graph B).ConnectedComponent) (i j : RightShore B t) :
    Relation.ReflTransGen (fun a b : RightShore B t => 0 < (Bᵀ * B) a.val b.val) i j := by
  let rel := fun a b : RightShore B t => 0 < (Bᵀ * B) a.val b.val
  let P : Sum L R → Prop := fun v =>
    match v with
    | .inl l => ∃ k : RightShore B t, Relation.ReflTransGen rel i k ∧ B l k.val = 1
    | .inr r => ∃ k : RightShore B t, k.val = r ∧ Relation.ReflTransGen rel i k
  have step {u v : Sum L R} (h : (graph B).Adj u v) (hu : P u) : P v := by
    cases u with
    | inl l =>
      cases v with
      | inl m => exact False.elim h
      | inr r =>
        obtain ⟨k, hik, hlk⟩ := hu
        have hlr : B l r = 1 := h
        have hr : rightLabel B r = t :=
          (edge_labels B hlr).symm.trans ((edge_labels B hlk).trans k.property)
        have hstep : rel k ⟨r, hr⟩ := gram_pos_of_shared_row B h01 hlk hlr
        exact ⟨⟨r, hr⟩, rfl, hik.tail hstep⟩
    | inr r =>
      cases v with
      | inl l =>
        obtain ⟨k, hkr, hik⟩ := hu
        have hlr : B l r = 1 := h
        exact ⟨k, hik, by simpa only [hkr] using hlr⟩
      | inr s => exact False.elim h
  have follows {v : Sum L R}
      (h : Relation.ReflTransGen (graph B).Adj (Sum.inr i.val) v) : P v := by
    induction h with
    | refl => exact ⟨i, rfl, Relation.ReflTransGen.refl⟩
    | tail _ hstep ih => exact step hstep ih
  have hwalk : (graph B).Reachable (Sum.inr i.val) (Sum.inr j.val) :=
    SimpleGraph.ConnectedComponent.exact (i.property.trans j.property.symm)
  obtain ⟨k, hkj, hik⟩ := follows ((SimpleGraph.reachable_iff_reflTransGen _ _).mp hwalk)
  have he : k = j := Subtype.ext hkj
  exact he ▸ hik

/-- The Gram of the restricted incidence matrix is the principal Gram block. -/
theorem gram_block_eq (B : Matrix L R ℝ) (h01 : ∀ l r, B l r = 0 ∨ B l r = 1)
    (t : (graph B).ConnectedComponent) :
    (Bᵀ * B).toSquareBlock (rightLabel B) t = (componentMatrix B t)ᵀ * componentMatrix B t := by
  ext i j
  change (∑ l : L, B l i.val * B l j.val) =
    (∑ l : LeftShore B t, B l.val i.val * B l.val j.val)
  calc
    (∑ l : L, B l i.val * B l j.val) =
        ∑ l ∈ Finset.univ.filter (fun l => leftLabel B l = t), B l i.val * B l j.val := by
      symm
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro l hl hskip
      have hne : leftLabel B l ≠ rightLabel B i.val := by
        intro he
        exact hskip (Finset.mem_filter.mpr ⟨hl, he.trans i.property⟩)
      rw [entry_zero_of_label_ne B h01 hne, zero_mul]
    _ = ∑ l : LeftShore B t, B l.val i.val * B l.val j.val :=
      Finset.sum_subtype (p := fun l => leftLabel B l = t) _ (by simp)
        (fun l => B l i.val * B l j.val)

private theorem exists_right_neighbour (B : Matrix L R ℝ) {t : (graph B).ConnectedComponent}
    (l : LeftShore B t) (i : RightShore B t) : ∃ j : RightShore B t, B l.val j.val = 1 := by
  have hwalk : (graph B).Reachable (Sum.inl l.val) (Sum.inr i.val) :=
    SimpleGraph.ConnectedComponent.exact (l.property.trans i.property.symm)
  rcases ((SimpleGraph.reachable_iff_reflTransGen _ _).mp hwalk).cases_head with he | ⟨v, h, _⟩
  · cases he
  · cases v with
    | inl a => exact False.elim h
    | inr r =>
      have hlr : B l.val r = 1 := h
      exact ⟨⟨r, (edge_labels B hlr).symm.trans l.property⟩, hlr⟩

variable [DecidableEq L] [DecidableEq R]

/-- The finrank bound for any incidence graph whose contributing components
have at least ten vertices. -/
theorem ten_mul_finrank_eigenspace_le_card_add_of_components (B : Matrix L R ℝ)
    (h01 : ∀ l r, B l r = 0 ∨ B l r = 1)
    (hPSD : ((5 : ℝ) • (1 : Matrix R R ℝ) - Bᵀ * B).PosSemidef)
    (hten : ∀ t, Contributes (Bᵀ * B) (rightLabel B) 5 t →
      10 ≤ Fintype.card (LeftShore B t) + Fintype.card (RightShore B t)) :
    10 * Module.finrank ℝ (Module.End.eigenspace (Bᵀ * B).mulVecLin 5) ≤
      Fintype.card L + Fintype.card R := by
  letI : Fintype (graph B).ConnectedComponent := Fintype.ofFinite _
  exact FiveCubeGramComponentCount.ten_mul_finrank_eigenspace_le_card_add (leftLabel B)
    (gram_nonneg B h01) hPSD (gram_zero_of_label_ne B h01) (gram_reachable B h01) hten

private theorem block_posSemidef (B : Matrix L R ℝ)
    (hPSD : ((5 : ℝ) • (1 : Matrix R R ℝ) - Bᵀ * B).PosSemidef)
    (t : (graph B).ConnectedComponent) :
    ((5 : ℝ) • (1 : Matrix (RightShore B t) (RightShore B t) ℝ) -
      (Bᵀ * B).toSquareBlock (rightLabel B) t).PosSemidef := by
  classical
  exact FiveCubeGramComponentCount.posSemidef_block (f := rightLabel B) hPSD t

private theorem mem_rows_transpose (B : Matrix L R ℝ) {l : L} {r : R} :
    l ∈ rows Bᵀ r ↔ r ∈ rows B l := by
  simp only [mem_rows, Matrix.transpose_apply]

private theorem noFour_transpose (B : Matrix L R ℝ) (h4 : NoFour (rows B)) :
    NoFour (rows Bᵀ) := by
  intro r s hrs a b har has hbr hbs
  by_contra hab
  exact hrs (h4 hab ((mem_rows_transpose B).mp har) ((mem_rows_transpose B).mp hbr)
    ((mem_rows_transpose B).mp has) ((mem_rows_transpose B).mp hbs))

private theorem noSix_transpose (B : Matrix L R ℝ) (h6 : NoSix (rows B)) :
    NoSix (rows Bᵀ) := by
  intro r s t hrs hrt hst a b c har has hbs hbt hct hcr
  by_contra h
  push_neg at h
  obtain ⟨hab, hac, hbc⟩ := h
  rcases h6 hab hac hbc ((mem_rows_transpose B).mp has) ((mem_rows_transpose B).mp hbs)
      ((mem_rows_transpose B).mp hbt) ((mem_rows_transpose B).mp hct)
      ((mem_rows_transpose B).mp hcr) ((mem_rows_transpose B).mp har) with he | he | he
  · exact hst he
  · exact hrs he.symm
  · exact hrt he.symm

/-- A contributing component admits a strictly positive eigenvector on either
shore and therefore meets the ten-vertex incidence bound. -/
theorem ten_le_card_shores_of_contributes (B : Matrix L R ℝ)
    (h01 : ∀ l r, B l r = 0 ∨ B l r = 1)
    (hPSD : ((5 : ℝ) • (1 : Matrix R R ℝ) - Bᵀ * B).PosSemidef)
    (hrow : ∀ l, (rows B l).card ≤ 3) (hcol : ∀ r, (column (rows B) r).card ≤ 3)
    (h4 : NoFour (rows B)) (h6 : NoSix (rows B))
    (t : (graph B).ConnectedComponent) (ht : Contributes (Bᵀ * B) (rightLabel B) 5 t) :
    10 ≤ Fintype.card (LeftShore B t) + Fintype.card (RightShore B t) := by
  let A := componentMatrix B t
  let K := (Bᵀ * B).toSquareBlock (rightLabel B) t
  have hK : ∀ i j : RightShore B t, 0 ≤ K i j := fun i j => gram_nonneg B h01 i.val j.val
  obtain ⟨z, hz, hze⟩ := ht
  change K *ᵥ z = (5 : ℝ) • z at hze
  have hcoord : ∃ i, z i ≠ 0 := by
    by_contra h
    push_neg at h
    exact hz (funext h)
  obtain ⟨i, hi⟩ := hcoord
  letI : Nonempty (RightShore B t) := ⟨i⟩
  let x : RightShore B t → ℝ := fun j => |z j|
  have hxK : K *ᵥ x = (5 : ℝ) • x :=
    FiveCubePositiveGram.mulVec_abs_eq_smul hK (block_posSemidef B hPSD t) hze
  have hxpos (j : RightShore B t) : 0 < x j := by
    apply lt_of_le_of_ne (abs_nonneg (z j))
    intro hj
    have hzj : x j = 0 := hj.symm
    have hzi : x i = 0 := FiveCubePositiveGram.eq_zero_of_pos_path_of_nonneg
      hK (fun k => abs_nonneg (z k)) hxK (gram_reachable B h01 t j i) hzj
    exact hi (abs_eq_zero.mp hzi)
  have hx : (Aᵀ * A) *ᵥ x = (5 : ℝ) • x := by
    simpa only [K, gram_block_eq B h01 t] using hxK
  let y := A *ᵥ x
  have hxy : Aᵀ *ᵥ y = (5 : ℝ) • x := by
    change Aᵀ *ᵥ (A *ᵥ x) = (5 : ℝ) • x
    rw [Matrix.mulVec_mulVec]
    exact hx
  have hleft : Nonempty (LeftShore B t) := by
    by_contra h
    letI : IsEmpty (LeftShore B t) := ⟨fun l => h ⟨l⟩⟩
    have he := congrFun hxy i
    simp only [Matrix.mulVec_apply_eq_sum, Finset.sum_of_isEmpty, Pi.smul_apply, smul_eq_mul] at he
    exact (ne_of_gt (mul_pos (by norm_num : (0 : ℝ) < 5) (hxpos i))) he.symm
  letI : Nonempty (LeftShore B t) := hleft
  have hypos (l : LeftShore B t) : 0 < y l := by
    obtain ⟨r, hr⟩ := exists_right_neighbour B l i
    have har : A l r = 1 := hr
    change 0 < (A *ᵥ x) l
    rw [Matrix.mulVec_apply_eq_sum]
    have hle : A l r * x r ≤ ∑ s, A l s * x s := Finset.single_le_sum
      (fun s _ => mul_nonneg (entry_nonneg B h01 l.val s.val) (hxpos s).le) (Finset.mem_univ r)
    rw [har, one_mul] at hle
    exact (hxpos r).trans_le hle
  have hA01 (l : LeftShore B t) (r : RightShore B t) : A l r = 0 ∨ A l r = 1 :=
    h01 l.val r.val
  have project_mem {l : LeftShore B t} {r : RightShore B t} (h : r ∈ rows A l) :
      r.val ∈ rows B l.val :=
    (mem_rows B).mpr ((mem_rows A).mp h)
  have hrowA (l : LeftShore B t) : (rows A l).card ≤ 3 := by
    calc
      (rows A l).card ≤ (rows B l.val).card := by
        refine Finset.card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
        intro r hr
        exact project_mem hr
      _ ≤ 3 := hrow l.val
  have hcolA (r : RightShore B t) : (column (rows A) r).card ≤ 3 := by
    calc
      (column (rows A) r).card ≤ (column (rows B) r.val).card := by
        refine Finset.card_le_card_of_injOn Subtype.val ?_ Subtype.val_injective.injOn
        intro l hl
        exact (mem_column (rows B)).mpr (project_mem ((mem_column (rows A)).mp hl))
      _ ≤ 3 := hcol r.val
  have h4A : NoFour (rows A) := by
    intro a b hab r s har hbr has hbs
    exact Subtype.ext (h4 (Subtype.val_injective.ne hab)
      (project_mem har) (project_mem hbr) (project_mem has) (project_mem hbs))
  have h6A : NoSix (rows A) := by
    intro a b c hab hac hbc r s u har hbr hbs hcs hcu hau
    rcases h6 (Subtype.val_injective.ne hab) (Subtype.val_injective.ne hac)
        (Subtype.val_injective.ne hbc) (project_mem har) (project_mem hbr)
        (project_mem hbs) (project_mem hcs) (project_mem hcu) (project_mem hau) with he | he | he
    · exact Or.inl (Subtype.ext he)
    · exact Or.inr (Or.inl (Subtype.ext he))
    · exact Or.inr (Or.inr (Subtype.ext he))
  by_contra hsize
  have htotal : Fintype.card (LeftShore B t) + Fintype.card (RightShore B t) ≤ 9 := by omega
  by_cases hsmaller : Fintype.card (RightShore B t) ≤ Fintype.card (LeftShore B t)
  · have hsmallRight : Fintype.card (RightShore B t) ≤ 4 := by omega
    have hrowT (r : RightShore B t) : rows Aᵀ r = column (rows A) r := by
      ext l
      simp only [mem_rows, mem_column, Matrix.transpose_apply]
    have hcolT (l : LeftShore B t) : column (rows Aᵀ) l = rows A l := by
      ext r
      simp only [mem_rows, mem_column, Matrix.transpose_apply]
    exact no_positive_eigenvector_ordinary_gram Aᵀ (fun r l => hA01 l r) hsmallRight
      (by simpa only [Nat.add_comm] using htotal)
      (fun r => by rw [hrowT r]; exact hcolA r)
      (fun l => by rw [hcolT l]; exact hrowA l)
      (noFour_transpose A h4A) (noSix_transpose A h6A) hxpos
      (by simpa only [Matrix.transpose_transpose] using hx)
  · have hsmallLeft : Fintype.card (LeftShore B t) ≤ 4 := by omega
    have hy : (A * Aᵀ) *ᵥ y = (5 : ℝ) • y := by
      rw [← Matrix.mulVec_mulVec, hxy, Matrix.mulVec_smul]
    exact no_positive_eigenvector_ordinary_gram A hA01 hsmallLeft htotal
      hrowA hcolA h4A h6A hypos hy

/-- A subcubic zero-one incidence matrix with no four- or six-cycles and
`5I - BᵀB` positive semidefinite has at most one eigenvalue-five dimension
per ten vertices. -/
theorem ten_mul_finrank_eigenspace_le_card_add (B : Matrix L R ℝ)
    (h01 : ∀ l r, B l r = 0 ∨ B l r = 1)
    (hPSD : ((5 : ℝ) • (1 : Matrix R R ℝ) - Bᵀ * B).PosSemidef)
    (hrow : ∀ l, (rows B l).card ≤ 3) (hcol : ∀ r, (column (rows B) r).card ≤ 3)
    (h4 : NoFour (rows B)) (h6 : NoSix (rows B)) :
    10 * Module.finrank ℝ (Module.End.eigenspace (Bᵀ * B).mulVecLin 5) ≤
      Fintype.card L + Fintype.card R :=
  ten_mul_finrank_eigenspace_le_card_add_of_components B h01 hPSD
    (ten_le_card_shores_of_contributes B h01 hPSD hrow hcol h4 h6)

end Gram

end FiveCubeBipartiteGram
