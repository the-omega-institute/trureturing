/- GID: D5/S3/Combinatorics/Graph/SpecialPartition/CliquePadding
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/SpecialPartition/CliquePadding
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Row padding and a bridged fresh clique transport triangle factors to clique factors in a connected graph. -/

import D5.S3.Combinatorics.Graph.SpecialPartition.Partition
import D5.S3.Combinatorics.Graph.TriangleFactors.MagyarMartinTriangleFactors
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.SpecialPartition

open Finset
open D5.S3.Combinatorics.Graph.TriangleFactors.MagyarMartinTriangleFactors (HasTriangleFactor)

variable {V : Type*}

/-- The added vertices are indexed by row and then by position within the row. -/
abbrev PaddedVertex (V : Type*) (k m : ℕ) := V ⊕ (Fin (k - 3) × Fin m)

def cliquePadding (G : SimpleGraph V) (k m : ℕ) : SimpleGraph (PaddedVertex V k m) where
  Adj
    | .inl x, .inl y => G.Adj x y
    | .inl _, .inr _ => True
    | .inr _, .inl _ => True
    | .inr x, .inr y => x.1 ≠ y.1
  symm := by
    constructor
    intro x y h
    cases x <;> cases y
    · exact G.symm.symm _ _ h
    · trivial
    · trivial
    · exact Ne.symm h
  loopless := by
    constructor
    intro x
    cases x with
    | inl x => exact G.loopless.irrefl x
    | inr x => exact (fun h => h rfl)

def HasCliqueFactor (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ F : Finset (Finset V), (∀ B ∈ F, G.IsNClique k B) ∧
    ∀ v : V, ∃! B, B ∈ F ∧ v ∈ B

theorem card_paddedVertex [Fintype V] {k m : ℕ} (hk : 3 ≤ k)
    (horder : Fintype.card V = 3 * m) :
    Fintype.card (PaddedVertex V k m) = k * m := by
  have hk' : 3 + (k - 3) = k := by omega
  simp only [PaddedVertex, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, horder]
  rw [← Nat.add_mul, hk']

private theorem factor_card_mul [Fintype V] {G : SimpleGraph V} {k : ℕ}
    {F : Finset (Finset V)} (hk : 0 < k)
    (hclique : ∀ B ∈ F, G.IsNClique k B)
    (hcover : ∀ v : V, ∃! B, B ∈ F ∧ v ∈ B) :
    F.card * k = Fintype.card V := by
  classical
  have hempty : ∅ ∉ F := by
    intro h
    have hc := (hclique ∅ h).card_eq
    simp at hc
    omega
  let P : Finpartition (univ : Finset V) :=
    Finpartition.ofExistsUnique F (fun _ _ => subset_univ _) (fun v _ => hcover v) hempty
  have hsum : (∑ B ∈ F, B.card) = (univ : Finset V).card := P.sum_card_parts
  rw [sum_congr rfl (fun B hB => (hclique B hB).card_eq), sum_const,
    nsmul_eq_mul, Nat.cast_id] at hsum
  simpa using hsum

/-- Push an indexed family of cliques with unique coverage to a finset of blocks. -/
private theorem factor_of_indexed {I : Type*} [Fintype I] {G : SimpleGraph V}
    {k : ℕ} (block : I → Finset V)
    (hclique : ∀ i, G.IsNClique k (block i))
    (hcover : ∀ v, ∃! i, v ∈ block i) : HasCliqueFactor G k := by
  classical
  refine ⟨univ.image block, ?_, ?_⟩
  · intro B hB
    obtain ⟨i, _, rfl⟩ := mem_image.mp hB
    exact hclique i
  · intro v
    obtain ⟨i, hi, huniq⟩ := hcover v
    refine ⟨block i, ⟨mem_image.mpr ⟨i, mem_univ _, rfl⟩, hi⟩, ?_⟩
    rintro B ⟨hB, hv⟩
    obtain ⟨j, _, rfl⟩ := mem_image.mp hB
    exact congrArg block (huniq j hv)

private theorem cliquePadding_of_triangleFactor [Fintype V] (G : SimpleGraph V)
    {k m : ℕ} (hk : 3 ≤ k) (horder : Fintype.card V = 3 * m)
    (h : HasTriangleFactor G) : HasCliqueFactor (cliquePadding G k m) k := by
  classical
  obtain ⟨F, hclique, hcover⟩ := h
  have hF : F.card = m := by
    have hc := factor_card_mul (by decide : 0 < 3) hclique hcover
    omega
  let e : F ≃ Fin m := F.equivFinOfCardEq hF
  let column (j : Fin m) : Finset (Fin (k - 3) × Fin m) :=
    univ.map ⟨fun r => (r, j), fun _ _ hxy => congrArg Prod.fst hxy⟩
  have hcolumn (j : Fin m) (x : Fin (k - 3) × Fin m) :
      x ∈ column j ↔ x.2 = j := by
    rcases x with ⟨r, s⟩
    change (r, s) ∈ univ.map _ ↔ s = j
    rw [mem_map]
    change (∃ a, a ∈ (univ : Finset (Fin (k - 3))) ∧ (a, j) = (r, s)) ↔ s = j
    simp [eq_comm]
  let block (T : F) := T.val.disjSum (column (e T))
  apply factor_of_indexed block
  · intro T
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      cases x with
      | inl x =>
        cases y with
        | inl y =>
          exact (hclique T.val T.property).isClique
            (inl_mem_disjSum.mp hx) (inl_mem_disjSum.mp hy)
            (fun he => hxy (congrArg Sum.inl he))
        | inr y => trivial
      | inr x =>
        cases y with
        | inl y => trivial
        | inr y =>
          change x.1 ≠ y.1
          intro he
          apply hxy
          exact congrArg Sum.inr (Prod.ext he
            ((hcolumn _ _).mp (inr_mem_disjSum.mp hx) |>.trans
              ((hcolumn _ _).mp (inr_mem_disjSum.mp hy)).symm))
    · change (T.val.disjSum (column (e T))).card = k
      rw [card_disjSum, (hclique T.val T.property).card_eq]
      simp only [column, card_map, card_univ, Fintype.card_fin]
      omega
  · intro v
    cases v with
    | inl v =>
      obtain ⟨T, ⟨hT, hv⟩, huniq⟩ := hcover v
      refine ⟨⟨T, hT⟩, inl_mem_disjSum.mpr hv, ?_⟩
      intro U hU
      exact Subtype.ext (huniq U.val ⟨U.property, inl_mem_disjSum.mp hU⟩)
    | inr v =>
      refine ⟨e.symm v.2, inr_mem_disjSum.mpr ((hcolumn _ _).mpr (e.apply_symm_apply _).symm), ?_⟩
      intro T hT
      apply e.injective
      exact ((hcolumn _ _).mp (inr_mem_disjSum.mp hT)).symm.trans (e.apply_symm_apply _).symm

private theorem triangleFactor_of_cliquePadding [Fintype V] (G : SimpleGraph V)
    {k m : ℕ} (hk : 3 ≤ k) (horder : Fintype.card V = 3 * m)
    (h : HasCliqueFactor (cliquePadding G k m) k) : HasTriangleFactor G := by
  classical
  obtain ⟨F, hclique, hcover⟩ := h
  have hF : F.card = m := by
    apply Nat.mul_right_cancel (by omega : 0 < k)
    rw [factor_card_mul (by omega : 0 < k) hclique hcover,
      card_paddedVertex hk horder, Nat.mul_comm]
  let part (v : PaddedVertex V k m) := Classical.choose (hcover v).exists
  have hpart (v : PaddedVertex V k m) : part v ∈ F ∧ v ∈ part v :=
    Classical.choose_spec (hcover v).exists
  have hrowInj (B : Finset (PaddedVertex V k m)) (hB : B ∈ F) :
      Set.InjOn Prod.fst (B.toRight : Set (Fin (k - 3) × Fin m)) := by
    intro x hx y hy he
    by_contra hxy
    have hadj := (hclique B hB).isClique (mem_toRight.mp hx) (mem_toRight.mp hy)
      (fun hxy' => hxy (Sum.inr.inj hxy'))
    exact hadj he
  have hrow (r : Fin (k - 3)) (B : Finset (PaddedVertex V k m)) (hB : B ∈ F) :
      ∃ j : Fin m, (r, j) ∈ B.toRight := by
    let f (j : Fin m) := part (.inr (r, j))
    have hmaps : Set.MapsTo f (↑(univ : Finset (Fin m)) : Set (Fin m)) (↑F) :=
      fun j _ => (hpart (.inr (r, j))).1
    have hinj : Set.InjOn f (↑(univ : Finset (Fin m)) : Set (Fin m)) := by
      intro i _ j _ hij
      have hi := (hpart (.inr (r, i))).2
      have hj := (hpart (.inr (r, j))).2
      have he : (r, i) = (r, j) :=
        hrowInj (f i) (hpart (.inr (r, i))).1 (mem_toRight.mpr hi)
          (mem_toRight.mpr (hij.symm ▸ hj)) rfl
      exact congrArg Prod.snd he
    obtain ⟨j, _, hj⟩ := surjOn_of_injOn_of_card_le f hmaps hinj (by simp [hF]) hB
    exact ⟨j, mem_toRight.mpr (hj ▸ (hpart (.inr (r, j))).2)⟩
  have hright (B : Finset (PaddedVertex V k m)) (hB : B ∈ F) :
      B.toRight.card = k - 3 := by
    have hc : B.toRight.card = (univ : Finset (Fin (k - 3))).card := by
      apply card_bij (fun x _ => x.1)
      · intro x hx
        exact mem_univ _
      · intro x hx y hy he
        exact hrowInj B hB hx hy he
      · intro r hr
        obtain ⟨j, hj⟩ := hrow r B hB
        exact ⟨(r, j), hj, rfl⟩
    simpa using hc
  change HasCliqueFactor G 3
  apply factor_of_indexed (fun B : F => B.val.toLeft)
  · intro B
    refine ⟨?_, ?_⟩
    · intro x hx y hy hxy
      exact (hclique B.val B.property).isClique (mem_toLeft.mp hx) (mem_toLeft.mp hy)
        (fun he => hxy (Sum.inl.inj he))
    · have hsum := B.val.card_toLeft_add_card_toRight
      rw [hright B.val B.property, (hclique B.val B.property).card_eq] at hsum
      omega
  · intro v
    refine ⟨⟨part (.inl v), (hpart (.inl v)).1⟩, mem_toLeft.mpr (hpart (.inl v)).2, ?_⟩
    intro B hB
    exact Subtype.ext ((hcover (.inl v)).unique
      ⟨B.property, mem_toLeft.mp hB⟩ (hpart (.inl v)))

theorem cliquePadding_iff_triangleFactor [Fintype V] (G : SimpleGraph V)
    {k m : ℕ} (hk : 3 ≤ k) (horder : Fintype.card V = 3 * m) :
    HasCliqueFactor (cliquePadding G k m) k ↔ HasTriangleFactor G :=
  ⟨triangleFactor_of_cliquePadding G hk horder, cliquePadding_of_triangleFactor G hk horder⟩

section

open Finset

variable {V : Type*} {k : ℕ}

/-- Keep the old graph and attach the fresh clique to all old vertices at vertex zero. -/
def connectedPadding (G : SimpleGraph V) (k : ℕ) : SimpleGraph (V ⊕ Fin k) where
  Adj
    | .inl x, .inl y => G.Adj x y
    | .inl _, .inr y => y.val = 0
    | .inr x, .inl _ => x.val = 0
    | .inr x, .inr y => x ≠ y
  symm := by
    constructor
    intro x y h
    cases x <;> cases y
    · exact G.symm.symm _ _ h
    · exact h
    · exact h
    · exact Ne.symm h
  loopless := by
    constructor
    intro x
    cases x with
    | inl x => exact G.loopless.irrefl x
    | inr x => exact fun h => h rfl

theorem card_connectedPaddingVertex [Fintype V] (k : ℕ) :
    Fintype.card (V ⊕ Fin k) = Fintype.card V + k := by
  rw [Fintype.card_sum, Fintype.card_fin]

theorem connectedPadding_connected (G : SimpleGraph V) (hk : 0 < k) :
    (connectedPadding G k).Connected := by
  let zero : Fin k := ⟨0, hk⟩
  let : Nonempty (V ⊕ Fin k) := ⟨.inr zero⟩
  refine { preconnected := ?_ }
  suffices reach : ∀ v, (connectedPadding G k).Reachable (.inr zero) v from
    fun u v => (reach u).symm.trans (reach v)
  intro v
  cases v with
  | inl v =>
    exact SimpleGraph.Adj.reachable
      (show (connectedPadding G k).Adj (.inr zero) (.inl v) from rfl)
  | inr v =>
    by_cases h : zero = v
    · rw [← h]
    · exact SimpleGraph.Adj.reachable
        (show (connectedPadding G k).Adj (.inr zero) (.inr v) from h)

section

variable [DecidableEq V]

/-- The block consisting of all fresh vertices. -/
private def freshCliqueBlock (V : Type*) (k : ℕ) [DecidableEq V] : Finset (V ⊕ Fin k) :=
  (∅ : Finset V).disjSum univ

private theorem freshCliqueBlock_isNClique (G : SimpleGraph V) :
    (connectedPadding G k).IsNClique k (freshCliqueBlock V k) := by
  refine ⟨?_, by simp [freshCliqueBlock]⟩
  intro x hx y hy hxy
  cases x with
  | inl x => simp [freshCliqueBlock] at hx
  | inr x =>
    cases y with
    | inl y => simp [freshCliqueBlock] at hy
    | inr y => exact fun h => hxy (congrArg Sum.inr h)

private theorem freshCliqueBlock_mem (G : SimpleGraph V) (hk : 2 ≤ k)
    {F : Finset (Finset (V ⊕ Fin k))}
    (hclique : ∀ B ∈ F, (connectedPadding G k).IsNClique k B)
    (hcover : ∀ v : V ⊕ Fin k, ∃! B, B ∈ F ∧ v ∈ B) :
    freshCliqueBlock V k ∈ F := by
  let one : Fin k := ⟨1, by omega⟩
  obtain ⟨B, ⟨hB, hone⟩, _⟩ := hcover (Sum.inr one)
  have hsub : B ⊆ freshCliqueBlock V k := by
    intro v hv
    cases v with
    | inl v =>
      have hadj := (hclique B hB).isClique hv hone (by simp)
      change (1 : ℕ) = 0 at hadj
      omega
    | inr v => simp [freshCliqueBlock]
  have heq : B = freshCliqueBlock V k :=
    eq_of_subset_of_card_le hsub
      ((freshCliqueBlock_isNClique G).card_eq.trans (hclique B hB).card_eq.symm).le
  exact heq ▸ hB

end

private theorem oldBlock_isNClique (G : SimpleGraph V) {B : Finset V}
    (hB : G.IsNClique k B) :
    (connectedPadding G k).IsNClique k (B.disjSum (∅ : Finset (Fin k))) := by
  refine ⟨?_, by simp [hB.card_eq]⟩
  intro x hx y hy hxy
  cases x with
  | inr x => simp at hx
  | inl x =>
    cases y with
    | inr y => simp at hy
    | inl y =>
      exact hB.isClique (inl_mem_disjSum.mp hx) (inl_mem_disjSum.mp hy)
        (fun h => hxy (congrArg Sum.inl h))

theorem connectedPadding_iff_cliqueFactor (G : SimpleGraph V) (hk : 2 ≤ k) :
    HasCliqueFactor (connectedPadding G k) k ↔ HasCliqueFactor G k := by
  classical
  constructor
  · rintro ⟨F, hclique, hcover⟩
    let fresh := freshCliqueBlock V k
    have hfresh : fresh ∈ F := freshCliqueBlock_mem G hk hclique hcover
    let old := F.erase fresh
    have hright (B : old) : B.val.toRight = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      have heq := (hcover (Sum.inr x)).unique
        ⟨mem_of_mem_erase B.property, mem_toRight.mp hx⟩
        ⟨hfresh, by simp [fresh, freshCliqueBlock]⟩
      exact (ne_of_mem_erase B.property) heq
    apply factor_of_indexed (fun B : old => B.val.toLeft)
    · intro B
      have hB := hclique B.val (mem_of_mem_erase B.property)
      refine ⟨?_, ?_⟩
      · intro x hx y hy hxy
        exact hB.isClique (mem_toLeft.mp hx) (mem_toLeft.mp hy)
          (fun h => hxy (Sum.inl.inj h))
      · have hcard := B.val.card_toLeft_add_card_toRight
        simpa [hright B, hB.card_eq] using hcard
    · intro v
      obtain ⟨B, ⟨hB, hv⟩, huniq⟩ := hcover (Sum.inl v)
      have hne : B ≠ fresh := by
        intro heq
        simp [heq, fresh, freshCliqueBlock] at hv
      refine ⟨⟨B, mem_erase.mpr ⟨hne, hB⟩⟩, mem_toLeft.mpr hv, ?_⟩
      intro C hC
      exact Subtype.ext (huniq C.val ⟨mem_of_mem_erase C.property, mem_toLeft.mp hC⟩)
  · rintro ⟨F, hclique, hcover⟩
    let lift (B : Finset V) : Finset (V ⊕ Fin k) := B.disjSum ∅
    let fresh := freshCliqueBlock V k
    refine ⟨insert fresh (F.image lift), ?_, ?_⟩
    · intro B hB
      rcases mem_insert.mp hB with rfl | hB
      · exact freshCliqueBlock_isNClique G
      · obtain ⟨C, hC, rfl⟩ := mem_image.mp hB
        exact oldBlock_isNClique G (hclique C hC)
    · intro v
      cases v with
      | inl v =>
        obtain ⟨B, ⟨hB, hv⟩, huniq⟩ := hcover v
        refine ⟨lift B, ⟨mem_insert_of_mem (mem_image.mpr ⟨B, hB, rfl⟩),
          inl_mem_disjSum.mpr hv⟩, ?_⟩
        rintro C ⟨hC, hvC⟩
        rcases mem_insert.mp hC with rfl | hC
        · simp [fresh, freshCliqueBlock] at hvC
        · obtain ⟨D, hD, rfl⟩ := mem_image.mp hC
          exact congrArg lift (huniq D ⟨hD, inl_mem_disjSum.mp hvC⟩)
      | inr v =>
        refine ⟨fresh, ⟨mem_insert_self _ _, by simp [fresh, freshCliqueBlock]⟩, ?_⟩
        rintro C ⟨hC, hvC⟩
        rcases mem_insert.mp hC with h | hC
        · exact h
        · obtain ⟨D, _, rfl⟩ := mem_image.mp hC
          simp [lift] at hvC

end

/-- Transport a clique factor to the embedded old vertices, with distances
measured in the ambient graph. -/
theorem hasCliqueFactor_iff_goodEqual_old {V W : Type*}
    [Fintype V] [DecidableEq W] (F : SimpleGraph V) (H : SimpleGraph W)
    (old : V ↪ W) {k d : ℕ}
    (hdist : ∀ u v : V, H.edist (old u) (old v) ≤ (d : ℕ∞) ↔ u = v ∨ F.Adj u v) :
    HasCliqueFactor F k ↔
      ∃ P : Finpartition ((univ : Finset V).map old), GoodEqual H k d P := by
  classical
  constructor
  · rintro ⟨blocks, hclique, hcover⟩
    let parts := (blocks.erase ∅).image (Finset.map old)
    have hsubset : ∀ B ∈ parts, B ⊆ (univ : Finset V).map old := by
      intro B hB w hw
      obtain ⟨A, _, rfl⟩ := mem_image.mp hB
      obtain ⟨v, _, rfl⟩ := mem_map.mp hw
      exact mem_map.mpr ⟨v, mem_univ _, rfl⟩
    have hunique : ∀ w ∈ (univ : Finset V).map old, ∃! B, B ∈ parts ∧ w ∈ B := by
      intro w hw
      obtain ⟨v, _, rfl⟩ := mem_map.mp hw
      obtain ⟨A, ⟨hA, hv⟩, huniq⟩ := hcover v
      refine ⟨A.map old, ⟨mem_image.mpr ⟨A, mem_erase.mpr ⟨?_, hA⟩, rfl⟩,
        mem_map.mpr ⟨v, hv, rfl⟩⟩, ?_⟩
      · exact ne_empty_of_mem hv
      · rintro B ⟨hB, hvB⟩
        obtain ⟨C, hC, rfl⟩ := mem_image.mp hB
        obtain ⟨u, hu, heq⟩ := mem_map.mp hvB
        have huv : u = v := old.injective heq
        subst u
        exact congrArg (Finset.map old) (huniq C ⟨mem_of_mem_erase hC, hu⟩)
    have hempty : ∅ ∉ parts := by
      intro hh
      obtain ⟨A, hA, heq⟩ := mem_image.mp hh
      exact (mem_erase.mp hA).1 (by simpa using heq)
    refine ⟨Finpartition.ofExistsUnique parts hsubset hunique hempty, ?_⟩
    intro B hB
    change B ∈ parts at hB
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hB
    have hA' := hclique A (mem_of_mem_erase hA)
    refine ⟨(card_map _).trans hA'.card_eq, ?_⟩
    intro x hx y hy
    obtain ⟨u, hu, rfl⟩ := mem_map.mp hx
    obtain ⟨v, hv, rfl⟩ := mem_map.mp hy
    apply (hdist u v).mpr
    by_cases huv : u = v
    · exact Or.inl huv
    · exact Or.inr (hA'.isClique hu hv huv)
  · rintro ⟨P, hgood⟩
    let pull (B : Finset W) := (univ : Finset V).filter (fun v => old v ∈ B)
    have hpull (B : Finset W) (hB : B ∈ P.parts) : (pull B).map old = B := by
      ext w
      constructor
      · intro hw
        obtain ⟨v, hv, rfl⟩ := mem_map.mp hw
        exact (mem_filter.mp hv).2
      · intro hw
        obtain ⟨v, _, rfl⟩ := mem_map.mp (P.le hB hw)
        exact mem_map.mpr ⟨v, mem_filter.mpr ⟨mem_univ _, hw⟩, rfl⟩
    refine ⟨P.parts.image pull, ?_, ?_⟩
    · intro A hA
      obtain ⟨B, hB, rfl⟩ := mem_image.mp hA
      obtain ⟨hcard, hbound⟩ := hgood B hB
      refine ⟨?_, ?_⟩
      · intro u hu v hv huv
        exact ((hdist u v).mp (hbound (mem_filter.mp hu).2
          (mem_filter.mp hv).2)).resolve_left huv
      · rw [← card_map old, hpull B hB, hcard]
    · intro v
      obtain ⟨B, ⟨hB, hv⟩, huniq⟩ :=
        P.existsUnique_mem (mem_map.mpr ⟨v, mem_univ _, rfl⟩)
      refine ⟨pull B, ⟨mem_image.mpr ⟨B, hB, rfl⟩,
        mem_filter.mpr ⟨mem_univ _, hv⟩⟩, ?_⟩
      rintro A ⟨hA, hvA⟩
      obtain ⟨C, hC, rfl⟩ := mem_image.mp hA
      exact congrArg pull (huniq C ⟨hC, (mem_filter.mp hvA).2⟩)

end D5.S3.Combinatorics.Graph.SpecialPartition
