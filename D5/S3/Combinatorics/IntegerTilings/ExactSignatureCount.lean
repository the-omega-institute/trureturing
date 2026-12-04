/- GID: D5/S3/Combinatorics/IntegerTilings/ExactSignatureCount
   generality: G
   mirror-B: D5/B/S3/Combinatorics/IntegerTilings/ExactSignatureCount
   mirror-E: none(waiver:symbolic-proof)
   anchors: []
   utility: kind=none
   digest: Count subsets with exact edge-label signatures by signed clique inclusion–exclusion. -/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Finset.Sym

/-!
# Exact cutoff counts from pair signatures

A label on each unordered pair induces the set of labels on the distinct pairs of a
subset. Label containment is a clique condition. An alternating sum of clique counts
isolates each exact signature, and a supplied classification selects the signatures to count.
-/

open Finset
open scoped BigOperators Sym2

namespace ExactSignatureCount

variable {α σ : Type*} [DecidableEq α] [DecidableEq σ]

/-- The graph induced on the finite carrier V contributes its k-vertex cliques. -/
def cliqueCount (G : SimpleGraph α) [DecidableRel G.Adj] (V : Finset α) (k : ℕ) : ℕ :=
  ((V.powersetCard k).filter (fun E : Finset α ↦ G.IsClique E)).card

@[simp] theorem cliqueCount_zero (G : SimpleGraph α) [DecidableRel G.Adj] (V : Finset α) :
    cliqueCount G V 0 = 1 := by
  simp [cliqueCount, filter_singleton]

@[simp] theorem cliqueCount_empty (G : SimpleGraph α) [DecidableRel G.Adj] (k : ℕ) :
    cliqueCount G ∅ k = if k = 0 then 1 else 0 := by
  cases k with
  | zero => simp
  | succ k => simp [cliqueCount]

/-- A positive-size clique either avoids v or extends a clique in its open neighborhood. -/
theorem cliqueCount_succ (G : SimpleGraph α) [DecidableRel G.Adj]
    {V : Finset α} {v : α} (hv : v ∈ V) (k : ℕ) :
    cliqueCount G V (k + 1) =
      cliqueCount G (V.erase v) (k + 1) + cliqueCount G (V.filter (G.Adj v)) k := by
  let W := V.erase v
  have hvW : v ∉ W := notMem_erase _ _
  have hV : insert v W = V := insert_erase hv
  have hN : W.filter (G.Adj v) = V.filter (G.Adj v) := by
    ext w
    simp only [W, mem_filter, mem_erase]
    exact ⟨fun h ↦ ⟨h.1.2, h.2⟩, fun h ↦ ⟨⟨h.2.ne.symm, h.1⟩, h.2⟩⟩
  let A := (W.powersetCard (k + 1)).filter (fun E : Finset α ↦ G.IsClique E)
  let B := ((W.filter (G.Adj v)).powersetCard k).filter (fun E : Finset α ↦ G.IsClique E)
  have hsplit : (V.powersetCard (k + 1)).filter (fun E : Finset α ↦ G.IsClique E) = A ∪ B.image (insert v) := by
    rw [← hV, powersetCard_succ_insert hvW, filter_union, filter_image]
    congr 1
    congr 1
    ext S
    simp only [B, mem_filter, mem_powersetCard]
    constructor
    · rintro ⟨⟨hSW, hk⟩, hcl⟩
      have hvS : v ∉ S := fun h ↦ hvW (hSW h)
      obtain ⟨hcl, hAdj⟩ := (G.isClique_insert_of_notMem hvS).mp (by
        simpa only [coe_insert] using hcl)
      exact ⟨⟨fun w hw ↦ mem_filter.mpr ⟨hSW hw, hAdj w hw⟩, hk⟩, hcl⟩
    · rintro ⟨⟨hSN, hk⟩, hcl⟩
      have hSW : S ⊆ W := hSN.trans (filter_subset _ _)
      have hvS : v ∉ S := fun h ↦ hvW (hSW h)
      refine ⟨⟨hSW, hk⟩, ?_⟩
      rw [coe_insert, G.isClique_insert_of_notMem hvS]
      exact ⟨hcl, fun w hw ↦ (mem_filter.mp (hSN hw)).2⟩
  have hdisjoint : Disjoint A (B.image (insert v)) := by
    refine disjoint_left.mpr fun S hA hB ↦ ?_
    obtain ⟨T, _, rfl⟩ := mem_image.mp hB
    exact hvW ((mem_powersetCard.mp (mem_filter.mp hA).1).1 (mem_insert_self _ _))
  have hcard : (B.image (insert v)).card = B.card := by
    refine card_image_of_injOn fun S hS T hT hST ↦ ?_
    have hsub {U : Finset α} (hU : U ∈ B) : U ⊆ W :=
      (mem_powersetCard.mp (mem_filter.mp hU).1).1.trans (filter_subset _ _)
    have hvS : v ∉ S := fun h ↦ hvW (hsub hS h)
    have hvT : v ∉ T := fun h ↦ hvW (hsub hT h)
    simpa only [erase_insert hvS, erase_insert hvT] using congrArg (fun U ↦ U.erase v) hST
  unfold cliqueCount
  rw [hsplit, card_union_of_disjoint hdisjoint, hcard]
  simp only [A, B, hN, W]

/-- The distinct labels of the unordered pairs of distinct vertices in E. -/
def signature (label : Sym2 α → σ) (E : Finset α) : Finset σ :=
  (E.sym2.filter fun e ↦ ¬ e.IsDiag).image label

/-- Graph H_U, whose edges are the distinct pairs with labels in U. -/
def allowedGraph (label : Sym2 α → σ) (U : Finset σ) : SimpleGraph α where
  Adj a b := a ≠ b ∧ label s(a, b) ∈ U
  symm := ⟨fun a b ⟨hne, hlabel⟩ ↦ ⟨hne.symm, by rwa [← Sym2.eq_swap (a := a)]⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

instance (label : Sym2 α → σ) (U : Finset σ) : DecidableRel (allowedGraph label U).Adj :=
  fun a b ↦ inferInstanceAs (Decidable (a ≠ b ∧ label s(a, b) ∈ U))

theorem isClique_allowedGraph_iff (label : Sym2 α → σ) (U : Finset σ) (E : Finset α) :
    (allowedGraph label U).IsClique E ↔ signature label E ⊆ U := by
  rw [SimpleGraph.isClique_iff]
  constructor
  · intro h x hx
    obtain ⟨e, he, rfl⟩ := mem_image.mp hx
    induction e using Sym2.ind with
    | _ a b =>
      obtain ⟨hab, hne⟩ := mem_filter.mp he
      obtain ⟨ha, hb⟩ := mk_mem_sym2_iff.mp hab
      exact (h ha hb (fun heq ↦ hne (Sym2.mk_isDiag_iff.mpr heq))).2
  · intro h a ha b hb hne
    exact ⟨hne, h (mem_image.mpr ⟨s(a, b), mem_filter.mpr
      ⟨mk_mem_sym2_iff.mpr ⟨ha, hb⟩, fun hd ↦ hne (Sym2.mk_isDiag_iff.mp hd)⟩, rfl⟩)⟩

/-- Inclusion-exclusion isolates a signature S by summing over the allowed label sets U. -/
private theorem signature_weight (S F : Finset σ) :
    (∑ U ∈ F.powerset, (-1 : ℤ) ^ (F.card - U.card) * (if S ⊆ U then 1 else 0)) =
      if S = F then 1 else 0 := by
  by_cases hSF : S ⊆ F
  · let omitted : σ → ℤ := fun x ↦ if x ∈ S then 0 else -1
    have hterm (U : Finset σ) (hU : U ∈ F.powerset) :
        (-1 : ℤ) ^ (F.card - U.card) * (if S ⊆ U then 1 else 0) =
          (∏ _ ∈ U, (1 : ℤ)) * ∏ x ∈ F \ U, omitted x := by
      simp only [prod_const_one, one_mul]
      by_cases hSU : S ⊆ U
      · rw [ite_eq_left hSU, mul_one, ← card_sdiff_of_subset (mem_powerset.mp hU), ← prod_const]
        apply prod_congr rfl
        intro x hx
        exact (ite_eq_right (fun hxS ↦ (mem_sdiff.mp hx).2 (hSU hxS))).symm
      · rw [ite_eq_right hSU, mul_zero]
        obtain ⟨x, hxS, hxU⟩ := not_subset.mp hSU
        exact (Finset.prod_eq_zero (f := omitted) (mem_sdiff.mpr ⟨hSF hxS, hxU⟩)
          (ite_eq_left hxS)).symm
    rw [sum_congr rfl hterm, ← prod_add]
    by_cases hEq : S = F
    · rw [ite_eq_left hEq]
      exact prod_eq_one fun x hx ↦ by simp [omitted, hEq, hx]
    · rw [ite_eq_right hEq]
      have hFS : ¬ F ⊆ S := fun h ↦ hEq (Subset.antisymm hSF h)
      obtain ⟨x, hxF, hxS⟩ := not_subset.mp hFS
      exact Finset.prod_eq_zero (f := fun x ↦ 1 + omitted x) hxF (by simp [omitted, hxS])
  · rw [ite_eq_right (fun heq : S = F ↦ hSF (heq ▸ Subset.rfl))]
    exact sum_eq_zero fun U hU ↦ by
      rw [ite_eq_right (fun hSU ↦ hSF (hSU.trans (mem_powerset.mp hU))), mul_zero]

/-- The signed clique sum for signature F at size k. -/
def multiplicity (label : Sym2 α → σ) (V : Finset α) (k : ℕ) (F : Finset σ) : ℤ :=
  ∑ U ∈ F.powerset, (-1 : ℤ) ^ (F.card - U.card) * cliqueCount (allowedGraph label U) V k

/-- The signed clique sum counts exactly the subsets with signature F. -/
theorem multiplicity_eq_card (label : Sym2 α → σ) (V : Finset α) (k : ℕ) (F : Finset σ) :
    multiplicity label V k F =
      (((V.powersetCard k).filter fun E ↦ signature label E = F).card : ℤ) := by
  have hcount (U : Finset σ) : (cliqueCount (allowedGraph label U) V k : ℤ) =
      ∑ E ∈ V.powersetCard k, if signature label E ⊆ U then 1 else 0 := by
    rw [sum_boole]
    exact congrArg (fun t : Finset (Finset α) ↦ (t.card : ℤ))
      (filter_congr fun E _ ↦ isClique_allowedGraph_iff label U E)
  simp only [multiplicity, hcount, mul_sum]
  rw [sum_comm]
  simp only [signature_weight, sum_boole]

/-- A correct signature criterion counts the selected k-subsets by summing their multiplicities. -/
theorem count_at_size (label : Sym2 α → σ) (V : Finset α) (k : ℕ) (P : Finset α → Prop)
    (accept : Finset σ → Prop) [DecidablePred P] [DecidablePred accept]
    (correct : ∀ E ∈ V.powersetCard k, P E ↔ accept (signature label E)) :
    (((V.powersetCard k).filter P).card : ℤ) =
      ∑ F ∈ (signature label V).powerset.filter accept, multiplicity label V k F := by
  have hsub (E : Finset α) (hE : E ⊆ V) : signature label E ⊆ signature label V := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := mem_image.mp hx
    obtain ⟨he, hdiag⟩ := mem_filter.mp he
    exact mem_image.mpr ⟨e,
      mem_filter.mpr ⟨mem_sym2_iff.mpr fun a ha ↦ hE (mem_sym2_iff.mp he a ha), hdiag⟩, rfl⟩
  simp_rw [multiplicity_eq_card, ← Nat.cast_sum]
  congr 1
  rw [sum_card_fiberwise_eq_card_filter]
  congr 1
  exact filter_congr fun E hE ↦ by
    rw [correct E hE, mem_filter, mem_powerset]
    exact (and_iff_right (hsub E (mem_powersetCard.mp hE).1)).symm

/-- Sum the accepted signature classes over any finite set of permitted cardinalities. -/
theorem count_at_cutoff {σk : ℕ → Type*} [∀ k, DecidableEq (σk k)]
    (label : ∀ k, Sym2 α → σk k) (V : Finset α) (sizes : Finset ℕ)
    (P : Finset α → Prop) (accept : ∀ k, Finset (σk k) → Prop)
    [DecidablePred P] [∀ k, DecidablePred (accept k)]
    (correct : ∀ k ∈ sizes, ∀ E ∈ V.powersetCard k, P E ↔ accept k (signature (label k) E)) :
    (((V.powerset.filter fun E ↦ E.card ∈ sizes ∧ P E).card) : ℤ) =
      ∑ k ∈ sizes, ∑ F ∈ (signature (label k) V).powerset.filter (accept k),
        multiplicity (label k) V k F := by
  have hfiber (k : ℕ) : (V.powerset.filter P).filter (fun E ↦ E.card = k) =
      (V.powersetCard k).filter P := by
    ext E
    simp only [mem_filter, mem_powerset, mem_powersetCard]
    exact and_right_comm
  have hpartition : (V.powerset.filter fun E ↦ E.card ∈ sizes ∧ P E).card =
      ∑ k ∈ sizes, ((V.powersetCard k).filter P).card := by
    simp_rw [← hfiber]
    rw [sum_card_fiberwise_eq_card_filter]
    congr 1
    ext E
    simp only [mem_filter, mem_powerset]
    exact ⟨fun ⟨hV, hsize, hP⟩ ↦ ⟨⟨hV, hP⟩, hsize⟩,
      fun ⟨⟨hV, hP⟩, hsize⟩ ↦ ⟨hV, hsize, hP⟩⟩
  rw [hpartition, Nat.cast_sum]
  exact sum_congr rfl fun k hk ↦ count_at_size (label k) V k P (accept k) (correct k hk)

end ExactSignatureCount
