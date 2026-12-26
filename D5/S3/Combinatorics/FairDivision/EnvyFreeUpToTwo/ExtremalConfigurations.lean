/- GID: D5/S3/Combinatorics/FairDivision/EnvyFreeUpToTwo/ExtremalConfigurations
   generality: G
   mirror-B: D5/B/S3/Combinatorics/FairDivision/EnvyFreeUpToTwo/ExtremalConfigurations
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A finite extremum yields a complete partition with two supported bundles. -/

import D5.S3.Combinatorics.FairDivision.EnvyFreeUpToTwo.Valuations
import Mathlib.Tactic.DeriveFintype

/-!
# Envy-free allocation after deleting any two goods

Ashuri, Gkatzelis and Sgouritsa, arXiv:2412.00254v2, Theorem 3.1
and Section 4. The additive extremal argument follows AlyciaBHZ's
Lean4Human 9CBB discussion (CC BY 4.0):
https://github.com/lean4human/L4H-20261222-082522-9CBB-EnvyFreeUpToAnyTwoGoodsForAtMostFourAgents/issues/2#issuecomment-7944571671
The Lean formalization and proof decomposition were developed for 9CBB.
-/

namespace D5.S3.Combinatorics.FairDivision.EnvyFreeUpToTwo

-- FourCompletion
section
namespace Construction

open Finset

variable {m : Nat}

def QuadDisjoint (A B C D : Finset (Fin m)) : Prop :=
  ∀ r s : Fin 4, r ≠ s →
    Disjoint ((![A,B,C,D] : Fin 4 → _) r) ((![A,B,C,D] : Fin 4 → _) s)

theorem quad_disjoint {A B C D : Finset (Fin m)}
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hAD : Disjoint A D)
    (hBC : Disjoint B C) (hBD : Disjoint B D) (hCD : Disjoint C D) :
    QuadDisjoint A B C D := by
  intro i j h
  fin_cases i <;> fin_cases j <;>
    first | exact hAB | exact hAC | exact hAD | exact hBC | exact hBD | exact hCD |
      exact hAB.symm | exact hAC.symm | exact hAD.symm |
      exact hBC.symm | exact hBD.symm | exact hCD.symm | exact (h rfl).elim

theorem quad_partition {A B C D : Finset (Fin m)} (h : QuadDisjoint A B C D)
    (hu : (A ∪ B) ∪ (C ∪ D) = univ) : PartitionOn ![A,B,C,D] univ := by
  refine ⟨fun _ => subset_univ _, ?_, h⟩
  intro g _
  have hm : g ∈ (A ∪ B) ∪ (C ∪ D) := hu.symm ▸ mem_univ _
  rcases mem_union.mp hm with ha | hc
  · rcases mem_union.mp ha with ha | hb
    · exact ⟨0,ha⟩
    · exact ⟨1,hb⟩
  · rcases mem_union.mp hc with hc | hd
    · exact ⟨2,hc⟩
    · exact ⟨3,hd⟩

theorem supports_four {k : Nat} {u : Fin m → ℝ} {A B C D : Finset (Fin m)} {r : Fin 4} :
    Supports k u ![A,B,C,D] r ↔
      trim k u A ≤ value u ((![A,B,C,D] : Fin 4 → _) r) ∧
      trim k u B ≤ value u ((![A,B,C,D] : Fin 4 → _) r) ∧
      trim k u C ≤ value u ((![A,B,C,D] : Fin 4 → _) r) ∧
      trim k u D ≤ value u ((![A,B,C,D] : Fin 4 → _) r) := by
  constructor
  · intro h
    exact ⟨h 0,h 1,h 2,h 3⟩
  · rintro ⟨hA,hB,hC,hD⟩ j
    fin_cases j
    · exact hA
    · exact hB
    · exact hC
    · exact hD

private theorem complete_two_supports {v : Fin 4 → Fin m → ℝ} (hv : ∀ i g, 0 ≤ v i g)
    {A B C D : Finset (Fin m)} (hd : QuadDisjoint A B C D)
    (hAB : value (v 0) A < value (v 0) B)
    {i j : Fin 4} (hC : Supports 1 (v i) ![A,B,C,D] 2)
    (hD : Supports 1 (v j) ![A,B,C,D] 3) :
    ∃ B' C' D' : Finset (Fin m), PartitionOn ![A,B',C',D'] univ ∧
      value (v 0) A < value (v 0) B' ∧ trim 1 (v 0) B' ≤ value (v 0) A ∧
      Supports 1 (v i) ![A,B',C',D'] 2 ∧ Supports 1 (v j) ![A,B',C',D'] 3 ∧
      value (v i) C ≤ value (v i) C' ∧ value (v j) D ≤ value (v j) D' := by
  obtain ⟨B',hsub,hB,hmin⟩ := minimal_above (v 0) B hAB
  let used := (A ∪ B') ∪ (C ∪ D)
  let R := univ \ used
  have hCA : Disjoint A C := hd 0 2 (by decide)
  have hDA : Disjoint A D := hd 0 3 (by decide)
  have hCB : Disjoint B' C := (show Disjoint B C from hd 1 2 (by decide)).mono_left hsub
  have hDB : Disjoint B' D := (show Disjoint B D from hd 1 3 (by decide)).mono_left hsub
  have hAR : Disjoint A R := disjoint_sdiff.mono_left (subset_union_left.trans subset_union_left)
  have hBR : Disjoint B' R := disjoint_sdiff.mono_left (subset_union_right.trans subset_union_left)
  have hCR : Disjoint C R := disjoint_sdiff.mono_left (subset_union_left.trans subset_union_right)
  have hDR : Disjoint D R := disjoint_sdiff.mono_left (subset_union_right.trans subset_union_right)
  obtain ⟨C',D',hU,hCD,hm,hi,hj⟩ := add_or_bisect (v i) (v j) (hv i) (hv j) C D R
    (hd 2 3 (by decide)) hCR hDR ⟨hC 3,hD 2⟩
  have hA_all : Disjoint A (C' ∪ D') := by
    rw [hU]
    exact disjoint_union_right.mpr ⟨disjoint_union_right.mpr ⟨hCA,hDA⟩,hAR⟩
  have hB_all : Disjoint B' (C' ∪ D') := by
    rw [hU]
    exact disjoint_union_right.mpr ⟨disjoint_union_right.mpr ⟨hCB,hDB⟩,hBR⟩
  have hAB' : Disjoint A B' := (show Disjoint A B from hd 0 1 (by decide)).mono_right hsub
  have hu : A ∪ B' ∪ (C' ∪ D') = univ := by
    rw [hU, ← union_assoc]
    exact union_sdiff_of_subset (subset_univ used)
  have hp := quad_partition (quad_disjoint hAB' (disjoint_union_right.mp hA_all).1
    (disjoint_union_right.mp hA_all).2 (disjoint_union_right.mp hB_all).1
    (disjoint_union_right.mp hB_all).2 hCD) hu
  refine ⟨B',C',D',hp,hB,trim_one_le (hv 0) (value_nonneg (hv 0) _) hmin,?_,?_,hi,hj⟩
  · exact supports_four.mpr ⟨(hC 0).trans hi,(trim_mono hsub).trans ((hC 1).trans hi),
      trim_le_full (hv i) _,hm.1⟩
  · exact supports_four.mpr ⟨(hD 0).trans hj,(trim_mono hsub).trans ((hD 1).trans hj),
      hm.2,trim_le_full (hv j) _⟩

end Construction
end


-- FourModel
section
namespace Construction

open Finset

inductive FourAssignment
  | none
  | one (last : Fin 4)
  | two (third last : Fin 4)
  deriving DecidableEq, Fintype

variable {m : Nat}

def FourConfig (v : Fin 4 → Fin m → ℝ) (B : Fin 4 → Finset (Fin m))
    (assigned : FourAssignment) : Prop :=
  (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
    match assigned with
    | .none => True
    | .one i => i ≠ 0 ∧ Supports 1 (v i) B 3
    | .two i j => i ≠ 0 ∧ j ≠ 0 ∧ i ≠ j ∧ Supports 1 (v i) B 2 ∧ Supports 1 (v j) B 3

noncomputable def score4 (v : Fin 4 → Fin m → ℝ) (B : Fin 4 → Finset (Fin m)) :
    FourAssignment → ℝ
  | .none => min (value (v 0) (B 0)) (min (value (v 0) (B 1))
      (min (value (v 0) (B 2)) (value (v 0) (B 3))))
  | .one _ => min (value (v 0) (B 0)) (min (value (v 0) (B 1)) (value (v 0) (B 2)))
  | .two _ _ => min (value (v 0) (B 0)) (value (v 0) (B 1))

def maximal_bound (v : Fin 4 → Fin m → ℝ) (a : ℝ) : Prop :=
  ∀ B k, FourConfig v B k → score4 v B k ≤ a

private theorem max_four (v : Fin 4 → Fin m → ℝ) :
    ∃ B k, FourConfig v B k ∧ maximal_bound v (score4 v B k) := by
  classical
  let t := (univ : Finset ((Fin 4 → Finset (Fin m)) × FourAssignment)).filter
    fun p => FourConfig v p.1 p.2
  have hE : FourConfig v (fun _ => ∅) .none :=
    ⟨fun _ _ _ => disjoint_empty_left _,trivial⟩
  obtain ⟨p,hp,hm⟩ := exists_max_image t (fun p => score4 v p.1 p.2)
    ⟨(fun _ => ∅,.none),mem_filter.mpr ⟨mem_univ _,hE⟩⟩
  exact ⟨p.1,p.2,(mem_filter.mp hp).2,
    fun B k h => hm (B,k) (mem_filter.mpr ⟨mem_univ _,h⟩)⟩

theorem forbid_four_none {v : Fin 4 → Fin m → ℝ} {t : ℝ} (ht : maximal_bound v t)
    {A B C D : Finset (Fin m)} (hd : QuadDisjoint A B C D)
    (hA : t < value (v 0) A) (hB : t < value (v 0) B)
    (hC : t < value (v 0) C) (hD : t < value (v 0) D) : False := by
  have hm := ht ![A,B,C,D] .none ⟨hd,trivial⟩
  change min (value (v 0) A) (min (value (v 0) B) (min (value (v 0) C) (value (v 0) D))) ≤ t at hm
  exact not_lt_of_ge hm (lt_min hA (lt_min hB (lt_min hC hD)))

theorem forbid_four_one {v : Fin 4 → Fin m → ℝ} {t : ℝ} (ht : maximal_bound v t)
    {A B C D : Finset (Fin m)} (hd : QuadDisjoint A B C D)
    {i : Fin 4} (hi : i ≠ 0) (hS : Supports 1 (v i) ![A,B,C,D] 3)
    (hA : t < value (v 0) A) (hB : t < value (v 0) B) (hC : t < value (v 0) C) : False := by
  have hm := ht ![A,B,C,D] (.one i) ⟨hd,hi,hS⟩
  exact not_lt_of_ge hm (lt_min hA (lt_min hB hC))

theorem forbid_four_two {v : Fin 4 → Fin m → ℝ} {t : ℝ} (ht : maximal_bound v t)
    {A B C D : Finset (Fin m)} (hd : QuadDisjoint A B C D)
    {i j : Fin 4} (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j)
    (hC : Supports 1 (v i) ![A,B,C,D] 2) (hD : Supports 1 (v j) ![A,B,C,D] 3)
    (hA : t < value (v 0) A) (hB : t < value (v 0) B) : False := by
  have hm := ht ![A,B,C,D] (.two i j) ⟨hd,hi,hj,hij,hC,hD⟩
  exact not_lt_of_ge hm (lt_min hA hB)

private theorem max_four_pos {v : Fin 4 → Fin m → ℝ} (pos : ∀ g, 0 < v 0 g)
    (hm : 4 ≤ m) {t : ℝ} (ht : maximal_bound v t) : 0 < t := by
  let f (i : Fin 4) : Fin m := ⟨i.val, lt_of_lt_of_le i.isLt hm⟩
  let start (i : Fin 4) : Finset (Fin m) := {f i}
  have hd : ∀ i j, i ≠ j → Disjoint (start i) (start j) := by
    intro i j hij
    simp only [start,disjoint_singleton]
    exact fun h => hij (Fin.ext (by exact congrArg (fun x : Fin m => x.val) h))
  have hstart := ht start .none ⟨hd,trivial⟩
  change min (value (v 0) (start 0)) (min (value (v 0) (start 1))
    (min (value (v 0) (start 2)) (value (v 0) (start 3)))) ≤ t at hstart
  have hs (i : Fin 4) : 0 < value (v 0) (start i) := by simpa [start,value] using pos (f i)
  exact (lt_min (hs 0) (lt_min (hs 1) (lt_min (hs 2) (hs 3)))).trans_le hstart

end Construction
end


-- SwapOptimization
section
namespace Construction

open Finset
variable {G : Type} [DecidableEq G]

def swapPiece (S : Finset G) (take give : G) : Finset G := insert take (S.erase give)

private theorem swap_card {S : Finset G} {take give : G} (hg : give ∈ S) (ht : take ∉ S) :
    (swapPiece S take give).card = S.card := by
  rw [swapPiece, card_insert_of_notMem (fun h => ht (erase_subset _ _ h)), card_erase_of_mem hg]
  exact Nat.sub_add_cancel (card_pos.mpr ⟨give,hg⟩)

theorem value_swap {u : G → ℝ} {S : Finset G} {take give : G}
    (hg : give ∈ S) (ht : take ∉ S) :
    value u (swapPiece S take give) + u give = value u S + u take := by
  have h₁ : value u (swapPiece S take give) = u take + value u (S.erase give) :=
    sum_insert (fun h => ht (erase_subset _ _ h))
  have h₂ := sum_erase_add S u hg
  change value u (S.erase give) + u give = value u S at h₂
  linarith

theorem trim_swap_mono {u : G → ℝ} (k : Nat) {S : Finset G} {take give : G}
    (hg : give ∈ S) (ht : take ∉ S) (h : u give ≤ u take) :
    trim k u S ≤ trim k u (swapPiece S take give) := by
  apply trim_le_iff.mpr
  intro T hTS hc
  rw [← swap_card hg ht] at hc
  by_cases hgt : give ∈ T
  · have htt : take ∉ T := fun hm => ht (hTS hm)
    have hsub : swapPiece T take give ⊆ swapPiece S take give :=
      insert_subset_insert take (erase_subset_erase _ hTS)
    have hcard := swap_card hgt htt
    have htr := value_le_trim (k := k) (u := u) hsub (hcard ▸ hc)
    have hv := value_swap (u := u) hgt htt
    linarith
  · have hsub : T ⊆ swapPiece S take give := by
      intro g hm
      exact mem_insert_of_mem (mem_erase.mpr ⟨fun eq => hgt (eq ▸ hm), hTS hm⟩)
    exact value_le_trim hsub hc

theorem swap_disjoint_union {P Q : Finset G} (hd : Disjoint P Q)
    {p q : G} (hp : p ∈ P) (hq : q ∈ Q) :
    swapPiece P q p ∪ swapPiece Q p q = P ∪ Q ∧
      Disjoint (swapPiece P q p) (swapPiece Q p q) := by
  have hpQ : p ∉ Q := fun h => disjoint_left.mp hd hp h
  have hqP : q ∉ P := fun h => disjoint_left.mp hd h hq
  have hpq : p ≠ q := fun h => hpQ (h ▸ hq)
  constructor
  · ext g
    by_cases hgp : g = p
    · subst g
      simp [swapPiece,hp]
    · by_cases hgq : g = q
      · subst g
        simp [swapPiece,hq]
      · simp [swapPiece,hgp,hgq]
  · apply disjoint_left.mpr
    intro g hg₁ hg₂
    by_cases hgp : g = p
    · subst g
      simp [swapPiece,hpq] at hg₁
    · by_cases hgq : g = q
      · subst g
        simp [swapPiece,hpq.symm] at hg₂
      · exact disjoint_left.mp hd
          (by simpa [swapPiece,hgp,hgq] using hg₁)
          (by simpa [swapPiece,hgp,hgq] using hg₂)

theorem swap_back {S : Finset G} {a b : G} (ha : a ∈ S) (hb : b ∉ S) :
    swapPiece (swapPiece S b a) a b = S := by
  have hab : a ≠ b := fun e => hb (e ▸ ha)
  ext g
  by_cases hg : g = a
  · subst g
    simp [swapPiece,ha]
  · by_cases hg' : g = b
    · subst g
      simp [swapPiece,hg,hb]
    · simp [swapPiece,hg,hg']

theorem normalized_pair (u v : G → ℝ) (P Q : Finset G) (hPQ : Disjoint P Q) :
    ∃ A B : Finset G, A ∪ B = P ∪ Q ∧ Disjoint A B ∧ A.card = P.card ∧
      value u P ≤ value u A ∧ value v Q ≤ value v B ∧
      (∀ k, trim k u P ≤ trim k u A ∧ trim k u B ≤ trim k u Q ∧
        trim k v Q ≤ trim k v B ∧ trim k v A ≤ trim k v P) ∧
      (∀ a ∈ A, ∀ b ∈ B, u a ≤ u b → v b ≤ v a →
        ¬ (u a < u b ∨ v b < v a)) := by
  classical
  let pool := P ∪ Q
  let W (X : Finset G × Finset G) : Prop :=
    X.1 ∪ X.2 = pool ∧ Disjoint X.1 X.2 ∧ X.1.card = P.card ∧
      value u P ≤ value u X.1 ∧ value v Q ≤ value v X.2 ∧
      ∀ k, trim k u P ≤ trim k u X.1 ∧ trim k u X.2 ≤ trim k u Q ∧
        trim k v Q ≤ trim k v X.2 ∧ trim k v X.1 ≤ trim k v P
  let states := (pool.powerset ×ˢ pool.powerset).filter W
  have hm (X : Finset G × Finset G) (h : W X) : X ∈ states := by
    refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_powerset.mpr ?_, mem_powerset.mpr ?_⟩,h⟩
    · rw [← h.1]; exact subset_union_left
    · rw [← h.1]; exact subset_union_right
  have hstart : W (P,Q) := ⟨rfl,hPQ,rfl,le_rfl,le_rfl,fun _ => ⟨le_rfl,le_rfl,le_rfl,le_rfl⟩⟩
  obtain ⟨⟨A,B⟩, hAB, hmax⟩ :=
    exists_max_image states (fun X => value u X.1 + value v X.2) ⟨(P,Q),hm _ hstart⟩
  obtain ⟨hU,hD,hCard,hu,hv,hk⟩ := (mem_filter.mp hAB).2
  refine ⟨A,B,hU,hD,hCard,hu,hv,hk,fun a ha b hb hab hba hs => ?_⟩
  have haB : a ∉ B := fun h => disjoint_left.mp hD ha h
  have hbA : b ∉ A := fun h => disjoint_left.mp hD h hb
  let A' := swapPiece A b a
  let B' := swapPiece B a b
  have heU := swap_disjoint_union hD ha hb
  have hAu := value_swap (u := u) ha hbA
  have hBv := value_swap (u := v) hb haB
  have hsA : a ∈ A' → False := by
    intro h
    have hn : b ≠ a := fun he => haB (he ▸ hb)
    simp [A',swapPiece,hn.symm] at h
  have hsB : b ∈ B' → False := by
    intro h
    have hn : a ≠ b := fun he => hbA (he ▸ ha)
    simp [B',swapPiece,hn.symm] at h
  have hA' : b ∈ A' := mem_insert_self _ _
  have hB' : a ∈ B' := mem_insert_self _ _
  have hAst : swapPiece A' a b = A := swap_back ha hbA
  have hBst : swapPiece B' b a = B := swap_back hb haB
  have hW : W (A',B') := by
    refine ⟨heU.1.trans hU,heU.2,(swap_card ha hbA).trans hCard,hu.trans (by linarith),hv.trans (by linarith),fun k => ?_⟩
    have hP' := trim_swap_mono k ha hbA hab
    have hQ' := trim_swap_mono k hb haB hba
    have hPback := trim_swap_mono k hA' hsA hba
    have hQback := trim_swap_mono k hB' hsB hab
    rw [hAst] at hPback
    rw [hBst] at hQback
    exact ⟨(hk k).1.trans hP', hQback.trans (hk k).2.1,
      (hk k).2.2.1.trans hQ', hPback.trans (hk k).2.2.2⟩
  have hh := hmax (A',B') (hm _ hW)
  change value u A' + value v B' ≤ value u A + value v B at hh
  rcases hs with hs | hs <;> linarith

end Construction
end


-- FourState
section
namespace Construction

open Finset

variable {m : Nat}

def StageB (v : Fin 4 → Fin m → ℝ) (t : ℝ) (A B C D : Finset (Fin m)) (i j : Fin 4) : Prop :=
  i ≠ 0 ∧ j ≠ 0 ∧ i ≠ j ∧
    PartitionOn ![A,B,C,D] univ ∧ value (v 0) A = t ∧ t < value (v 0) B ∧
    Supports 1 (v 0) ![A,B,C,D] 0 ∧ Supports 1 (v 0) ![A,B,C,D] 1 ∧
    Supports 1 (v i) ![A,B,C,D] 2 ∧ Supports 1 (v j) ![A,B,C,D] 3

private theorem complete_two_at_max {v : Fin 4 → Fin m → ℝ} (hn : ∀ i g, 0 ≤ v i g)
    {t : ℝ}
    {A B C D : Finset (Fin m)} (hd : QuadDisjoint A B C D)
    {i j : Fin 4} (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j)
    (ha : value (v 0) A = t) (hb : t < value (v 0) B)
    (hu : Supports 1 (v i) ![A,B,C,D] 2) (hv : Supports 1 (v j) ![A,B,C,D] 3) :
    (∃ B' C' D', StageB v t A B' C' D' i j) ∨
      ∃ X a, FourConfig v X (.one a) ∧ score4 v X (.one a) = t := by
  obtain ⟨B', C', D', hp, hB', hTrimB', hC', hD', _, _⟩ :=
    complete_two_supports hn hd (ha ▸ hb) hu hv
  have hBt : t < value (v 0) B' := ha ▸ hB'
  by_cases hC : trim 1 (v 0) C' ≤ t
  · by_cases hD : trim 1 (v 0) D' ≤ t
    · left
      refine ⟨B',C',D',hi,hj,hij,hp,ha,hBt,?_,?_,hC',hD'⟩
      · exact supports_four.mpr ⟨trim_le_full (hn 0) A, ha.symm ▸ hTrimB',
          ha.symm ▸ hC, ha.symm ▸ hD⟩
      · exact supports_four.mpr ⟨(trim_le_full (hn 0) A).trans (ha.trans_le hBt.le),
          trim_le_full (hn 0) B',hC.trans hBt.le,hD.trans hBt.le⟩
    · right
      have hBig : t < value (v 0) D' := (lt_of_not_ge hD).trans_le (trim_le_full (hn 0) _)
      have hD'': QuadDisjoint A B' D' C' := quad_disjoint
        (hp.2.2 0 1 (by decide)) (hp.2.2 0 3 (by decide)) (hp.2.2 0 2 (by decide))
        (hp.2.2 1 3 (by decide)) (hp.2.2 1 2 (by decide)) (hp.2.2 3 2 (by decide))
      have hS : Supports 1 (v i) ![A,B',D',C'] 3 :=
        supports_four.mpr ⟨hC' 0,hC' 1,hC' 3,hC' 2⟩
      refine ⟨![A,B',D',C'],i,⟨hD'',hi,hS⟩,?_⟩
      change min (value (v 0) A) (min (value (v 0) B') (value (v 0) D')) = t
      rw [ha, min_eq_left (le_min hBt.le hBig.le)]
  · right
    have hBig : t < value (v 0) C' := (lt_of_not_ge hC).trans_le (trim_le_full (hn 0) _)
    refine ⟨![A,B',C',D'],j,⟨hp.2.2,hj,hD'⟩,?_⟩
    change min (value (v 0) A) (min (value (v 0) B') (value (v 0) C')) = t
    rw [ha, min_eq_left (le_min hBt.le hBig.le)]

private theorem max_undesig_support {v : Fin 4 → Fin m → ℝ}
    (hn : ∀ i g, 0 ≤ v i g) (hv : ∀ g, 0 < v 0 g) {t : ℝ}
    (ht : maximal_bound v t) {A B C D : Finset (Fin m)} {j : Fin 4} (_hj : j ≠ 0)
    (hd : QuadDisjoint A B C D) (ha : value (v 0) A = t)
    (hb : t < value (v 0) B) (hc : t < value (v 0) C)
    (hD : Supports 1 (v j) ![A,B,C,D] 3) :
    ∃ B' C' D', PartitionOn ![A,B',C',D'] univ ∧
      t < value (v 0) B' ∧ t < value (v 0) C' ∧
      (∀ r : Fin 4, r ≠ 3 → Supports 1 (v 0) ![A,B',C',D'] r) ∧
      Supports 1 (v j) ![A,B',C',D'] 3 := by
  obtain ⟨B',hsB,hB',hminB⟩ := minimal_above (v 0) B hb
  obtain ⟨C',hsC,hC',hminC⟩ := minimal_above (v 0) C hc
  let used := A ∪ B' ∪ C'
  let D' := univ \ used
  have hab : Disjoint A B' := (show Disjoint A B from hd 0 1 (by decide)).mono_right hsB
  have hac : Disjoint A C' := (show Disjoint A C from hd 0 2 (by decide)).mono_right hsC
  have hbc : Disjoint B' C' := (show Disjoint B C from hd 1 2 (by decide)).mono hsB hsC
  have had : Disjoint A D' :=
    disjoint_sdiff.mono_left (subset_union_left.trans subset_union_left)
  have hbd : Disjoint B' D' :=
    disjoint_sdiff.mono_left (subset_union_right.trans subset_union_left)
  have hcd : Disjoint C' D' := disjoint_sdiff.mono_left subset_union_right
  have hDsub : D ⊆ D' := by
    intro g hg
    refine mem_sdiff.mpr ⟨mem_univ _, fun hf => ?_⟩
    dsimp [used] at hf
    rcases mem_union.mp hf with hh | hc
    · rcases mem_union.mp hh with hh | hb
      · exact disjoint_left.mp (hd 0 3 (by decide)) hh hg
      · exact disjoint_left.mp (hd 1 3 (by decide)) (hsB hb) hg
    · exact disjoint_left.mp (hd 2 3 (by decide)) (hsC hc) hg
  have hDsupport : Supports 1 (v j) ![A,B',C',D'] 3 := by
    have hf := value_mono (hn j) hDsub
    exact supports_four.mpr ⟨(hD 0).trans hf,(trim_mono hsB).trans ((hD 1).trans hf),
      (trim_mono hsC).trans ((hD 2).trans hf),trim_le_full (hn j) _⟩
  have ht0 : 0 ≤ t := ha ▸ value_nonneg (hn 0) A
  have hTrimB : trim 1 (v 0) B' ≤ t := trim_one_le (hn 0) ht0 hminB
  have hTrimC : trim 1 (v 0) C' ≤ t := trim_one_le (hn 0) ht0 hminC
  have hTrimD : trim 1 (v 0) D' ≤ t := by
    by_contra! he
    obtain ⟨g,hg,hr⟩ := above_trim_one (hn 0) ht0 he
    have hgn : g ∉ A := fun h => disjoint_left.mp had h hg
    have hgb : g ∉ B' := fun h => disjoint_left.mp hbd h hg
    have hgc : g ∉ C' := fun h => disjoint_left.mp hcd h hg
    have hdis₁ : Disjoint (insert g A) B' := disjoint_insert_left.mpr ⟨hgb,hab⟩
    have hdis₂ : Disjoint (insert g A) C' := disjoint_insert_left.mpr ⟨hgc,hac⟩
    have hdis₃ := disjoint_insert_erase (g := g) had
    have hVal : value (v 0) (insert g A) = v 0 g + value (v 0) A := sum_insert hgn
    exact forbid_four_none ht (quad_disjoint hdis₁ hdis₂ hdis₃ hbc
      (hbd.mono_right (erase_subset g D')) (hcd.mono_right (erase_subset g D')))
      (by have hp := hv g; linarith) hB' hC' hr
  have hU : (A ∪ B') ∪ (C' ∪ D') = univ := by
    rw [← union_assoc]
    exact union_sdiff_of_subset (subset_univ used)
  refine ⟨B',C',D',quad_partition (quad_disjoint hab hac had hbc hbd hcd) hU,hB',hC',
    ?_,hDsupport⟩
  intro r _ h
  have hA' : trim 1 (v 0) A ≤ t := ha ▸ trim_le_full (hn 0) A
  have hT : trim 1 (v 0) (![A,B',C',D'] h) ≤ t := by
    fin_cases h
    · exact hA'
    · exact hTrimB
    · exact hTrimC
    · exact hTrimD
  apply hT.trans
  fin_cases r
  · exact ha.ge
  · exact hB'.le
  · exact hC'.le
  · contradiction

end Construction
end


-- FourMatch
section
namespace Construction

open Finset
open scoped Classical

variable {m : Nat}

private theorem available {n k : Nat} {v : Fin n → Fin m → ℝ}
    (hv : ∀ i g, 0 ≤ v i g) (B : Fin n → Finset (Fin m)) (i : Fin n) (hn : 0 < n) :
    ∃ r, Supports k (v i) B r := by
  obtain ⟨r, _, h⟩ := exists_max_image univ (fun j => trim k (v i) (B j))
    ⟨⟨0,hn⟩,mem_univ _⟩
  exact ⟨r,best_support k (v i) B r (hv i) (fun j => h j (mem_univ _))⟩

theorem support_weaken {n : Nat} {u : Fin m → ℝ} {B : Fin n → Finset (Fin m)}
    {i : Fin n} (hs : Supports 1 u B i) : Supports 2 u B i :=
  fun j => (trim_delete_antitone (by decide : 1 ≤ 2)).trans (hs j)

theorem match_two_choices {v : Fin 4 → Fin m → ℝ} (hn : ∀ i g, 0 ≤ v i g)
    {A B C D : Finset (Fin m)} {i j : Fin 4}
    (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j)
    (hpart : PartitionOn ![A,B,C,D] univ)
    (ha : Supports 2 (v 0) ![A,B,C,D] 0) (hb : Supports 2 (v 0) ![A,B,C,D] 1)
    (hc : Supports 2 (v i) ![A,B,C,D] 2) (hd : Supports 2 (v j) ![A,B,C,D] 3)
    (hvI : 2 ≤ (univ.filter (fun r => Supports 2 (v i) ![A,B,C,D] r)).card)
    (hvJ : 2 ≤ (univ.filter (fun r => Supports 2 (v j) ![A,B,C,D] r)).card)
    (hx : Supports 2 (v i) ![A,B,C,D] 0 ∨ Supports 2 (v i) ![A,B,C,D] 1 ∨
      Supports 2 (v j) ![A,B,C,D] 0 ∨ Supports 2 (v j) ![A,B,C,D] 1) :
    ∃ P : Fin m → Fin 4, IsEFkX 2 v P := by
  obtain ⟨e⟩ : Nonempty {e : Equiv.Perm (Fin 4) // e 0 = 0 ∧ e 1 = i ∧ e 2 = j} := by
    have he : ∀ i j : Fin 4, i ≠ 0 → j ≠ 0 → i ≠ j →
        Nonempty {e : Equiv.Perm (Fin 4) // e 0 = 0 ∧ e 1 = i ∧ e 2 = j} := by
      exact fun i j hi hj hij => by
        let p := Equiv.swap i 1
        have h₁ : p i = 1 := Equiv.swap_apply_left _ _
        have h₀ : p 0 = 0 := Equiv.swap_apply_of_ne_of_ne (Ne.symm hi) (by decide)
        have h₂ : p j ≠ 1 := fun h => hij (p.injective (h₁.trans h.symm))
        have h₃ : p j ≠ 0 := fun h => hj (p.injective (h.trans h₀.symm))
        let q := Equiv.swap (p j) 2
        have hq0 : q 0 = 0 := Equiv.swap_apply_of_ne_of_ne h₃.symm (by decide)
        have hq1 : q 1 = 1 := Equiv.swap_apply_of_ne_of_ne h₂.symm (by decide)
        have hq2 : q (p j) = 2 := Equiv.swap_apply_left _ _
        let r := (p.trans q).symm
        refine ⟨⟨r, ?_, ?_, ?_⟩⟩
        · apply (p.trans q).injective
          simp only [r, Equiv.apply_symm_apply, Equiv.trans_apply, h₀, hq0]
        · apply (p.trans q).injective
          simp only [r, Equiv.apply_symm_apply, Equiv.trans_apply, h₁, hq1]
        · apply (p.trans q).injective
          simp only [r, Equiv.apply_symm_apply, Equiv.trans_apply, hq2]
    exact he i j hi hj hij
  let w : Fin 4 → Fin m → ℝ := fun r => v (e.val r)
  have hw (r g) : 0 ≤ w r g := hn _ g
  let N (r : Fin 4) := univ.filter (fun s => Supports 2 (w r) ![A,B,C,D] s)
  have hN (r s : Fin 4) : s ∈ N r ↔ Supports 2 (w r) ![A,B,C,D] s := by simp [N]
  have w0 : w 0 = v 0 := congrArg v e.property.1
  have w1 : w 1 = v i := congrArg v e.property.2.1
  have w2 : w 2 = v j := congrArg v e.property.2.2
  have h0a : 0 ∈ N 0 := (hN 0 0).mpr (w0.symm ▸ ha)
  have h0b : 1 ∈ N 0 := (hN 0 1).mpr (w0.symm ▸ hb)
  have h1 : 2 ∈ N 1 := (hN 1 2).mpr (w1.symm ▸ hc)
  have h2 : 3 ∈ N 2 := (hN 2 3).mpr (w2.symm ▸ hd)
  have h3 : (N 3).Nonempty := by
    obtain ⟨r,hr⟩ := available (k := 2) hw (![A,B,C,D]) 3 (by decide)
    exact ⟨r,(hN 3 r).mpr hr⟩
  have htt : 2 ≤ (N 1).card := by simpa only [N,w1] using hvI
  have htj : 2 ≤ (N 2).card := by simpa only [N,w2] using hvJ
  have hmore : 0 ∈ N 1 ∨ 1 ∈ N 1 ∨ 0 ∈ N 2 ∨ 1 ∈ N 2 := by simpa only [hN,w1,w2] using hx
  obtain ⟨P,hP⟩ := hall_alloc hw hpart (four_neighbors N h0a h0b h1 h2 htt htj h3 hmore)
  have hB' (r : Fin 4) : allocBundle (e.val ∘ P) (e.val r) = allocBundle P r := by
    ext g
    simp [allocBundle,e.val.injective.eq_iff]
  refine ⟨e.val ∘ P, (frozen_iff hn).mpr ?_⟩
  intro p q
  obtain ⟨p',rfl⟩ := e.val.surjective p
  obtain ⟨q',rfl⟩ := e.val.surjective q
  rw [hB',hB']
  exact (frozen_iff hw).mp hP p' q'

theorem stageB_match {v : Fin 4 → Fin m → ℝ} (hn : ∀ i g, 0 ≤ v i g)
    {t : ℝ} {A B C D : Finset (Fin m)} {i j : Fin 4}
    (hB : StageB v t A B C D i j)
    (hvI : 2 ≤ (univ.filter (fun r => Supports 2 (v i) ![A,B,C,D] r)).card)
    (hvJ : 2 ≤ (univ.filter (fun r => Supports 2 (v j) ![A,B,C,D] r)).card)
    (hx : Supports 2 (v i) ![A,B,C,D] 0 ∨ Supports 2 (v i) ![A,B,C,D] 1 ∨
      Supports 2 (v j) ![A,B,C,D] 0 ∨ Supports 2 (v j) ![A,B,C,D] 1) :
    ∃ P : Fin m → Fin 4, IsEFkX 2 v P := by
  obtain ⟨hi,hj,hij,hpart,_,_,ha,hb,hc,hd⟩ := hB
  exact match_two_choices hn hi hj hij hpart
    (support_weaken ha) (support_weaken hb) (support_weaken hc) (support_weaken hd) hvI hvJ hx

end Construction
end


-- FourOne
section
namespace Construction

open Finset

variable {m : Nat}

private theorem one_case_to_stage {v : Fin 4 → Fin m → ℝ} {t : ℝ}
    {A B C D : Finset (Fin m)} {i j : Fin 4} (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j)
    (hp : PartitionOn ![A,B,C,D] univ)
    (ha : value (v 0) A = t) (hb : t < value (v 0) B) (hc : t < value (v 0) C)
    (h0A : Supports 1 (v 0) ![A,B,C,D] 0)
    (h0B : Supports 1 (v 0) ![A,B,C,D] 1)
    (h0C : Supports 1 (v 0) ![A,B,C,D] 2)
    (hiB : Supports 1 (v i) ![A,B,C,D] 1 ∨ Supports 1 (v i) ![A,B,C,D] 2)
    (hjD : Supports 1 (v j) ![A,B,C,D] 3) :
    (∃ U V W, StageB v t A U V W i j) := by
  rcases hiB with hiB | hiC
  · have hpart : PartitionOn ![A,C,B,D] univ := by
      refine ⟨fun _ => subset_univ _, ?_, ?_⟩
      · intro g hg
        obtain ⟨p,hp'⟩ := hp.2.1 g hg
        fin_cases p
        · exact ⟨0,hp'⟩
        · exact ⟨2,hp'⟩
        · exact ⟨1,hp'⟩
        · exact ⟨3,hp'⟩
      · apply quad_disjoint
        · exact hp.2.2 0 2 (by decide)
        · exact hp.2.2 0 1 (by decide)
        · exact hp.2.2 0 3 (by decide)
        · exact hp.2.2 2 1 (by decide)
        · exact hp.2.2 2 3 (by decide)
        · exact hp.2.2 1 3 (by decide)
    exact ⟨C,B,D,hi,hj,hij,hpart,ha,hc,
      supports_four.mpr ⟨h0A 0,h0A 2,h0A 1,h0A 3⟩,
      supports_four.mpr ⟨h0C 0,h0C 2,h0C 1,h0C 3⟩,
      supports_four.mpr ⟨hiB 0,hiB 2,hiB 1,hiB 3⟩,
      supports_four.mpr ⟨hjD 0,hjD 2,hjD 1,hjD 3⟩⟩
  · exact ⟨B,C,D,hi,hj,hij,hp,ha,hb,h0A,h0B,hiC,hjD⟩

theorem support_min_excluded {v : Fin 4 → Fin m → ℝ} {t : ℝ} (ht : maximal_bound v t)
    {A B C D : Finset (Fin m)} {i j : Fin 4} (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j)
    (hd : QuadDisjoint A B C D) (hB : t < value (v 0) B) (hC : t < value (v 0) C)
    (hiA : Supports 1 (v i) ![A,B,C,D] 0) (hjD : Supports 1 (v j) ![A,B,C,D] 3) :
    False := by
  have hd' : QuadDisjoint B C A D := quad_disjoint
    (hd 1 2 (by decide)) (hd 1 0 (by decide)) (hd 1 3 (by decide))
    (hd 2 0 (by decide)) (hd 2 3 (by decide)) (hd 0 3 (by decide))
  exact forbid_four_two ht hd' hi hj hij
    (supports_four.mpr ⟨hiA 1,hiA 2,hiA 0,hiA 3⟩)
    (supports_four.mpr ⟨hjD 1,hjD 2,hjD 0,hjD 3⟩) hB hC

private theorem one_four_cut_obstruction {v : Fin 4 → Fin m → ℝ} (hn : ∀ i g, 0 ≤ v i g)
    (pos : ∀ g, 0 < v 0 g) {t : ℝ} (ht : maximal_bound v t)
    {A B C D : Finset (Fin m)} {i : Fin 4} (hi : i ≠ 0)
    (hd : QuadDisjoint A B C D) (hA : value (v 0) A = t)
    (hB : t < value (v 0) B) (hC : t < value (v 0) C)
    (hbest : ∀ r : Fin 4, trim 1 (v i) (![A,B,C,D] r) ≤ trim 1 (v i) D)
    {g : Fin m} (hg : g ∈ D) (hv : value (v i) (D.erase g) = trim 1 (v i) D) :
    value (v i) (D.erase g) < value (v i) (insert g A) := by
  by_contra! he
  have hab : Disjoint A B := hd 0 1 (by decide)
  have hac : Disjoint A C := hd 0 2 (by decide)
  have had : Disjoint A D := hd 0 3 (by decide)
  have hbc : Disjoint B C := hd 1 2 (by decide)
  have hbd : Disjoint B D := hd 1 3 (by decide)
  have hcd : Disjoint C D := hd 2 3 (by decide)
  have hgn : g ∉ A := fun h => disjoint_left.mp had h hg
  have hgb : g ∉ B := fun h => disjoint_left.mp hbd h hg
  have hgc : g ∉ C := fun h => disjoint_left.mp hcd h hg
  have hdis : QuadDisjoint (insert g A) B C (D.erase g) := quad_disjoint
    (disjoint_insert_left.mpr ⟨hgb,hab⟩) (disjoint_insert_left.mpr ⟨hgc,hac⟩)
    (disjoint_insert_erase had) hbc (hbd.mono_right (erase_subset g D))
    (hcd.mono_right (erase_subset g D))
  have hval : value (v 0) (insert g A) = v 0 g + value (v 0) A := sum_insert hgn
  have hsup : Supports 1 (v i) ![insert g A,B,C,D.erase g] 3 := supports_four.mpr
    ⟨(trim_le_full (hn i) _).trans he, hv.symm ▸ hbest 1,
      hv.symm ▸ hbest 2, trim_le_full (hn i) _⟩
  exact forbid_four_one ht hdis hi hsup (by linarith [pos g]) hB hC

theorem one_shared_excluded {v : Fin 4 → Fin m → ℝ} (pos : ∀ i g, 0 < v i g)
    {t : ℝ} (ht : maximal_bound v t)
    {A B C D : Finset (Fin m)} {i j : Fin 4} (hi : i ≠ 0) (hj : j ≠ 0) (hij : i ≠ j)
    (hd : QuadDisjoint A B C D)
    (hA : value (v 0) A = t) (hB : t < value (v 0) B) (hC : t < value (v 0) C)
    (hbestI : ∀ r : Fin 4, trim 1 (v i) (![A,B,C,D] r) ≤ trim 1 (v i) D)
    (hbestJ : ∀ r : Fin 4, trim 1 (v j) (![A,B,C,D] r) ≤ trim 1 (v j) D)
    (hnD : D.Nonempty) : False := by
  have hn (i g) : 0 ≤ v i g := (pos i g).le
  have hab : Disjoint A B := hd 0 1 (by decide)
  have hac : Disjoint A C := hd 0 2 (by decide)
  have had : Disjoint A D := hd 0 3 (by decide)
  have hbc : Disjoint B C := hd 1 2 (by decide)
  have hbd : Disjoint B D := hd 1 3 (by decide)
  have hcd : Disjoint C D := hd 2 3 (by decide)
  obtain ⟨a,ha,hva⟩ := min_item (v i) (hn i) hnD
  obtain ⟨b,hb,hvb⟩ := min_item (v j) (hn j) hnD
  have hpI := one_four_cut_obstruction hn (pos 0) ht hi hd hA hB hC hbestI ha hva
  have hpJ := one_four_cut_obstruction hn (pos 0) ht hj hd hA hB hC hbestJ hb hvb
  let pool := A ∪ D
  have hpart (g : Fin m) (_hg : g ∈ D) : pool \ (insert g A) = D.erase g := by
    ext x
    simp only [pool, mem_sdiff, mem_union, mem_insert, mem_erase]
    have h : x ∈ A → x ∉ D := fun he => disjoint_left.mp had he
    tauto
  have hsubs (g : Fin m) (hg : g ∈ D) : insert g A ⊆ pool :=
    insert_subset (mem_union_right _ hg) subset_union_left
  have hsplitJ : value (v j) (insert b A) + value (v j) (D.erase b) = value (v j) pool :=
    split_value (by rw [← hpart b hb, union_sdiff_of_subset (hsubs b hb)])
      (disjoint_insert_erase had)
  obtain ⟨P,Q,hU,hD,hM,hPI,hQJ⟩ := threshold_split pool (v i) (v j) (hn i) (hn j)
    (trim 1 (v i) D) (trim 1 (v j) D)
    ⟨insert a A,hsubs a ha,hva ▸ hpI.le,by rw [hpart a ha,hva]⟩ (by linarith)
  have hPoolB : Disjoint B pool := disjoint_union_right.mpr ⟨hab.symm,hbd⟩
  have hPoolC : Disjoint C pool := disjoint_union_right.mpr ⟨hac.symm,hcd⟩
  have hPS : P ⊆ pool := by rw [← hU]; exact subset_union_left
  have hQS : Q ⊆ pool := by rw [← hU]; exact subset_union_right
  have hnewD := quad_disjoint hbc (hPoolB.mono_right hPS) (hPoolB.mono_right hQS)
    (hPoolC.mono_right hPS) (hPoolC.mono_right hQS) hD
  have hSI : Supports 1 (v i) ![B,C,P,Q] 2 :=
    supports_four.mpr ⟨(hbestI 1).trans hPI,(hbestI 2).trans hPI,
      trim_le_full (hn i) _,hM.1⟩
  have hSJ : Supports 1 (v j) ![B,C,P,Q] 3 :=
    supports_four.mpr ⟨(hbestJ 1).trans hQJ,(hbestJ 2).trans hQJ,
      hM.2,trim_le_full (hn j) _⟩
  exact forbid_four_two ht hnewD hi hj hij hSI hSJ hB hC

end Construction
end


-- FourEntry
section
namespace Construction

open Finset

variable {m : Nat}

private theorem one_enters_stage {v : Fin 4 → Fin m → ℝ} (pos : ∀ i g, 0 < v i g)
    {t : ℝ} (ht : maximal_bound v t)
    {A B C D : Finset (Fin m)} {i : Fin 4} (hi : i ≠ 0)
    (hd : QuadDisjoint A B C D)
    (hA : value (v 0) A = t) (hB : t < value (v 0) B) (hC : t < value (v 0) C)
    (hS : Supports 1 (v i) ![A,B,C,D] 3) :
    (∃ P : Fin m → Fin 4, IsEFkX 2 v P) ∨
      ∃ (B' C' D' : Finset (Fin m)) (j k : Fin 4), StageB v t A B' C' D' j k := by
  have hn (i g) : 0 ≤ v i g := (pos i g).le
  obtain ⟨U,V,W,hp,hU,hV,h0,hW⟩ := max_undesig_support hn (pos 0) ht hi hd hA hB hC hS
  have twoOthers : ∃ j k : Fin 4, j ≠ 0 ∧ k ≠ 0 ∧ j ≠ k ∧ j ≠ i ∧ k ≠ i := by
    have h : ∀ a : Fin 4, a ≠ 0 → ∃ j k : Fin 4,
        j ≠ 0 ∧ k ≠ 0 ∧ j ≠ k ∧ j ≠ a ∧ k ≠ a := by decide +kernel
    exact h i hi
  obtain ⟨j,k,hj,hk,hjk,hji,hki⟩ := twoOthers
  let X : Fin 4 → Finset (Fin m) := ![A,U,V,W]
  have best (r : Fin 4) : ∃ b : Fin 4, ∀ c, trim 1 (v r) (X c) ≤ trim 1 (v r) (X b) := by
    obtain ⟨b,_,hb⟩ := exists_max_image univ (fun c => trim 1 (v r) (X c)) univ_nonempty
    exact ⟨b,fun c => hb c (mem_univ _)⟩
  have finish (r : Fin 4) (hr : r ≠ 0) (hri : r ≠ i) {s : Fin 4}
      (hh : ∀ c, trim 1 (v r) (X c) ≤ trim 1 (v r) (X s))
      (hs : s ≠ 3) : ∃ (B' C' D' : Finset (Fin m)) (j k : Fin 4), StageB v t A B' C' D' j k := by
    have hR := best_support 1 (v r) X s (hn r) hh
    have h01 : Supports 1 (v 0) X 0 := h0 0 (by decide)
    have h02 : Supports 1 (v 0) X 1 := h0 1 (by decide)
    have h03 : Supports 1 (v 0) X 2 := h0 2 (by decide)
    fin_cases s
    · exact False.elim (support_min_excluded ht hr hi hri hp.2.2 hU hV hR hW)
    · obtain ⟨B',C',D',h⟩ :=
        one_case_to_stage hr hi hri hp hA hU hV h01 h02 h03 (Or.inl hR) hW
      exact ⟨B',C',D',r,i,h⟩
    · obtain ⟨B',C',D',h⟩ :=
        one_case_to_stage hr hi hri hp hA hU hV h01 h02 h03 (Or.inr hR) hW
      exact ⟨B',C',D',r,i,h⟩
    · exact False.elim (hs rfl)
  obtain ⟨s,hs⟩ := best j
  obtain ⟨r,hr⟩ := best k
  by_cases hst : s = 3
  · by_cases hrt : r = 3
    · subst s
      subst r
      by_cases hw : W.Nonempty
      · exact False.elim (one_shared_excluded pos ht hj hk hjk hp.2.2 hA hU hV hs hr hw)
      · have hW0 : W = ∅ := not_nonempty_iff_eq_empty.mp hw
        have hts : trim 1 (v j) W = 0 := trim_small (by simp [hW0])
        have hsmall (b : Fin 4) : (X b).card ≤ 1 := by
          by_contra! he
          obtain ⟨g,hg⟩ := card_pos.mp (show 0 < (X b).card by omega)
          have hle := value_le_trim (k := 1) (u := v j) (singleton_subset_iff.mpr hg)
            (by simp; omega)
          have hh := hle.trans (hs b)
          rw [show X 3 = W by rfl,hts] at hh
          have hg' : value (v j) ({g} : Finset (Fin m)) = v j g := by simp [value]
          exact (not_le.mpr (pos j g)) (hg' ▸ hh)
        obtain ⟨P,hP⟩ := partition_to_alloc hp
        refine Or.inl ⟨P,(frozen_iff hn).mpr (fun u v' => ?_)⟩
        rw [hP,hP,trim_small (by change (X v').card ≤ 2; exact (hsmall v').trans (by decide))]
        exact value_nonneg (hn u) _
    · exact Or.inr (finish k hk hki hr hrt)
  · exact Or.inr (finish j hj hji hs hst)

end Construction
end


-- FourStart
section
namespace Construction

open Finset

variable {m : Nat}

theorem quadruple_eta (X : Fin 4 → Finset (Fin m)) :
    (![X 0,X 1,X 2,X 3] : Fin 4 → _) = X := by
  funext i
  fin_cases i <;> rfl

theorem reindex_disjoint {X : Fin 4 → Finset (Fin m)}
    (h : ∀ i j, i ≠ j → Disjoint (X i) (X j)) (e : Equiv.Perm (Fin 4)) :
    ∀ i j, i ≠ j → Disjoint ((X ∘ e) i) ((X ∘ e) j) :=
  fun i j hn => h (e i) (e j) (fun he => hn (e.injective he))

theorem support_reindex {u : Fin m → ℝ} {X : Fin 4 → Finset (Fin m)}
    {r : Fin 4} (e : Equiv.Perm (Fin 4)) (h : Supports 1 u X (e r)) :
    Supports 1 u (X ∘ e) r :=
  fun j => h (e j)

private theorem one_ready {v : Fin 4 → Fin m → ℝ} {t : ℝ}
    (pos : ∀ i g, 0 < v i g) (inj : Function.Injective (value (v 0)))
    (ht : maximal_bound v t) (ht0 : 0 < t)
    (X : Fin 4 → Finset (Fin m)) (i : Fin 4)
    (hx : FourConfig v X (.one i)) (hs : score4 v X (.one i) = t) :
    (∃ P : Fin m → Fin 4, IsEFkX 2 v P) ∨
      ∃ (A B C D : Finset (Fin m)) (j k : Fin 4), StageB v t A B C D j k := by
  have hge (r : Fin 4) (hr : r ≠ 3) : t ≤ value (v 0) (X r) := by
    rw [← hs]
    fin_cases r
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
    · exact (hr rfl).elim
  have hExists : ∃ r : Fin 4, r ≠ 3 ∧ value (v 0) (X r) = t := by
    change min (value (v 0) (X 0)) (min (value (v 0) (X 1)) (value (v 0) (X 2))) = t at hs
    rcases le_total (value (v 0) (X 0)) (min (value (v 0) (X 1)) (value (v 0) (X 2))) with h | h
    · exact ⟨0,by decide,(min_eq_left h).symm.trans hs⟩
    · rw [min_eq_right h] at hs
      rcases le_total (value (v 0) (X 1)) (value (v 0) (X 2)) with h' | h'
      · exact ⟨1,by decide,(min_eq_left h').symm.trans hs⟩
      · exact ⟨2,by decide,(min_eq_right h').symm.trans hs⟩
  obtain ⟨r,hr,he⟩ := hExists
  let e := Equiv.swap 0 r
  have he0 : e 0 = r := Equiv.swap_apply_left _ _
  have he3 : e 3 = 3 := Equiv.swap_apply_of_ne_of_ne (by decide) hr.symm
  let Y := X ∘ e
  have hd : ∀ i j, i ≠ j → Disjoint (Y i) (Y j) := reindex_disjoint hx.1 e
  have hi : i ≠ 0 := hx.2.1
  have hY : Supports 1 (v i) Y 3 := support_reindex e (he3.symm ▸ hx.2.2)
  have hA : value (v 0) (Y 0) = t := by simp [Y,he0,he]
  have hlt (q : Fin 4) (hq : q ≠ 0) (hq3 : q ≠ 3) : t < value (v 0) (Y q) := by
    have hn3 : e q ≠ 3 := fun h => hq3 (e.injective (h.trans he3.symm))
    refine lt_of_le_of_ne (hge (e q) hn3) (?_ : t ≠ value (v 0) (Y q))
    intro hval
    have eq : Y 0 = Y q := inj (hA.trans hval)
    have hE : Y 0 = ∅ := by simpa [← eq] using hd 0 q hq.symm
    have hz : value (v 0) (Y 0) = 0 := by simp [hE,value]
    linarith
  rw [← quadruple_eta Y] at hY hd
  obtain h | ⟨B,C,D,j,k,h⟩ := one_enters_stage pos ht hi hd hA
    (hlt 1 (by decide) (by decide)) (hlt 2 (by decide) (by decide)) hY
  · exact Or.inl h
  · exact Or.inr ⟨Y 0,B,C,D,j,k,h⟩

private theorem two_ready {v : Fin 4 → Fin m → ℝ} {t : ℝ}
    (pos : ∀ i g, 0 < v i g) (inj : Function.Injective (value (v 0)))
    (ht : maximal_bound v t) (ht0 : 0 < t)
    (X : Fin 4 → Finset (Fin m)) (i j : Fin 4)
    (hx : FourConfig v X (.two i j)) (hs : score4 v X (.two i j) = t) :
    (∃ P : Fin m → Fin 4, IsEFkX 2 v P) ∨
      ∃ (A B C D : Finset (Fin m)) (j k : Fin 4), StageB v t A B C D j k := by
  have hn (i g) : 0 ≤ v i g := (pos i g).le
  have hne : value (v 0) (X 0) ≠ value (v 0) (X 1) := by
    intro he
    have hE : X 0 = X 1 := inj he
    have hD : Disjoint (X 0) (X 1) := hx.1 0 1 (by decide)
    have hz : X 0 = ∅ := by simpa [← hE] using hD
    change min (value (v 0) (X 0)) (value (v 0) (X 1)) = t at hs
    rw [← hE,hz] at hs
    have hu : t = 0 := by simpa [value] using hs.symm
    linarith
  obtain ⟨hd,hi,hj,hij,hC,hD⟩ := hx
  change min (value (v 0) (X 0)) (value (v 0) (X 1)) = t at hs
  rw [← quadruple_eta X] at hd hC hD
  rcases lt_or_gt_of_ne hne with hh | hh
  · have ha := (min_eq_left hh.le).symm.trans hs
    obtain ⟨B,C,D,h⟩ | ⟨Z,r,hZ,h⟩ :=
      complete_two_at_max hn hd hi hj hij ha (ha ▸ hh) hC hD
    · exact Or.inr ⟨X 0,B,C,D,i,j,h⟩
    · exact one_ready pos inj ht ht0 Z r hZ h
  · have hb := (min_eq_right hh.le).symm.trans hs
    have hd' : QuadDisjoint (X 1) (X 0) (X 2) (X 3) := quad_disjoint
      (hd 1 0 (by decide)) (hd 1 2 (by decide)) (hd 1 3 (by decide))
      (hd 0 2 (by decide)) (hd 0 3 (by decide)) (hd 2 3 (by decide))
    have hC' : Supports 1 (v i) ![X 1,X 0,X 2,X 3] 2 :=
      supports_four.mpr ⟨hC 1,hC 0,hC 2,hC 3⟩
    have hD' : Supports 1 (v j) ![X 1,X 0,X 2,X 3] 3 :=
      supports_four.mpr ⟨hD 1,hD 0,hD 2,hD 3⟩
    obtain ⟨B,C,D,h⟩ | ⟨Z,r,hZ,h⟩ :=
      complete_two_at_max hn hd' hi hj hij hb (hb ▸ hh) hC' hD'
    · exact Or.inr ⟨X 1,B,C,D,i,j,h⟩
    · exact one_ready pos inj ht ht0 Z r hZ h

theorem first_stage {v : Fin 4 → Fin m → ℝ}
    (pos : ∀ i g, 0 < v i g) (inj : Function.Injective (value (v 0))) (hm : 4 ≤ m) :
    (∃ P : Fin m → Fin 4, IsEFkX 2 v P) ∨
      ∃ (t : ℝ) (A B C D : Finset (Fin m)) (i j : Fin 4), maximal_bound v t ∧ StageB v t A B C D i j := by
  obtain ⟨X,k,hX,hM⟩ := max_four v
  let t := score4 v X k
  have ht : maximal_bound v t := hM
  have ht0 := max_four_pos (pos 0) hm ht
  have state : (∃ P : Fin m → Fin 4, IsEFkX 2 v P) ∨
      ∃ (A B C D : Finset (Fin m)) (i j : Fin 4), StageB v t A B C D i j := by
    cases k with
    | one i => exact one_ready pos inj ht ht0 X i hX rfl
    | two i j => exact two_ready pos inj ht ht0 X i j hX rfl
    | none =>
      have hn (g) : 0 ≤ v 1 g := (pos 1 g).le
      obtain ⟨s,_,hS⟩ := exists_max_image univ (fun r => trim 1 (v 1) (X r)) univ_nonempty
      have hSup := best_support 1 (v 1) X s hn (fun j => hS j (mem_univ _))
      let e := Equiv.swap 3 s
      have he3 : e 3 = s := Equiv.swap_apply_left _ _
      let Y := X ∘ e
      have hd := reindex_disjoint hX.1 e
      have hY : FourConfig v Y (.one 1) := ⟨hd,by decide,support_reindex e (he3.symm ▸ hSup)⟩
      have hge (r : Fin 4) : t ≤ value (v 0) (X r) := by
        change score4 v X .none ≤ value (v 0) (X r)
        fin_cases r
        · exact min_le_left _ _
        · exact (min_le_right _ _).trans (min_le_left _ _)
        · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
        · exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
      have hEq : score4 v Y (.one 1) = t :=
        le_antisymm (ht _ _ hY) (le_min (hge (e 0)) (le_min (hge (e 1)) (hge (e 2))))
      exact one_ready pos inj ht ht0 Y 1 hY hEq
  rcases state with done | ⟨A,B,C,D,i,j,h⟩
  · exact Or.inl done
  · exact Or.inr ⟨t,A,B,C,D,i,j,ht,h⟩

end Construction
end

end D5.S3.Combinatorics.FairDivision.EnvyFreeUpToTwo
