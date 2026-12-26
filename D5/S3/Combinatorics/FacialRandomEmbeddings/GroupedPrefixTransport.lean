/- GID: D5/S3/Combinatorics/FacialRandomEmbeddings/GroupedPrefixTransport
   generality: I
   mirror-B: D5/B/S3/Combinatorics/FacialRandomEmbeddings/GroupedPrefixTransport
   mirror-E: none(waiver:grouped-prefix-size-transport)
   anchors: []
   utility: none
   digest: Exact cardinality transport from nested scalar allocation to the actual grouped mask decoder. -/
import D5.S3.Combinatorics.FacialRandomEmbeddings.GroupedMaskGuessing
import D5.S3.Combinatorics.FacialRandomEmbeddings.NestedPrefixAllocation
import D5.S3.Combinatorics.FacialRandomEmbeddings.MarkObservationInverse
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

open scoped BigOperators
namespace D5.S3.Combinatorics.FacialRandomEmbeddings.GroupedPrefixTransport
open D5.S3.Combinatorics.FacialRandomEmbeddings.MarkObservationRank
open D5.S3.Combinatorics.FacialRandomEmbeddings.GroupedMarkUnion
open D5.S3.Combinatorics.FacialRandomEmbeddings.GroupedMaskGuessing
open D5.S3.Combinatorics.FacialRandomEmbeddings.NestedPrefixAllocation
open D5.S3.Combinatorics.FacialRandomEmbeddings.MarkObservationInverse (totalCoeff_pos_mono)
noncomputable section

variable {m δ : ℕ} {R : Finset (Fin (m+2))}

/-- The actual free positional carrier (the cap pins are excluded). -/
def freePositions (R : Finset (Fin (m+2))) : Finset (Fin (m+2)) :=
  Finset.univ \ R

private theorem disjoint_iff_free (U : Finset (Fin (m+2))) :
    Disjoint R U ↔ U⊆freePositions R := by
  rw [Finset.disjoint_left]
  unfold freePositions
  constructor
  · intro h i hi
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ i,fun hR=>h hR hi⟩
  · intro h i hiR hiU
    exact (Finset.mem_sdiff.mp (h hiU)).2 hiR

private theorem col_free (S : Cols R δ) : S.val⊆freePositions R :=
  (disjoint_iff_free S.val).mp S.property.1

/-- Actual coefficient power as a size function, including the zero
value at impossible sizes for a positive group length. -/
def sizeTrueWeight (δ r s : ℕ) : ℚ :=
  ((totalCoeff s δ:ℚ)/(14:ℚ)^s)^r

def sizeSupersets (U : Finset (Fin (m+2))) (s : ℕ) : Finset (Cols R δ) :=
  Finset.univ.filter fun S=>U⊆S.val ∧ S.val.card=s

private theorem actual_sizeSupersets_card (U : Finset (Fin (m+2))) (s : ℕ)
    (hU : U⊆freePositions R) (hu : U.card≤s) (hs : 0<totalCoeff s δ) :
    (sizeSupersets (R:=R) (δ:=δ) U s).card=
      ((freePositions R).card-U.card).choose (s-U.card) := by
  classical
  let F := freePositions R
  have hc : (sizeSupersets (R:=R) (δ:=δ) U s).card=
      ((F.powersetCard s).filter fun T=>U⊆T).card := by
    apply Finset.card_bij (fun S _=>S.val)
    · intro S hS
      have hh:=(Finset.mem_filter.mp hS).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨col_free S,hh.2⟩,hh.1⟩
    · intro S _ T _ he
      exact Subtype.ext he
    · intro T hT
      have h:=Finset.mem_filter.mp hT
      have hh:=Finset.mem_powersetCard.mp h.1
      let S : Cols R δ:=⟨T,(disjoint_iff_free T).mpr hh.1,hh.2.symm ▸ hs⟩
      exact ⟨S,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h.2,hh.2⟩,rfl⟩
  rw [hc,Finset.card_filter_powersetCard_subset U F s hU hu]

private theorem sizeSupersets_empty_of_infeasible (U : Finset (Fin (m+2))) (s : ℕ)
    (hs : totalCoeff s δ=0) : sizeSupersets (R:=R) (δ:=δ) U s=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro S hS
  have h:=(Finset.mem_filter.mp hS).2.2
  have hh:=S.property.2
  rw [h,hs] at hh
  omega

private theorem sizeSupersets_empty_of_small (U : Finset (Fin (m+2))) (s : ℕ)
    (hs : s<U.card) : sizeSupersets (R:=R) (δ:=δ) U s=∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro S hS
  have h:=(Finset.mem_filter.mp hS).2
  have hh:=Finset.card_le_card h.1
  omega

/-- Physical route denominator: all ordered incidences from a free
size-u subset to a free size-s superset. The protected Mathlib
binomial count gives an alternative orientation at the target. -/
private def pairDenom (N u s : ℕ) : ℚ :=
  (N.choose u:ℚ)*((N-u).choose (s-u):ℚ)

private theorem pairDenom_target (N u s : ℕ) (hu : u≤s) :
    pairDenom N u s=(N.choose s:ℚ)*(s.choose u:ℚ) := by
  unfold pairDenom
  exact_mod_cast (Nat.choose_mul (n:=N) hu).symm

private theorem pairDenom_pos (N u s : ℕ) (hu : u≤s) (hs : s≤N) :
    0<pairDenom N u s := by
  rw [pairDenom_target N u s hu]
  exact mul_pos (by exact_mod_cast Nat.choose_pos hs) (by exact_mod_cast Nat.choose_pos hu)

/-- Lift a scalar size allocation into the actual pair carrier. Every
compatible ordered subset/superset pair of the same sizes receives
the same share. -/
def sizeAllocation (b : ℕ→ℕ→ℚ) : GuessDecoder R δ :=
  fun U S=>if U⊆S.val then
    b U.card S.val.card/pairDenom (freePositions R).card U.card S.val.card else 0

private theorem size_allocation_nonneg (b : ℕ→ℕ→ℚ)
    (hb : ∀ u≤(freePositions R).card,∀ s≤(freePositions R).card,0≤b u s) :
    ∀ U S,0≤sizeAllocation (R:=R) (δ:=δ) b U S := by
  intro U S
  unfold sizeAllocation
  by_cases h : U⊆S.val
  · rw [if_pos h]
    have h1:=Finset.card_le_card h
    have h2:=Finset.card_le_card (col_free S)
    exact div_nonneg (hb _ (h1.trans h2) _ h2)
      (pairDenom_pos _ _ _ h1 h2).le
  · simp [h]

private theorem size_allocation_row_fibre (b : ℕ→ℕ→ℚ)
    (hsmall : ∀ u≤(freePositions R).card,∀ s<u,b u s=0)
    (hzero : ∀ u≤(freePositions R).card,∀ s≤(freePositions R).card,
      totalCoeff s δ=0 → b u s=0)
    (U : Finset (Fin (m+2))) (hU : U⊆freePositions R)
    (s : ℕ) (hs : s≤(freePositions R).card) :
    ∑ S∈Finset.univ.filter (fun S : Cols R δ=>S.val.card=s),
      sizeAllocation (R:=R) (δ:=δ) b U S =
        b U.card s/((freePositions R).card.choose U.card:ℚ) := by
  classical
  let N := (freePositions R).card
  have hu : U.card≤N := Finset.card_le_card hU
  calc
    _ = ∑ S∈sizeSupersets (R:=R) (δ:=δ) U s,
        b U.card s/pairDenom N U.card s := by
      unfold sizeSupersets
      simp only [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro S _
      by_cases hcard : S.val.card=s <;> by_cases hsub : U⊆S.val <;>
        simp [hcard,hsub,sizeAllocation,N]
    _ = _ := by
      by_cases hsu : U.card≤s
      · by_cases hZ : totalCoeff s δ=0
        · rw [sizeSupersets_empty_of_infeasible U s hZ,hzero _ hu _ hs hZ]
          simp
        · have hZpos : 0<totalCoeff s δ := Nat.pos_of_ne_zero hZ
          rw [Finset.sum_const,nsmul_eq_mul,actual_sizeSupersets_card U s hU hsu hZpos]
          have h1 : (N.choose U.card:ℚ)≠0 := by exact_mod_cast (Nat.choose_pos hu).ne'
          have h2 : ((N-U.card).choose (s-U.card):ℚ)≠0 := by
            exact_mod_cast (Nat.choose_pos (by omega : s-U.card≤N-U.card)).ne'
          change ((N-U.card).choose (s-U.card):ℚ)*
            (b U.card s/pairDenom N U.card s)=b U.card s/(N.choose U.card:ℚ)
          unfold pairDenom
          field_simp [h1,h2] <;> ring
      · rw [sizeSupersets_empty_of_small U s (by omega),hsmall _ hu _ (by omega)]
        simp

private theorem size_allocation_row (b : ℕ→ℕ→ℚ) (w : ℕ→ℚ) (r : ℕ)
    (hw : ∀ U : Finset (Fin (m+2)),unionWeight (R:=R) (δ:=δ) r U=
      if U⊆freePositions R then w U.card else 0)
    (hsmall : ∀ u≤(freePositions R).card,∀ s<u,b u s=0)
    (hzero : ∀ u≤(freePositions R).card,∀ s≤(freePositions R).card,
      totalCoeff s δ=0 → b u s=0)
    (hrow : ∀ u≤(freePositions R).card,
      (∑ s∈Finset.range ((freePositions R).card+1),b u s)=
        ((freePositions R).card.choose u:ℚ)*w u)
    (U : Finset (Fin (m+2))) :
    ∑ S : Cols R δ,sizeAllocation (R:=R) (δ:=δ) b U S=
      unionWeight (R:=R) (δ:=δ) r U := by
  classical
  let N := (freePositions R).card
  by_cases hU : U⊆freePositions R
  · have hu : U.card≤N := Finset.card_le_card hU
    have hmap : ∀ S : Cols R δ,S∈Finset.univ →
        S.val.card∈Finset.range (N+1) := by
      intro S _
      exact Finset.mem_range.mpr (by have hh := Finset.card_le_card (col_free S); omega)
    rw [←Finset.sum_fiberwise_of_maps_to hmap]
    calc
      _ = ∑ s∈Finset.range (N+1),b U.card s/(N.choose U.card:ℚ) := by
        apply Finset.sum_congr rfl
        intro s hs
        exact size_allocation_row_fibre b hsmall hzero U hU s (by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hs)
      _ = _ := by
        rw [←Finset.sum_div,hrow _ hu,hw,if_pos hU]
        have h := (Nat.choose_pos hu).ne'
        have hn : (N.choose U.card:ℚ)≠0 := by exact_mod_cast h
        field_simp [hn]
        change (N.choose U.card:ℚ)*w U.card = w U.card*(N.choose U.card:ℚ)
        ring
  · rw [hw,if_neg hU]
    apply Finset.sum_eq_zero
    intro S _
    have hn : ¬U⊆S.val := fun h=>hU (h.trans (col_free S))
    simp [sizeAllocation,hn]

private theorem size_allocation_col (b : ℕ→ℕ→ℚ)
    (hsmall : ∀ u≤(freePositions R).card,∀ s<u,b u s=0)
    (S : Cols R δ) :
    (∑ U : Finset (Fin (m+2)),sizeAllocation (R:=R) (δ:=δ) b U S)=
      (∑ u∈Finset.range ((freePositions R).card+1),b u S.val.card)/
        ((freePositions R).card.choose S.val.card:ℚ) := by
  classical
  let N := (freePositions R).card
  let s := S.val.card
  have hs : s≤N := Finset.card_le_card (col_free S)
  have hmap : ∀ U∈S.val.powerset,U.card∈Finset.range (N+1) := by
    intro U hU
    have h := Finset.card_le_card (Finset.mem_powerset.mp hU)
    exact Finset.mem_range.mpr (by omega)
  have hrestrict :
      (∑ U∈S.val.powerset,sizeAllocation (R:=R) (δ:=δ) b U S)=
        ∑ U : Finset (Fin (m+2)),sizeAllocation (R:=R) (δ:=δ) b U S := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro U _ hU
    have hn : ¬U⊆S.val := fun h=>hU (Finset.mem_powerset.mpr h)
    simp [sizeAllocation,hn]
  rw [←hrestrict,←Finset.sum_fiberwise_of_maps_to hmap,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro u hu
  have huu : u≤N := by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hu
  have hcard : S.val.powerset.filter (fun U=>U.card=u)=S.val.powersetCard u := by
    rw [Finset.powersetCard_eq_filter]
  rw [hcard]
  by_cases hus : u≤s
  · calc
      _ = ∑ U∈S.val.powersetCard u,b u s/pairDenom N u s := by
        apply Finset.sum_congr rfl
        intro U hU
        have hh:=Finset.mem_powersetCard.mp hU
        simp [sizeAllocation,hh.1,hh.2,N,s]
      _ = _ := by
        rw [Finset.sum_const,nsmul_eq_mul,Finset.card_powersetCard,pairDenom_target N u s hus]
        have h1 : (N.choose s:ℚ)≠0 := by exact_mod_cast (Nat.choose_pos hs).ne'
        have h2 : (s.choose u:ℚ)≠0 := by exact_mod_cast (Nat.choose_pos hus).ne'
        change (s.choose u:ℚ)*(b u s/((N.choose s:ℚ)*(s.choose u:ℚ)))=
          b u s/(N.choose s:ℚ)
        field_simp [h1,h2] <;> ring
  · rw [Finset.powersetCard_eq_empty.mpr (by omega),hsmall _ huu _ (by omega)]
    simp

/-- Actual grouped decision sufficiency from the scalar prefix
inequalities, conditional only on the literal size-invariance identity
for physical union weights. The allocation is not an arbitrary
channel: its pair counts are the actual finite subset and superset
counts of the free positional carrier. -/
theorem actual_cardinal_prefix_guarantee (hR : 2≤R.card) (r : ℕ) (hr : 0<r)
    (hN : 0<totalCoeff (freePositions R).card δ) (w : ℕ→ℚ)
    (hw : ∀ U : Finset (Fin (m+2)),unionWeight (R:=R) (δ:=δ) r U=
      if U⊆freePositions R then w U.card else 0)
    (hwpos : ∀ u≤(freePositions R).card,0≤w u)
    (v : ℚ) (hv : 0≤v)
    (hprefix : ∀ k≤(freePositions R).card,
      (∑ s∈Finset.range (k+1),
        v*((freePositions R).card.choose s:ℚ)*sizeTrueWeight δ r s)≤
        ∑ u∈Finset.range (k+1),((freePositions R).card.choose u:ℚ)*w u) :
    ∃ d : GuessDecoder R δ,validDecoder d ∧ ∀ S : Cols R δ,v≤guessSuccess r d S := by
  let N := (freePositions R).card
  let A (u : ℕ) : ℚ := (N.choose u:ℚ)*w u
  let B (s : ℕ) : ℚ := v*(N.choose s:ℚ)*sizeTrueWeight δ r s
  have hA : ∀ u≤N,0≤A u := fun u hu=>mul_nonneg (by positivity) (hwpos u hu)
  have hB : ∀ s≤N,0≤B s := by
    intro s _
    unfold B sizeTrueWeight
    positivity
  obtain ⟨b,hb,hsmall,hrow,hcol,hcolExact⟩ :=
    nested_prefix_supply_suffices N A B hA hB hprefix
  have hzero : ∀ u≤N,∀ s≤N,totalCoeff s δ=0 → b u s=0 := by
    intro u hu s hs hZ
    have hlt : s<N := by
      by_contra! h
      have he : s=N := by omega
      rw [he] at hZ
      exact (Nat.ne_of_gt hN) hZ
    have hh := hcolExact s hlt
    have hBzero : B s=0 := by
      unfold B sizeTrueWeight
      simp [hZ,hr.ne']
    rw [hBzero] at hh
    have hbnd : b u s≤∑ i∈Finset.range (N+1),b i s :=
      Finset.single_le_sum (fun i hi=>hb i (by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hi) s hs)
        (Finset.mem_range.mpr (by omega))
    rw [hh] at hbnd
    exact le_antisymm hbnd (hb u hu s hs)
  let x := sizeAllocation (R:=R) (δ:=δ) b
  let S0 : Cols R δ := ⟨freePositions R,(disjoint_iff_free _).mpr Finset.Subset.rfl,hN⟩
  apply actual_union_allocation_guarantee hR r S0 x v
  · exact size_allocation_nonneg b hb
  · intro U S h
    simp [x,sizeAllocation,h]
  · exact size_allocation_row b w r hw hsmall hzero hrow
  · intro S
    have hs : S.val.card≤N := Finset.card_le_card (col_free S)
    have hh := hcol S.val.card hs
    change v*(trueWeight S)^r≤∑ U : Finset (Fin (m+2)),sizeAllocation (R:=R) (δ:=δ) b U S
    rw [size_allocation_col b hsmall]
    have hpos : (0:ℚ)<N.choose S.val.card := by exact_mod_cast Nat.choose_pos hs
    apply (le_div_iff₀ hpos).2
    unfold B sizeTrueWeight at hh
    change v*((totalCoeff S.val.card δ:ℚ)/(14:ℚ)^S.val.card)^r*(N.choose S.val.card:ℚ)≤_
    nlinarith only [hh]

private theorem union_invalid_zero (r : ℕ) (hr : 0<r)
    (U : Finset (Fin (m+2))) (hU : ¬(U⊆freePositions R ∧ 0<totalCoeff U.card δ)) :
    unionWeight (R:=R) (δ:=δ) r U=0 := by
  classical
  unfold unionWeight
  apply Finset.sum_eq_zero
  intro z hz
  have he : groupUnion z=U := (Finset.mem_filter.mp hz).2
  exfalso
  apply hU
  constructor
  · intro i hi
    rw [←he] at hi
    obtain ⟨j,_,hj⟩:=Finset.mem_biUnion.mp hi
    exact (disjoint_iff_free _).mp (z j).property.1 hj
  · let j : Fin r:=⟨0,hr⟩
    have hj : (z j).val⊆U := by
      rw [←he]
      intro i hi
      exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hi⟩
    exact totalCoeff_pos_mono _ _ δ (Finset.card_le_card hj)
      (rowColumn R δ (z j)).property.2

private theorem union_powerset_total (hR : 2≤R.card) (r : ℕ) (hr : 0<r)
    (U : Finset (Fin (m+2))) (hU : U⊆freePositions R) :
    (∑ T∈U.powerset,unionWeight (R:=R) (δ:=δ) r T)=sizeTrueWeight δ r U.card := by
  classical
  by_cases hZ : 0<totalCoeff U.card δ
  · let S : Cols R δ:=⟨U,(disjoint_iff_free U).mpr hU,hZ⟩
    have hv : (trueWeight S)^r≠0:=pow_ne_zero _ (trueWeight_pos S).ne'
    have hsum : (∑ T∈U.powerset,unionLaw r T S)=1 := by
      rw [←actual_grouped_union_column_sum hR r S]
      apply Finset.sum_subset (Finset.subset_univ _)
      intro T _ hT
      rw [actual_grouped_union_likelihood hR]
      have hn : ¬T⊆S.val := fun h=>hT (Finset.mem_powerset.mpr h)
      rw [if_neg hn]
    calc
      _ = ∑ T∈U.powerset,(trueWeight S)^r*unionLaw r T S := by
        apply Finset.sum_congr rfl
        intro T hT
        rw [actual_grouped_union_likelihood hR,if_pos (Finset.mem_powerset.mp hT)]
        field_simp [hv]
      _ = _ := by rw [←Finset.mul_sum,hsum,mul_one]; rfl
  · have hz : totalCoeff U.card δ=0 := Nat.eq_zero_of_not_pos hZ
    unfold sizeTrueWeight
    rw [hz]
    simp only [Nat.cast_zero,zero_div,zero_pow hr.ne']
    apply Finset.sum_eq_zero
    intro T hT
    apply union_invalid_zero r hr
    intro h
    exact hZ (totalCoeff_pos_mono _ _ δ (Finset.card_le_card (Finset.mem_powerset.mp hT)) h.2)

/-- The actual union weight of any free set of the indicated size.
For sizes beyond the finite free carrier the value is set to zero. -/
def cardinalUnionWeight (r s : ℕ) : ℚ :=
  if h : ∃ U : Finset (Fin (m+2)),U⊆freePositions R ∧ U.card=s then
    unionWeight (R:=R) (δ:=δ) r h.choose else 0

private theorem union_weight_nonneg (r : ℕ) (U : Finset (Fin (m+2))) :
    0≤unionWeight (R:=R) (δ:=δ) r U := by
  unfold unionWeight
  exact Finset.sum_nonneg (fun z _=>(historyWeight_pos z).le)

private theorem cardinalUnionWeight_nonneg (r s : ℕ) :
    0≤cardinalUnionWeight (R:=R) (δ:=δ) r s := by
  unfold cardinalUnionWeight
  split
  · exact union_weight_nonneg _ _
  · exact le_rfl

private theorem cardinalUnionWeight_eq (hR : 2≤R.card) (r : ℕ) (hr : 0<r) :
    ∀ n : ℕ,∀ U : Finset (Fin (m+2)),U⊆freePositions R → U.card=n →
      unionWeight (R:=R) (δ:=δ) r U=cardinalUnionWeight (R:=R) (δ:=δ) r n := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro U hU hn
    let W := unionWeight (R:=R) (δ:=δ) r
    let w := cardinalUnionWeight (R:=R) (δ:=δ) r
    have hN : ∃ V : Finset (Fin (m+2)),V⊆freePositions R ∧ V.card=n := ⟨U,hU,hn⟩
    let V := hN.choose
    have hV := hN.choose_spec
    have hw : w n=W V := by
      unfold w cardinalUnionWeight
      rw [dif_pos hN]
    have hformula (X : Finset (Fin (m+2))) (hX : X⊆freePositions R) (hx : X.card=n) :
        sizeTrueWeight δ r n =
          (∑ j∈Finset.range n,(n.choose j:ℚ)*w j)+W X := by
      have ht := union_powerset_total (δ:=δ) hR r hr X hX
      rw [hx] at ht
      have he : (∑ T∈X.powerset,W T)=
          ∑ T∈X.powerset,(if T.card<n then w T.card else W X) := by
        apply Finset.sum_congr rfl
        intro T hT
        have hsub:=Finset.mem_powerset.mp hT
        by_cases hlt : T.card<n
        · rw [if_pos hlt]
          exact ih T.card hlt T (hsub.trans hX) rfl
        · rw [if_neg hlt]
          have hcard : T.card=X.card := by
            have hh:=Finset.card_le_card hsub
            omega
          rw [Finset.eq_of_subset_of_card_le hsub hcard.ge]
      rw [he,Finset.sum_powerset_apply_card (fun j => if j<n then w j else W X),hx,Finset.sum_range_succ] at ht
      simp only [nsmul_eq_mul] at ht
      have hh : (∑ j∈Finset.range n,(n.choose j:ℚ)*
          (if j<n then w j else W X))=∑ j∈Finset.range n,(n.choose j:ℚ)*w j := by
        apply Finset.sum_congr rfl
        intro j hj
        rw [if_pos (Finset.mem_range.mp hj)]
      rw [hh,if_neg (lt_irrefl n),Nat.choose_self,Nat.cast_one,one_mul] at ht
      exact ht.symm
    rw [show cardinalUnionWeight (R:=R) (δ:=δ) r n=w n from rfl,hw]
    have h1 := hformula U hU hn
    have h2 := hformula V hV.1 hV.2
    change W U=W V
    linarith only [h1,h2]

private theorem actual_union_cardinality (hR : 2≤R.card) (r : ℕ) (hr : 0<r)
    (U : Finset (Fin (m+2))) :
    unionWeight (R:=R) (δ:=δ) r U=
      if U⊆freePositions R then cardinalUnionWeight (R:=R) (δ:=δ) r U.card else 0 := by
  by_cases hU : U⊆freePositions R
  · rw [if_pos hU]
    exact cardinalUnionWeight_eq hR r hr U.card U hU rfl
  · rw [if_neg hU]
    exact union_invalid_zero r hr U (fun h=>hU h.1)

/-- Unconditional physical version: actual cardinality symmetry follows
from the frozen grouped union column law and cardinal induction,
not an assumed site-label invariance. Thus the scalar nested prefix
inequalities imply a valid actual decoder. -/
theorem actual_grouped_prefix_guarantee (hR : 2≤R.card) (r : ℕ) (hr : 0<r)
    (hN : 0<totalCoeff (freePositions R).card δ)
    (v : ℚ) (hv : 0≤v)
    (hprefix : ∀ k≤(freePositions R).card,
      (∑ s∈Finset.range (k+1),
        v*((freePositions R).card.choose s:ℚ)*sizeTrueWeight δ r s)≤
        ∑ u∈Finset.range (k+1),((freePositions R).card.choose u:ℚ)*
          cardinalUnionWeight (R:=R) (δ:=δ) r u) :
    ∃ d : GuessDecoder R δ,validDecoder d ∧ ∀ S : Cols R δ,v≤guessSuccess r d S := by
  exact actual_cardinal_prefix_guarantee hR r hr hN _ (actual_union_cardinality hR r hr)
    (fun u _=>cardinalUnionWeight_nonneg r u) v hv hprefix

private theorem prefix_weight_size_sum (r : ℕ) (hr : 0<r) (k : ℕ) :
    familyWeight r (prefixMasks (R:=R) (δ:=δ) k)=
      ∑ s∈Finset.range (k+1),((freePositions R).card.choose s:ℚ)*sizeTrueWeight δ r s := by
  classical
  let P := prefixMasks (R:=R) (δ:=δ) k
  have hmap : ∀ S∈P,S.val.card∈Finset.range (k+1) := by
    intro S hS
    exact Finset.mem_range.mpr (by have hh := (Finset.mem_filter.mp hS).2; omega)
  unfold familyWeight
  change (∑ S∈P,(trueWeight S)^r)=_
  rw [←Finset.sum_fiberwise_of_maps_to hmap]
  apply Finset.sum_congr rfl
  intro s hs
  have he : P.filter (fun S=>S.val.card=s)=sizeSupersets (R:=R) (δ:=δ) ∅ s := by
    ext S
    have hh : s≤k := by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hs
    simp [P,prefixMasks,sizeSupersets] <;> omega
  rw [he]
  calc
    _ = ∑ S∈sizeSupersets (R:=R) (δ:=δ) ∅ s,sizeTrueWeight δ r s := by
      apply Finset.sum_congr rfl
      intro S hS
      have hh:=(Finset.mem_filter.mp hS).2.2
      unfold trueWeight sizeTrueWeight
      rw [hh]
    _ = _ := by
      by_cases hZ : totalCoeff s δ=0
      · rw [sizeSupersets_empty_of_infeasible ∅ s hZ]
        simp [sizeTrueWeight,hZ,hr.ne']
      · rw [Finset.sum_const,nsmul_eq_mul,
          actual_sizeSupersets_card ∅ s (Finset.empty_subset _) (by simp)
            (Nat.pos_of_ne_zero hZ)]
        simp

private theorem prefix_supply_size_sum (hR : 2≤R.card) (r : ℕ) (hr : 0<r) (k : ℕ) :
    familySupply r (prefixMasks (R:=R) (δ:=δ) k)=
      ∑ u∈Finset.range (k+1),((freePositions R).card.choose u:ℚ)*
        cardinalUnionWeight (R:=R) (δ:=δ) r u := by
  classical
  let P := prefixMasks (R:=R) (δ:=δ) k
  let F := freePositions R
  let K := F.powerset.filter (fun U=>U.card≤k)
  have hsub : reachedUnions P⊆K := by
    intro U hU
    obtain ⟨S,hS⟩ := (Finset.mem_filter.mp hU).2
    have hh:=(Finset.mem_filter.mp hS).2
    have hP:=(Finset.mem_filter.mp hS).1
    have hk:=(Finset.mem_filter.mp hP).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hh.trans (col_free S)),
      (Finset.card_le_card hh).trans hk⟩
  have hzero (U : Finset (Fin (m+2))) (hU : U∈K) (hn : U∉reachedUnions P) :
      unionWeight (R:=R) (δ:=δ) r U=0 := by
    apply union_invalid_zero r hr
    intro h
    let S : Cols R δ := ⟨U,(disjoint_iff_free U).mpr h.1,h.2⟩
    have hS : S∈P := Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp hU).2⟩
    exact hn (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      ⟨S,Finset.mem_filter.mpr ⟨hS,Finset.Subset.rfl⟩⟩⟩)
  unfold familySupply
  change (∑ U∈reachedUnions P,unionWeight (R:=R) (δ:=δ) r U)=_
  rw [Finset.sum_subset hsub hzero]
  have hmap : ∀ U∈K,U.card∈Finset.range (k+1) := by
    intro U hU
    exact Finset.mem_range.mpr (by have hh:=(Finset.mem_filter.mp hU).2; omega)
  rw [←Finset.sum_fiberwise_of_maps_to hmap]
  apply Finset.sum_congr rfl
  intro u hu
  have he : K.filter (fun U=>U.card=u)=F.powersetCard u := by
    ext U
    have hh : u≤k := by simpa only [Finset.mem_range,Nat.lt_succ_iff] using hu
    simp [K,Finset.mem_powersetCard] <;> omega
  rw [he]
  calc
    _ = ∑ U∈F.powersetCard u,cardinalUnionWeight (R:=R) (δ:=δ) r u := by
      apply Finset.sum_congr rfl
      intro U hU
      have h:=Finset.mem_powersetCard.mp hU
      rw [actual_union_cardinality hR r hr U,if_pos h.1,h.2]
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,Finset.card_powersetCard]

/-- Exact minimax prefix characterization for the physical single-mask
decision experiment. Every nonnegative guaranteed success is
attainable if and only if all actual scalar prefix ratios dominate it.
Consequently the finite minimum of nonempty-prefix ratios is the
optimal worst-case exact-guessing success. No population inverse
injectivity hypothesis enters this criterion. -/
theorem actual_grouped_prefix_iff (hR : 2≤R.card) (r : ℕ) (hr : 0<r)
    (hN : 0<totalCoeff (freePositions R).card δ)
    (v : ℚ) (hv : 0≤v) :
    (∃ d : GuessDecoder R δ,validDecoder d ∧ ∀ S : Cols R δ,v≤guessSuccess r d S) ↔
    ∀ k≤(freePositions R).card,
      (∑ s∈Finset.range (k+1),
        v*((freePositions R).card.choose s:ℚ)*sizeTrueWeight δ r s)≤
        ∑ u∈Finset.range (k+1),((freePositions R).card.choose u:ℚ)*
          cardinalUnionWeight (R:=R) (δ:=δ) r u := by
  constructor
  · rintro ⟨d,hd,hvS⟩ k hk
    let P := prefixMasks (R:=R) (δ:=δ) k
    have hW : 0≤familyWeight r P := by
      unfold familyWeight
      apply Finset.sum_nonneg
      intro S _
      exact (pow_pos (trueWeight_pos S) r).le
    have hSupply : 0≤familySupply r P := by
      unfold familySupply
      exact Finset.sum_nonneg (fun U _=>union_weight_nonneg r U)
    have hWsum := prefix_weight_size_sum (R:=R) (δ:=δ) r hr k
    have hSsum := prefix_supply_size_sum (δ:=δ) hR r hr k
    change familyWeight r P=_ at hWsum
    change familySupply r P=_ at hSsum
    have hprefix : v*familyWeight r P≤familySupply r P := by
      by_cases hzero : familyWeight r P=0
      · simpa [hzero] using hSupply
      · have hpos : 0<familyWeight r P := lt_of_le_of_ne hW (Ne.symm hzero)
        have hp : P.Nonempty := by
          by_contra hn
          have he := Finset.not_nonempty_iff_eq_empty.mp hn
          exact hzero (by simp [familyWeight,he])
        exact (le_div_iff₀ hpos).mp (actual_prefix_guess_upper hR r k hp d hd v hvS)
    rw [hWsum,hSsum,Finset.mul_sum] at hprefix
    simpa only [mul_assoc] using hprefix
  · intro hprefix
    exact actual_grouped_prefix_guarantee hR r hr hN v hv hprefix

#print axioms actual_cardinal_prefix_guarantee
#print axioms actual_grouped_prefix_guarantee
#print axioms actual_grouped_prefix_iff
end
end D5.S3.Combinatorics.FacialRandomEmbeddings.GroupedPrefixTransport
