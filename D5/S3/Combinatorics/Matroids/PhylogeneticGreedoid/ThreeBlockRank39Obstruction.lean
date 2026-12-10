/- GID: D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/ThreeBlockRank39Obstruction
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Matroids/PhylogeneticGreedoid/ThreeBlockRank39Obstruction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Capped bases on three blocks of fifteen cannot occur in rank 39 over the field of order 47. -/

import D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid.ProjectiveIncidenceOverF47
import Mathlib.LinearAlgebra.Matrix.Rank

open scoped BigOperators Matrix
open Finset Matrix Module

namespace D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid.ThreeBlockRank39Obstruction

local instance : Fact (Nat.Prime 47) := ⟨by decide⟩

abbrev K := ZMod 47
abbrev Group := Fin 3
abbrev Leaf := Fin 15
abbrev Coord := Group × Leaf
abbrev Ambient := Coord → K
abbrev Generator := Matrix (Fin 39) Coord K

def Supported (E : Finset Coord) (x : Ambient) : Prop :=
  ∀ c ∉ E, x c = 0

def Correctable (R : Submodule K Ambient) (E : Finset Coord) : Prop :=
  ∀ x : Ambient, x ∈ R → Supported E x → x = 0

abbrev Inside (R W : Submodule K Ambient) : Submodule K W :=
  R.comap W.subtype

private theorem quotientDimension (R W : Submodule K Ambient) (hRW : R ≤ W)
    (hR : finrank K R = 39) (hW : finrank K W = 42) :
    finrank K (W ⧸ Inside R W) = 3 := by
  have hInside : finrank K (Inside R W) = 39 :=
    (Submodule.comapSubtypeEquivOfLe hRW).finrank_eq.trans hR
  have h := (Inside R W).finrank_quotient_add_finrank
  omega

/-- A relation between quotient classes lifts to a vector in the row space. The
erasure hypothesis forces that vector to vanish before taking the quotient. -/
private theorem quotientIndependent {ι : Type} [Fintype ι]
    {R W : Submodule K Ambient} {E : Finset Coord} (hE : Correctable R E)
    (v : ι → W) (hv : LinearIndependent K v)
    (hs : ∀ i, Supported E (v i : Ambient)) :
    LinearIndependent K (fun i => (Inside R W).mkQ (v i)) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg
  let x : W := ∑ i, g i • v i
  have hxq : (Inside R W).mkQ x = 0 := by
    simpa only [x, map_sum, map_smul] using hg
  have hxR : (x : Ambient) ∈ R := by
    exact (Submodule.Quotient.mk_eq_zero (Inside R W)).mp hxq
  have hxE : Supported E (x : Ambient) := by
    intro c hc
    change W.subtype x c = 0
    simp only [x, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply]
    apply Finset.sum_eq_zero
    intro i _
    change g i • (v i : Ambient) c = 0
    rw [hs i c hc, smul_zero]
  have hx : x = 0 := Subtype.ext (hE _ hxR hxE)
  exact Fintype.linearIndependent_iff.mp hv g hx

private theorem incidenceInDimensionThree {V I : Type}
    [AddCommGroup V] [Module K V] [Module.Finite K V] [Fintype I]
    (dim : finrank K V = 3) (card : Fintype.card I = 105) (d : Group → I → V)
    (hn : ∀ i p, d i p ≠ 0)
    (hp : ∀ i p q, p ≠ q → LinearIndependent K ![d i p, d i q])
    (ht : ∀ p q r, LinearIndependent K ![d 0 p, d 1 q, d 2 r]) : False := by
  let e : V ≃ₗ[K] (Group → K) := LinearEquiv.ofFinrankEq V _ (by simpa using dim)
  have hk : LinearMap.ker e.toLinearMap = ⊥ := LinearMap.ker_eq_bot.mpr e.injective
  have hn' (i : Group) (p : I) : e (d i p) ≠ 0 := fun h =>
    hn i p (e.injective (h.trans e.map_zero.symm))
  have hp' (i : Group) (p q : I) (h : p ≠ q) :
      LinearIndependent K ![e (d i p), e (d i q)] := by
    have heq : ![e (d i p), e (d i q)] =
        e.toLinearMap ∘ ![d i p, d i q] := by
      funext j
      fin_cases j <;> rfl
    rw [heq]
    exact (hp i p q h).map' e.toLinearMap hk
  obtain ⟨p, q, r, h⟩ := ProjectiveIncidenceOverF47.incidence
    (fun p => e (d 0 p)) (fun q => e (d 1 q)) (fun r => e (d 2 r))
    card card card (hn' 0) (hn' 1) (hn' 2) (hp' 0) (hp' 1) (hp' 2)
  apply h
  have heq : ![e (d 0 p), e (d 1 q), e (d 2 r)] =
      e.toLinearMap ∘ ![d 0 p, d 1 q, d 2 r] := by
    funext j
    fin_cases j <;> rfl
  rw [heq]
  exact (ht p q r).map' e.toLinearMap hk

def groupEmbedding (i : Group) : Leaf ↪ Coord :=
  ⟨fun j => (i, j), fun _ _ h => congrArg Prod.snd h⟩

@[simp] private theorem groupEmbedding_apply (i : Group) (j : Leaf) :
    groupEmbedding i j = (i, j) := rfl

def block (i : Group) : Finset Coord := univ.map (groupEmbedding i)

@[simp] theorem mem_block {i : Group} {c : Coord} : c ∈ block i ↔ c.1 = i := by
  constructor
  · intro hc
    obtain ⟨j, _, hj⟩ := mem_map.mp hc
    exact (congrArg Prod.fst hj).symm
  · intro hc
    refine mem_map.mpr ⟨c.2, mem_univ _, ?_⟩
    rw [groupEmbedding_apply, ← hc, Prod.eta]

@[simp] private theorem card_block (i : Group) : (block i).card = 15 := by simp [block]

def Hits (E : Finset Coord) : Prop := ∀ i : Group, ∃ j : Leaf, (i,j) ∈ E

def Capped (S : Finset Coord) : Prop := ∀ i, (block i ∩ S).card ≤ 14

def SelectionRule (G : Generator) : Prop :=
  ∀ S : Finset Coord, S.card = 39 → (LinearIndepOn K G.col (S : Set Coord) ↔ Capped S)

private theorem capped_iff_hits_compl (S : Finset Coord) : Capped S ↔ Hits Sᶜ := by
  constructor
  · intro hs i
    have hlt : (block i ∩ S).card < (block i).card := by
      rw [card_block]
      exact Nat.lt_succ_of_le (hs i)
    obtain ⟨c, hcb, hci⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
    have hcs : c ∉ S := fun hc => hci (mem_inter.mpr ⟨hcb, hc⟩)
    have hcg := mem_block.mp hcb
    refine ⟨c.2, mem_compl.mpr ?_⟩
    rw [← hcg, Prod.eta]
    exact hcs
  · intro hs i
    obtain ⟨j, hj⟩ := hs i
    have hsub : block i ∩ S ⊆ (block i).erase (i,j) := by
      intro c hc
      obtain ⟨hb, hs⟩ := mem_inter.mp hc
      exact mem_erase.mpr ⟨fun e => (mem_compl.mp hj) (e ▸ hs), hb⟩
    have hc := card_le_card hsub
    simpa [Finset.card_erase_of_mem (show (i,j) ∈ block i by simp)] using hc

private theorem capped_mono {S T : Finset Coord} (h : S ⊆ T) (ht : Capped T) : Capped S :=
  fun i => (card_le_card (fun _ hc => mem_inter.mpr ⟨(mem_inter.mp hc).1,
    h (mem_inter.mp hc).2⟩)).trans (ht i)

private theorem extendCapped (S : Finset Coord) (hs : Capped S) (hc : S.card ≤ 39) :
    ∃ T : Finset Coord, S ⊆ T ∧ T.card = 39 ∧ Capped T := by
  classical
  choose j hj using (capped_iff_hits_compl S).mp hs
  let E : Finset Coord := univ.image (fun i => (i, j i))
  have hEc : E.card = 3 := by
    rw [Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
    simp
  have hcap : Capped Eᶜ := (capped_iff_hits_compl _).mpr (by
    intro i
    exact ⟨j i, by simp [E]⟩)
  have hsub : S ⊆ Eᶜ := by
    intro c hcs
    apply mem_compl.mpr
    intro hce
    obtain ⟨i, _, rfl⟩ := mem_image.mp hce
    exact (mem_compl.mp (hj i)) hcs
  have hsize : 39 ≤ Eᶜ.card := by simp [Finset.card_compl, hEc]
  obtain ⟨T, hST, hTE, hT⟩ := Finset.exists_subsuperset_card_eq hsub hc hsize
  exact ⟨T, hST, hT, capped_mono hTE hcap⟩

private theorem goodSelection (G : Generator) (hG : SelectionRule G) :
    ∃ S : Finset Coord, S.card = 39 ∧ LinearIndepOn K G.col (S : Set Coord) := by
  obtain ⟨S, _, hcard, hcap⟩ := extendCapped ∅ (by simp [Capped]) (by simp)
  exact ⟨S, hcard, (hG S hcard).mpr hcap⟩

private theorem fullColumnSpan (G : Generator) (hG : SelectionRule G) :
    Submodule.span K (Set.range G.col) = ⊤ := by
  obtain ⟨S, hcard, hli⟩ := goodSelection G hG
  have htop := hli.span_eq_top_of_card_eq_finrank' (by simpa using hcard)
  apply top_unique
  rw [← htop]
  exact Submodule.span_mono (fun _ ⟨j, hj⟩ => ⟨j.val, hj⟩)

/-- An independent full block would extend to a basis of the full column span. -/
private theorem noFullBlock (G : Generator) (hG : SelectionRule G) (i : Group) :
    ¬ LinearIndepOn K G.col (block i : Set Coord) := by
  classical
  intro hli
  obtain ⟨B, _, hsub, hspan, hB⟩ := exists_linearIndepOn_extension hli
    (Set.subset_univ (block i : Set Coord))
  let : Fintype B := Fintype.ofFinite B
  let S := B.toFinset
  have hS : (S : Set Coord) = B := Set.coe_toFinset B
  have hrange : Set.range (fun b : B => G.col b.val) = G.col '' B := by
    ext v
    constructor
    · rintro ⟨b, rfl⟩
      exact ⟨b, b.property, rfl⟩
    · rintro ⟨b, hb, rfl⟩
      exact ⟨⟨b, hb⟩, rfl⟩
  have htop : Submodule.span K (Set.range (fun b : B => G.col b.val)) = ⊤ := by
    rw [hrange]
    apply top_unique
    rw [← fullColumnSpan G hG]
    exact Submodule.span_le.mpr (by simpa only [Set.image_univ] using hspan)
  have hcard := finrank_span_eq_card hB
  rw [htop, finrank_top] at hcard
  have hS39 : S.card = 39 := by
    rw [Set.toFinset_card]
    simpa using hcard.symm
  have hSli : LinearIndepOn K G.col (S : Set Coord) := by
    rw [hS]
    exact hB
  have hcap := (hG S hS39).mp hSli
  have hBS : block i ⊆ S := by
    intro c hc
    exact (Set.mem_toFinset).mpr (hsub hc)
  have bad := hcap i
  rw [Finset.inter_eq_left.mpr hBS, card_block] at bad
  omega

abbrev localMatrix (G : Generator) (i : Group) : Matrix (Fin 39) Leaf K :=
  G.submatrix id (groupEmbedding i)

theorem localIndependentExcept (G : Generator) (hG : SelectionRule G)
    (i : Group) (j : Leaf) :
    LinearIndepOn K (localMatrix G i).col (univ.erase j : Finset Leaf) := by
  let S := (univ.erase j).map (groupEmbedding i)
  have hcap : Capped S := (capped_iff_hits_compl _).mpr (by
    intro g
    by_cases h : g = i
    · subst g
      refine ⟨j, mem_compl.mpr ?_⟩
      intro hj
      obtain ⟨k, hk, heq⟩ := mem_map.mp hj
      exact (mem_erase.mp hk).1 (congrArg Prod.snd heq)
    · refine ⟨0, mem_compl.mpr ?_⟩
      intro hg
      obtain ⟨k, _, heq⟩ := mem_map.mp hg
      exact h (congrArg Prod.fst heq).symm)
  have hs : S.card ≤ 39 := by simp [S]
  obtain ⟨T, hST, hcard, hTc⟩ := extendCapped S hcap hs
  have hli := (hG T hcard).mpr hTc
  let f : (↑(univ.erase j) : Set Leaf) → (T : Set Coord) :=
    fun k => ⟨groupEmbedding i k, hST (mem_map.mpr ⟨k, k.property, rfl⟩)⟩
  exact hli.comp f (fun x y e => Subtype.ext ((groupEmbedding i).injective (congrArg Subtype.val e)))

private theorem localDependent (G : Generator) (hG : SelectionRule G) (i : Group) :
    ¬ LinearIndependent K (localMatrix G i).col := by
  intro h
  apply noFullBlock G hG i
  let f : ↥(block i : Set Coord) → Leaf := fun c => c.val.2
  have heq : (localMatrix G i).col ∘ f = fun c : ↥(block i : Set Coord) => G.col c.val := by
    funext c
    have hc : c.val.1 = i := mem_block.mp c.property
    change G.col (i, c.val.2) = G.col c.val
    exact congrArg G.col (Prod.ext hc.symm rfl)
  change LinearIndependent K (fun c : ↥(block i : Set Coord) => G.col c.val)
  rw [← heq]
  apply h.comp f
  intro c d e
  apply Subtype.ext
  exact Prod.ext ((mem_block.mp c.property).trans (mem_block.mp d.property).symm) e

theorem localRank (G : Generator) (hG : SelectionRule G) (i : Group) :
    (localMatrix G i).rank = 14 := by
  let v := (localMatrix G i).col
  rw [Matrix.rank_eq_finrank_span_cols]
  change finrank K (Submodule.span K (Set.range v)) = 14
  have hu : finrank K (Submodule.span K (Set.range v)) ≤ 15 := by
    change (Set.range v).finrank K ≤ 15
    simpa only [Fintype.card_fin] using (finrank_range_le_card (R := K) v)
  have hne : finrank K (Submodule.span K (Set.range v)) ≠ 15 := by
    intro h
    apply localDependent G hG i
    apply linearIndependent_iff_card_eq_finrank_span.mpr
    change Fintype.card Leaf = finrank K (Submodule.span K (Set.range v))
    rw [Fintype.card_fin, h]
  have hl := finrank_span_eq_card (localIndependentExcept G hG i 0)
  have hmono := Submodule.finrank_mono (R := K)
    (Submodule.span_mono (fun _ ⟨b, hb⟩ => ⟨b.val, hb⟩ :
      Set.range (fun b : (↑(univ.erase (0 : Leaf)) : Set Leaf) => v b.val) ⊆ Set.range v))
  have he : Fintype.card (↑(univ.erase (0 : Leaf)) : Set Leaf) = 14 := by simp
  change finrank K (Submodule.span K (Set.range (fun b : (↑(univ.erase (0 : Leaf)) : Set Leaf) =>
    v b.val))) = _ at hl
  rw [he] at hl
  omega

theorem localRelation (G : Generator) (hG : SelectionRule G) (i : Group) :
    ∃ a : Leaf → K, (∀ j, a j ≠ 0) ∧ ∀ r : Fin 39, ∑ j, a j * G r (i,j) = 0 := by
  classical
  obtain ⟨a, ha, j, hj⟩ := Fintype.not_linearIndependent_iff.mp (localDependent G hG i)
  refine ⟨a, ?_, ?_⟩
  · intro k hk
    change ∑ l, a l • (localMatrix G i).col l = 0 at ha
    have hs : ∑ l ∈ univ.erase k, a l • (localMatrix G i).col l = 0 := by
      simpa only [hk, zero_smul, add_zero] using
        (Finset.sum_erase_add univ (fun l => a l • (localMatrix G i).col l) (mem_univ k)).trans ha
    have hjk : j ≠ k := fun e => hj (e ▸ hk)
    exact hj (linearIndepOn_finset_iff.mp (localIndependentExcept G hG i k) a hs j (by simp [hjk]))
  · intro r
    have h := congrFun ha r
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.col_apply,
      Matrix.submatrix_apply, id_eq, groupEmbedding_apply, Pi.zero_apply] using h

def weighted (a : Group → Leaf → K) : Ambient →ₗ[K] (Group → K) where
  toFun x i := ∑ j, a i j * x (i,j)
  map_add' x y := by
    funext i
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' k x := by
    funext i
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum, RingHom.id_apply]
    exact Finset.sum_congr rfl (fun j _ => mul_left_comm _ _ _)

@[simp] theorem weighted_apply (a : Group → Leaf → K) (x : Ambient) (i : Group) :
    weighted a x i = ∑ j, a i j * x (i,j) := rfl

abbrev W (a : Group → Leaf → K) : Submodule K Ambient := (weighted a).ker

abbrev RowSpace (G : Generator) : Submodule K Ambient :=
  Submodule.span K (Set.range G.row)

private theorem weightedSurjective (a : Group → Leaf → K) (ha : ∀ i j, a i j ≠ 0) :
    Function.Surjective (weighted a) := by
  intro y
  refine ⟨fun c => (a c.1 c.2)⁻¹ * (if c.2 = 0 then y c.1 else 0), ?_⟩
  funext i
  rw [weighted_apply]
  calc
    _ = ∑ j : Leaf, if j = 0 then y i else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      change a i j * ((a i j)⁻¹ * (if j = 0 then y i else 0)) = _
      rw [← mul_assoc, mul_inv_cancel₀ (ha i j), one_mul]
    _ = y i := by simp

private theorem weightedKernelDimension (a : Group → Leaf → K) (ha : ∀ i j, a i j ≠ 0) :
    finrank K (W a) = 42 := by
  have h := (weighted a).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (weightedSurjective a ha), finrank_top] at h
  have hs : finrank K Ambient = 45 := by simp [Ambient, Coord, Group, Leaf]
  have ht : finrank K (Group → K) = 3 := by simp
  change finrank K (Group → K) + finrank K (W a) = finrank K Ambient at h
  omega

private theorem rowSpaceDimension (G : Generator) (hG : SelectionRule G) :
    finrank K (RowSpace G) = 39 := by
  rw [← G.rank_eq_finrank_span_row, G.rank_eq_finrank_span_cols, fullColumnSpan G hG,
    finrank_top]
  simp

private theorem rowSpace_le_weightedKernel (G : Generator) (a : Group → Leaf → K)
    (ha : ∀ i r, ∑ j, a i j * G r (i,j) = 0) : RowSpace G ≤ W a := by
  apply Submodule.span_le.mpr
  rintro _ ⟨r, rfl⟩
  apply LinearMap.mem_ker.mpr
  funext i
  exact ha i r

private theorem rowRestriction_injOn (G : Generator) {S : Finset Coord} (hc : S.card = 39)
    (hS : LinearIndepOn K G.col (S : Set Coord)) :
    Set.InjOn (fun x : Ambient => fun c : S => x c) (RowSpace G : Set Ambient) := by
  classical
  let M : Matrix (Fin 39) S K := G.submatrix id Subtype.val
  have hm : LinearIndependent K M.col := hS
  have hd : finrank K (Fin 39 → K) = finrank K (S → K) := by simp [hc]
  have hinj : Function.Injective M.vecMulLinear :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mpr hm.vecMul_surjective
  intro x hx y hy hxy
  change x ∈ Submodule.span K (Set.range G.row) at hx
  change y ∈ Submodule.span K (Set.range G.row) at hy
  rw [← range_vecMulLinear G] at hx hy
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := hy
  have huv : u = v := hinj (show M.vecMulLinear u = M.vecMulLinear v from hxy)
  rw [huv]

theorem correctableErasure (G : Generator) (hG : SelectionRule G)
    {E : Finset Coord} (hc : E.card ≤ 6) (hh : Hits E) : Correctable (RowSpace G) E := by
  classical
  obtain ⟨F, hEF, hF⟩ := E.exists_superset_card_eq hc (by simp [Coord, Group, Leaf])
  let S := Fᶜ
  have hS : S.card = 39 := by simp [S, Finset.card_compl, hF, Coord, Group, Leaf]
  have hcap : Capped S := (capped_iff_hits_compl S).mpr (by
    intro i
    obtain ⟨j, hj⟩ := hh i
    exact ⟨j, by simpa [S] using hEF hj⟩)
  intro x hx hs
  apply rowRestriction_injOn G hS ((hG S hS).mpr hcap) hx (Submodule.zero_mem _)
  funext c
  exact hs c (fun h => (mem_compl.mp c.property) (hEF h))

abbrev PairIndex := {p : Leaf × Leaf // p.1 < p.2}

abbrev PairIndex.left (p : PairIndex) : Leaf := p.val.1
abbrev PairIndex.right (p : PairIndex) : Leaf := p.val.2

private theorem pairCount : Fintype.card PairIndex = 105 := by decide

def endpoints (i : Group) (p : PairIndex) : Finset Coord :=
  {(i,p.left), (i,p.right)}

private theorem card_endpoints (i : Group) (p : PairIndex) : (endpoints i p).card = 2 := by
  simp [endpoints, ne_of_lt p.property]

private theorem endpoint_group {i : Group} {p : PairIndex} {c : Coord}
    (hc : c ∈ endpoints i p) : c.1 = i := by
  rcases (show c = (i,p.left) ∨ c = (i,p.right) by simpa [endpoints] using hc) with h | h
  all_goals rw [h]

private theorem endpoints_injective (i : Group) : Function.Injective (endpoints i) := by
  intro p q h
  have hleft : p.left = q.left ∨ p.left = q.right := by
    have hp : (i,p.left) ∈ endpoints i p := by simp [endpoints]
    rw [h] at hp
    simpa [endpoints] using hp
  have hright : p.right = q.left ∨ p.right = q.right := by
    have hp : (i,p.right) ∈ endpoints i p := by simp [endpoints]
    rw [h] at hp
    simpa [endpoints] using hp
  have hp : p.left < p.right := p.property
  have hq : q.left < q.right := q.property
  rcases hleft with hl | hl
  · rcases hright with hr | hr
    · exact (ne_of_lt hp (hl.trans hr.symm)).elim
    · exact Subtype.ext (Prod.ext hl hr)
  · rcases hright with hr | hr
    · have hlt : p.right < p.left := by rw [hr, hl]; exact hq
      exact (not_lt_of_ge hp.le hlt).elim
    · exact (ne_of_lt hp (hl.trans hr.symm)).elim

def direction (a : Group → Leaf → K) (i : Group) (p : PairIndex) : Ambient :=
  Pi.single (i,p.left) (a i p.left)⁻¹ - Pi.single (i,p.right) (a i p.right)⁻¹

private theorem direction_supported (a : Group → Leaf → K) (i : Group) (p : PairIndex) :
    Supported (endpoints i p) (direction a i p) := by
  intro c hc
  have hl : c ≠ (i,p.left) := fun h => hc (h ▸ (by simp [endpoints] : (i,p.left) ∈ endpoints i p))
  have hr : c ≠ (i,p.right) := fun h => hc (h ▸ (by simp [endpoints] : (i,p.right) ∈ endpoints i p))
  simp [direction, hl, hr]

private theorem direction_ne_zero_at_endpoint (a : Group → Leaf → K)
    (ha : ∀ i j, a i j ≠ 0) {i : Group} {p : PairIndex} {c : Coord}
    (hc : c ∈ endpoints i p) : direction a i p c ≠ 0 := by
  have hn : p.left ≠ p.right := ne_of_lt p.property
  rcases (show c = (i,p.left) ∨ c = (i,p.right) by simpa [endpoints] using hc) with h | h
  · simp [h, direction, hn, ha]
  · simp [h, direction, Ne.symm hn, ha]

private theorem weighted_single (a : Group → Leaf → K) (i g : Group) (j : Leaf) (t : K) :
    weighted a (Pi.single (i,j) t) g = if g = i then a i j * t else 0 := by
  by_cases h : g = i
  · subst g
    simp [Pi.single_apply, mul_ite, eq_comm]
  · simp [h]

private theorem direction_mem (a : Group → Leaf → K) (ha : ∀ i j, a i j ≠ 0)
    (i : Group) (p : PairIndex) : direction a i p ∈ W a := by
  apply LinearMap.mem_ker.mpr
  funext g
  simp only [direction, map_sub, Pi.sub_apply, Pi.zero_apply, weighted_single]
  split_ifs with h <;> simp [ha]

abbrev liftDirection (a : Group → Leaf → K) (ha : ∀ i j, a i j ≠ 0)
    (i : Group) (p : PairIndex) : W a :=
  ⟨direction a i p, direction_mem a ha i p⟩

def classDirection (R : Submodule K Ambient) (a : Group → Leaf → K)
    (ha : ∀ i j, a i j ≠ 0) (i : Group) (p : PairIndex) : W a ⧸ Inside R (W a) :=
  (Inside R (W a)).mkQ (liftDirection a ha i p)

private theorem independentOfSeparatingCoordinates {ι : Type} [Fintype ι] (v : ι → Ambient)
    (h : ∀ i, ∃ c, v i c ≠ 0 ∧ ∀ j, j ≠ i → v j c = 0) : LinearIndependent K v := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  obtain ⟨c, hn, hz⟩ := h i
  have he := congrFun hg c
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at he
  rw [Finset.sum_eq_single i (fun j _ hji => by rw [hz j hji, mul_zero])
    (fun hi => (hi (mem_univ i)).elim)] at he
  exact (mul_eq_zero.mp he).resolve_right hn

private theorem endpoint_separates (a : Group → Leaf → K) (ha : ∀ i j, a i j ≠ 0)
    (i : Group) {p q : PairIndex} (hpq : p ≠ q) :
    ∃ c, direction a i p c ≠ 0 ∧ direction a i q c = 0 := by
  have hns : ¬endpoints i p ⊆ endpoints i q := fun hs =>
    hpq (endpoints_injective i (eq_of_subset_of_card_le hs (by simp [card_endpoints])))
  obtain ⟨c, hp, hq⟩ := Finset.not_subset.mp hns
  exact ⟨c, direction_ne_zero_at_endpoint a ha hp, direction_supported a i q c hq⟩

private theorem pairDirectionsIndependent (a : Group → Leaf → K) (ha : ∀ i j, a i j ≠ 0)
    (i : Group) {p q : PairIndex} (hpq : p ≠ q) :
    LinearIndependent K ![direction a i p, direction a i q] := by
  apply independentOfSeparatingCoordinates
  intro j
  fin_cases j
  · obtain ⟨c, hp, hq⟩ := endpoint_separates a ha i hpq
    refine ⟨c, hp, ?_⟩
    intro k hk
    fin_cases k
    · exact (hk rfl).elim
    · exact hq
  · obtain ⟨c, hq, hp⟩ := endpoint_separates a ha i hpq.symm
    refine ⟨c, hq, ?_⟩
    intro k hk
    fin_cases k
    · exact hp
    · exact (hk rfl).elim

private theorem tripleDirectionsIndependent (a : Group → Leaf → K) (ha : ∀ i j, a i j ≠ 0)
    (p : Group → PairIndex) : LinearIndependent K (fun i => direction a i (p i)) := by
  apply independentOfSeparatingCoordinates
  intro i
  have hc : (i,(p i).left) ∈ endpoints i (p i) := by simp [endpoints]
  refine ⟨(i,(p i).left), direction_ne_zero_at_endpoint a ha hc, ?_⟩
  intro j hji
  exact direction_supported a j (p j) _ (fun h => hji (endpoint_group h).symm)

/-- Pad the two pairs to four coordinates in their block and add one in each other block. -/
private theorem pairErasure (i : Group) (p q : PairIndex) :
    ∃ E : Finset Coord, E.card ≤ 6 ∧ Hits E ∧
      endpoints i p ⊆ E ∧ endpoints i q ⊆ E := by
  let U := endpoints i p ∪ endpoints i q
  have hUB : U ⊆ block i := by
    intro c hc
    rcases mem_union.mp hc with hp | hq
    · exact mem_block.mpr (endpoint_group hp)
    · exact mem_block.mpr (endpoint_group hq)
  have hU : U.card ≤ 4 := (card_union_le _ _).trans (by simp [card_endpoints])
  obtain ⟨B, hUB', _, hB⟩ := Finset.exists_subsuperset_card_eq hUB hU (by simp)
  let O : Finset Coord := (univ.erase i).image (fun g => (g, (0 : Leaf)))
  let E := B ∪ O
  have hO : O.card ≤ 2 := card_image_le.trans (by simp)
  have hEc : E.card ≤ 6 := (card_union_le _ _).trans (by omega)
  have hp : endpoints i p ⊆ E := fun _ hc => mem_union_left _ (hUB' (mem_union_left _ hc))
  have hq : endpoints i q ⊆ E := fun _ hc => mem_union_left _ (hUB' (mem_union_right _ hc))
  refine ⟨E, hEc, ?_, hp, hq⟩
  intro g
  by_cases h : g = i
  · subst g
    exact ⟨p.left, hp (by simp [endpoints])⟩
  · exact ⟨0, mem_union_right _ (mem_image.mpr ⟨g, by simp [h], rfl⟩)⟩

/-- A transversal already uses two coordinates in each block. -/
private theorem tripleErasure (p : Group → PairIndex) :
    ∃ E : Finset Coord, E.card ≤ 6 ∧ Hits E ∧ ∀ i, endpoints i (p i) ⊆ E := by
  let E := univ.biUnion (fun i => endpoints i (p i))
  have hEc : E.card ≤ 6 := card_biUnion_le.trans (by simp [card_endpoints])
  have hsub (i : Group) : endpoints i (p i) ⊆ E := fun _ hc =>
    mem_biUnion.mpr ⟨i, mem_univ i, hc⟩
  exact ⟨E, hEc, fun i => ⟨(p i).left, hsub i (by simp [endpoints])⟩, hsub⟩

theorem pairClassesIndependent (G : Generator) (hG : SelectionRule G)
    (a : Group → Leaf → K) (ha : ∀ i j, a i j ≠ 0)
    (i : Group) {p q : PairIndex} (hpq : p ≠ q) :
    LinearIndependent K ![classDirection (RowSpace G) a ha i p,
      classDirection (RowSpace G) a ha i q] := by
  obtain ⟨E, hEc, hEh, hp, hq⟩ := pairErasure i p q
  let v : Fin 2 → W a := ![liftDirection a ha i p, liftDirection a ha i q]
  have hval : (W a).subtype ∘ v = ![direction a i p, direction a i q] := by
    funext j
    fin_cases j <;> rfl
  have hv : LinearIndependent K v := by
    apply LinearIndependent.of_comp (W a).subtype
    rw [hval]
    exact pairDirectionsIndependent a ha i hpq
  have hs (j : Fin 2) : Supported E (v j : Ambient) := by
    intro c hc
    fin_cases j
    · exact direction_supported a i p c (fun h => hc (hp h))
    · exact direction_supported a i q c (fun h => hc (hq h))
  have hq' := quotientIndependent (correctableErasure G hG hEc hEh) v hv hs
  convert hq' using 1
  funext j
  fin_cases j <;> rfl

theorem tripleClassesIndependent (G : Generator) (hG : SelectionRule G)
    (a : Group → Leaf → K) (ha : ∀ i j, a i j ≠ 0) (p : Group → PairIndex) :
    LinearIndependent K (fun i => classDirection (RowSpace G) a ha i (p i)) := by
  obtain ⟨E, hEc, hEh, hp⟩ := tripleErasure p
  let v : Group → W a := fun i => liftDirection a ha i (p i)
  have hv : LinearIndependent K v :=
    LinearIndependent.of_comp (W a).subtype (tripleDirectionsIndependent a ha p)
  exact quotientIndependent (correctableErasure G hG hEc hEh) v hv (fun i c hc =>
    direction_supported a i (p i) c (fun h => hc (hp i h)))

/-- The good 39-column selections cannot be exactly those satisfying the group cap. -/
theorem rank39Obstruction (G : Generator) : ¬ SelectionRule G := by
  intro hG
  choose a ha hn using localRelation G hG
  have hRW := rowSpace_le_weightedKernel G a hn
  have hdim := quotientDimension (RowSpace G) (W a) hRW (rowSpaceDimension G hG)
    (weightedKernelDimension a ha)
  let d := classDirection (RowSpace G) a ha
  have hp (i : Group) (p q : PairIndex) (h : p ≠ q) : LinearIndependent K ![d i p, d i q] :=
    pairClassesIndependent G hG a ha i h
  have hne (i : Group) (p : PairIndex) : d i p ≠ 0 := by
    let p01 : PairIndex := ⟨(0,1), by decide⟩
    let p02 : PairIndex := ⟨(0,2), by decide⟩
    by_cases h : p = p01
    · subst p
      exact (hp i p01 p02 (by decide)).ne_zero (0 : Fin 2)
    · exact (hp i p p01 h).ne_zero (0 : Fin 2)
  apply incidenceInDimensionThree hdim pairCount d hne hp
  intro p q r
  have h := tripleClassesIndependent G hG a ha ![p,q,r]
  convert h using 1
  funext i
  fin_cases i <;> rfl

end D5.S3.Combinatorics.Matroids.PhylogeneticGreedoid.ThreeBlockRank39Obstruction
