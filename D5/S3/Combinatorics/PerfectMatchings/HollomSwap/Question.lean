/- GID: D5/S3/Combinatorics/PerfectMatchings/HollomSwap/Question
   generality: G
   mirror-B: D5/B/S3/Combinatorics/PerfectMatchings/HollomSwap/Question
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact strict swap maxima and a sharp local-to-global gap for Hollom Question 4.1. -/

import D5.S3.Combinatorics.PerfectMatchings.HollomSwap.BlockColoring
import D5.S3.Combinatorics.PerfectMatchings.HollomSwap.DeficitCounting

/-!
Exact strict swap maxima and a sharp local-to-global gap for Hollom Question 4.1.

The score and swap are from Lawrence Hollom, arXiv:2410.07993v1, equation (1.2)
and Claim 2.2. Question 4.1 appears as Question 12 in the journal version,
*Electronic Journal of Combinatorics* 32(4), #P4.50, DOI 10.37236/13491.
-/

namespace D5.S3.Combinatorics.PerfectMatchings.HollomSwap

open Finset
open scoped BigOperators

set_option linter.unusedSectionVars false

variable {V C : Type*} [DecidableEq V] [Fintype C] [DecidableEq C]

private def rainbowCross {k : ℕ} (i : Fin k) (a : Bool) (j : Fin k) (b : Bool) : Fin k :=
  if a = b then i else j

private def labelThree (i : Fin 6) : Fin 3 :=
  if i.val < 3 then 0 else if i.val = 3 then 1 else 2

private def crossThree (i : Fin 6) (_ : Bool) (j : Fin 6) (_ : Bool) : Fin 3 :=
  if i.val < 3 ∧ j.val < 4 then 2 else 0

private def labelFour (i : Fin 8) : Fin 4 :=
  if i.val < 3 then 0 else if i.val = 3 then 1 else if i.val < 6 then 2 else 3

private def replacementFour (i j : Fin 8) (alt : Bool) : Fin 4 × Fin 4 :=
  let a := labelFour i
  let b := labelFour j
  if a = 0 then
    if b = 0 then if alt then (3,3) else (2,2)
    else if b = 1 then if alt then (3,3) else (2,2)
    else if b = 2 then if i.val = 0 then (0,0) else (3,3)
    else if i.val = 0 then (0,0) else (2,2)
  else if a = 1 then
    if b = 2 ∨ (j.val = 6 ∧ !alt) then (1,0) else (0,0)
  else (1,1)

private def crossFour (i : Fin 8) (a : Bool) (j : Fin 8) (b : Bool) : Fin 4 :=
  let pair := replacementFour i j (a != b)
  if a then pair.2 else pair.1

private def colorFour : Sym2 (Fin 8 × Bool) → Fin 4 :=
  colorByBlocks labelFour crossFour

private def crossFive (i : Fin 5) (a : Bool) (j : Fin 5) (b : Bool) : Fin 5 :=
  if i = 0 then
    if j = 1 ∨ j = 3 then 2 else if j = 2 then 0 else 3
  else if i = 1 then
    if j = 4 then 3 else 4
  else if !a && !b then 0 else 1

private def colorFive : Sym2 (Fin 5 × Bool) → Fin 5 :=
  colorByBlocks (plainLabel 0 1) crossFive

private def comparisonFive : Finset (Sym2 (Fin 5 × Bool)) :=
  {block 0, block 2, s((3,false),(4,true)), s((1,false),(4,false)), s((1,true),(3,true))}


private def embedVertex (k : ℕ) : (Fin k × Bool) ↪ (Fin (k+1) × Bool) :=
  Fin.castSuccEmb.prodMap (Function.Embedding.refl Bool)

private def newEdge (k : ℕ) : ((Fin k × Bool) × Bool) ↪ Sym2 (Fin (k+1) × Bool) where
  toFun p := s((p.1.1.castSucc,p.1.2),(Fin.last k,p.2))
  inj' := by
    rintro ⟨⟨i,a⟩,b⟩ ⟨⟨j,c⟩,d⟩ h
    simp only [Sym2.eq_iff, Prod.mk.injEq, Fin.castSucc_inj, true_and] at h
    rcases h with h | h
    · obtain ⟨⟨rfl,rfl⟩,rfl⟩ := h
      rfl
    · exact (Fin.castSucc_ne_last i h.1.1).elim

private def crossNew (k : ℕ) : Finset (Sym2 (Fin (k+1) × Bool)) := univ.map (newEdge k)

private theorem host_succ (k : ℕ) :
    (host : Finset (Sym2 (Fin (k+1) × Bool))) =
      ((host : Finset (Sym2 (Fin k × Bool))).map (embedVertex k).sym2Map ∪ crossNew k) ∪
      {block (Fin.last k)} := by
  ext e
  induction e using Sym2.inductionOn with
  | hf a b =>
    rcases a with ⟨i,a⟩
    rcases b with ⟨j,b⟩
    induction i using Fin.lastCases with
    | cast i =>
      induction j using Fin.lastCases with
      | cast j =>
        simp only [host, mem_filter, mem_univ, true_and, Sym2.mk_isDiag_iff,
          mem_union, mem_map, crossNew, mem_singleton]
        constructor
        · intro h
          left
          left
          exact ⟨s((i,a),(j,b)), fun h' => h (congrArg (embedVertex k) h'), rfl⟩
        · rintro ((⟨z,hz,h⟩ | ⟨⟨⟨v,t⟩,u⟩,h⟩) | h)
          · have hd : ¬ ((embedVertex k).sym2Map z).IsDiag := by
              simpa only [Function.Embedding.sym2Map_apply, Sym2.isDiag_map
                (embedVertex k).injective] using hz
            rw [h, Sym2.mk_isDiag_iff] at hd
            exact hd
          · change s((v.castSucc,t),(Fin.last k,u)) = _ at h
            simp [Ne.symm (Fin.castSucc_ne_last _)] at h
          · simp [block, Fin.castSucc_ne_last] at h
      | last =>
        constructor
        · intro _
          exact mem_union_left _ (mem_union_right _ (mem_map.mpr ⟨((i,a),b), mem_univ _, rfl⟩))
        · intro _
          simp [host, Fin.castSucc_ne_last]
    | last =>
      induction j using Fin.lastCases with
      | cast j =>
        constructor
        · intro _
          exact mem_union_left _ (mem_union_right _ (mem_map.mpr
            ⟨((j,b),a), mem_univ _, Sym2.eq_swap⟩))
        · intro _
          simp [host, Ne.symm (Fin.castSucc_ne_last j)]
      | last =>
        constructor
        · intro h
          have hb : a ≠ b := by simpa [host] using h
          exact mem_union_right _ (mem_singleton.mpr (by
            cases a <;> cases b <;> simp_all [block, Sym2.eq_swap]))
        · intro h
          rcases mem_union.mp h with h | h
          · rcases mem_union.mp h with h | h
            · obtain ⟨z,_,hz⟩ := mem_map.mp h
              induction z using Sym2.inductionOn with
              | hf u v =>
                rcases u with ⟨u,ub⟩
                rcases v with ⟨v,vb⟩
                change s((u.castSucc,ub),(v.castSucc,vb)) = _ at hz
                simp [Fin.castSucc_ne_last] at hz
            · obtain ⟨⟨⟨u,t⟩,v⟩,_,hz⟩ := mem_map.mp h
              change s((u.castSucc,t),(Fin.last k,v)) = _ at hz
              simp [Fin.castSucc_ne_last] at hz
          · have E := mem_singleton.mp h
            simp only [host, mem_filter, mem_univ, true_and]
            rw [E, block, Sym2.mk_isDiag_iff]
            simp

private theorem old_cross_disjoint (k : ℕ) (M : Finset (Sym2 (Fin k × Bool))) :
    Disjoint (M.map (embedVertex k).sym2Map) (crossNew k) := by
  apply disjoint_left.mpr
  intro e he hf
  obtain ⟨u,_,rfl⟩ := mem_map.mp he
  obtain ⟨⟨⟨i,a⟩,b⟩,_,h⟩ := mem_map.mp hf
  induction u using Sym2.inductionOn with
  | hf x y =>
    rcases x with ⟨x,c⟩
    rcases y with ⟨y,d⟩
    change s((i.castSucc,a),(Fin.last k,b)) = s((x.castSucc,c),(y.castSucc,d)) at h
    simp [Ne.symm (Fin.castSucc_ne_last _)] at h

private theorem last_not_old (k : ℕ) (M : Finset (Sym2 (Fin k × Bool))) :
    block (Fin.last k) ∉ M.map (embedVertex k).sym2Map := by
  intro h
  obtain ⟨u,_,h⟩ := mem_map.mp h
  induction u using Sym2.inductionOn with
  | hf x y =>
    rcases x with ⟨x,c⟩
    rcases y with ⟨y,d⟩
    change s((x.castSucc,c),(y.castSucc,d)) = s((Fin.last k,false),(Fin.last k,true)) at h
    simp [Fin.castSucc_ne_last] at h

private theorem last_not_cross (k : ℕ) : block (Fin.last k) ∉ crossNew k := by
  intro h
  obtain ⟨⟨⟨i,a⟩,b⟩,_,h⟩ := mem_map.mp h
  change s((i.castSucc,a),(Fin.last k,b)) = s((Fin.last k,false),(Fin.last k,true)) at h
  simp [Fin.castSucc_ne_last] at h

private def extendLabel {k : ℕ} (l : Fin k → Fin k) (i : Fin (k+1)) : Fin (k+1) :=
  Fin.lastCases (Fin.last k) (fun j => (l j).castSucc) i

private def extendCross {k : ℕ} (g : Fin k → Bool → Fin k → Bool → Fin k)
    (fresh : Fin k × Bool → Fin (k+1)) (i : Fin (k+1)) (a : Bool) (j : Fin (k+1)) (b : Bool) :
    Fin (k+1) :=
  Fin.lastCases (Fin.last k)
    (fun u => Fin.lastCases (fresh (u, a != b)) (fun v => (g u a v b).castSucc) j) i

private theorem color_extend_old {k : ℕ} (l : Fin k → Fin k)
    (g : Fin k → Bool → Fin k → Bool → Fin k) (fresh : Fin k × Bool → Fin (k+1))
    (e : Sym2 (Fin k × Bool)) :
    colorByBlocks (extendLabel l) (extendCross g fresh) ((embedVertex k).sym2Map e) =
      (colorByBlocks l g e).castSucc := by
  induction e using Sym2.inductionOn with
  | hf a b =>
    rcases a with ⟨i,a⟩
    rcases b with ⟨j,b⟩
    change colorByBlocks (extendLabel l) (extendCross g fresh) s((i.castSucc,a),(j.castSucc,b)) = _
    simp [colorByBlocks, Sym2.lift_mk, extendLabel, extendCross, apply_ite Fin.castSucc]

private theorem color_extend_cross {k : ℕ} (l : Fin k → Fin k)
    (g : Fin k → Bool → Fin k → Bool → Fin k) (fresh : Fin k × Bool → Fin (k+1))
    (i : Fin k) (a b : Bool) :
    colorByBlocks (extendLabel l) (extendCross g fresh) (newEdge k ((i,a),b)) = fresh (i, a != b) := by
  change colorByBlocks (extendLabel l) (extendCross g fresh) s((i.castSucc,a),(Fin.last k,b)) = _
  rw [colorByBlocks_of_lt _ _ (Fin.castSucc_lt_last i)]
  simp [extendCross]

private theorem edges_extend_old {k : ℕ} (l : Fin k → Fin k)
    (g : Fin k → Bool → Fin k → Bool → Fin k) (fresh : Fin k × Bool → Fin (k+1))
    (M : Finset (Sym2 (Fin k × Bool))) (q : Fin (k+1)) :
    edges (M.map (embedVertex k).sym2Map) (colorByBlocks (extendLabel l) (extendCross g fresh)) q =
      Fin.lastCases 0 (edges M (colorByBlocks l g)) q := by
  unfold edges
  rw [filter_map, card_map]
  have H : M.filter ((fun e => colorByBlocks (extendLabel l) (extendCross g fresh) e = q) ∘
      (embedVertex k).sym2Map) =
      M.filter (fun e => (colorByBlocks l g e).castSucc = q) := by
    ext e
    simp only [mem_filter, Function.comp_apply, color_extend_old]
  rw [H]
  induction q using Fin.lastCases with
  | last =>
    have H : (M.filter fun x => (colorByBlocks l g x).castSucc = Fin.last k) = ∅ := by
      ext x
      simp [Fin.castSucc_ne_last]
    simp only [H, card_empty, Fin.lastCases_last]
  | cast q => simp [Fin.castSucc_inj]

private theorem extendMatching_perfect {k : ℕ} {M : Finset (Sym2 (Fin k × Bool))}
    (hM : Perfect M) :
    Perfect (insert (block (Fin.last k)) (M.map (embedVertex k).sym2Map)) := by
  have hn (v : Bool) : ∀ e ∈ M.map (embedVertex k).sym2Map, (Fin.last k,v) ∉ e := by
    intro e he
    obtain ⟨e,_,rfl⟩ := mem_map.mp he
    induction e using Sym2.inductionOn with
    | hf a b =>
      rcases a with ⟨i,a⟩
      rcases b with ⟨j,b⟩
      change (Fin.last k,v) ∉ s((i.castSucc,a),(j.castSucc,b))
      simp [Sym2.mem_iff, Ne.symm (Fin.castSucc_ne_last _)]
  have hblock (v : Bool) : (Fin.last k,v) ∈ block (Fin.last k) := by cases v <;> simp [block]
  have hnot (i : Fin k) (a : Bool) : (i.castSucc,a) ∉ block (Fin.last k) := by
    simp [block, Sym2.mem_iff, Fin.castSucc_ne_last]
  constructor
  · intro e he
    rcases mem_insert.mp he with rfl | he
    · simp [block, Sym2.mk_isDiag_iff]
    · obtain ⟨z,hz,rfl⟩ := mem_map.mp he
      exact fun hd => hM.1 z hz ((Sym2.isDiag_map (embedVertex k).injective).mp hd)
  · rintro ⟨i,a⟩
    induction i using Fin.lastCases with
    | last =>
      refine ⟨block (Fin.last k), ⟨mem_insert_self _ _,hblock a⟩, ?_⟩
      rintro z ⟨hz,hv⟩
      rcases mem_insert.mp hz with rfl | hz
      · rfl
      · exact (hn a z hz hv).elim
    | cast i =>
      obtain ⟨e,⟨he,hv⟩,hu⟩ := hM.2 (i,a)
      refine ⟨(embedVertex k).sym2Map e, ⟨mem_insert_of_mem (mem_map.mpr ⟨e,he,rfl⟩), ?_⟩, ?_⟩
      · exact Sym2.mem_map.mpr ⟨(i,a),hv,rfl⟩
      · rintro z ⟨hz,hzv⟩
        rcases mem_insert.mp hz with rfl | hz
        · exact (hnot i a hzv).elim
        · obtain ⟨x,hx,rfl⟩ := mem_map.mp hz
          congr 1
          obtain ⟨u,hum,huv⟩ := Sym2.mem_map.mp hzv
          change embedVertex k u = embedVertex k (i,a) at huv
          have H := (embedVertex k).injective huv
          exact hu x ⟨hx,H ▸ hum⟩


private def slotCode (q : ℕ) : ℕ :=
  if q = 0 then 0 else if q = 1 then 8 else if q = 2 then 1
  else if q = 3 then 2 else if q = 4 then 3 else 2*q

private theorem slotCode_injective : Function.Injective slotCode := by
  intro a b h
  unfold slotCode at h
  split_ifs at h <;> omega

private def slot {k : ℕ} (hk : 5 ≤ k) (q : Fin k) : Fin k × Bool :=
  (⟨slotCode q.val / 2, by
    have hq := q.isLt
    unfold slotCode
    split_ifs <;> omega⟩,
    slotCode q.val % 2 == 1)

private theorem slot_injective {k : ℕ} (hk : 5 ≤ k) : Function.Injective (slot hk) := by
  intro i j h
  have hdiv : slotCode i.val / 2 = slotCode j.val / 2 := congrArg (fun p => p.1.val) h
  have hmod : (slotCode i.val % 2 == 1) = (slotCode j.val % 2 == 1) := congrArg Prod.snd h
  apply Fin.ext
  apply slotCode_injective
  have H : slotCode i.val % 2 = 1 ↔ slotCode j.val % 2 = 1 := by
    simpa using congrArg (fun b : Bool => b = true) hmod
  omega

private noncomputable def allocate {k : ℕ} (hk : 5 ≤ k) (p : Fin k × Bool) : Fin (k+1) := by
  classical
  exact if h : ∃ q, slot hk q = p then (Classical.choose h).castSucc else Fin.last k

private theorem allocate_eq_old {k : ℕ} (hk : 5 ≤ k) (p : Fin k × Bool) (q : Fin k) :
    allocate hk p = q.castSucc ↔ slot hk q = p := by
  classical
  unfold allocate
  split_ifs with h
  · rw [Fin.castSucc_inj]
    constructor
    · rintro rfl
      exact Classical.choose_spec h
    · intro H
      exact slot_injective hk ((Classical.choose_spec h).trans H.symm)
  · have hl : Fin.last k ≠ q.castSucc := Ne.symm (Fin.castSucc_ne_last q)
    exact iff_of_false hl (fun h' => h ⟨q,h'⟩)

private theorem allocate_old_count {k : ℕ} (hk : 5 ≤ k) (q : Fin k) :
    (univ.filter fun p => allocate hk p = q.castSucc).card = 1 := by
  have H : (univ.filter fun p => allocate hk p = q.castSucc) = {slot hk q} := by
    ext p
    simp only [mem_filter, mem_univ, true_and, allocate_eq_old, mem_singleton]
    exact eq_comm
  rw [H, card_singleton]

private theorem allocate_last_count {k : ℕ} (hk : 5 ≤ k) :
    (univ.filter fun p => allocate hk p = Fin.last k).card = k := by
  have h := card_eq_sum_card_fiberwise (s := (univ : Finset (Fin k × Bool)))
    (t := (univ : Finset (Fin (k+1)))) (f := allocate hk) (by simp)
  rw [Fin.sum_univ_castSucc] at h
  simp only [allocate_old_count, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
    Fintype.card_prod, Fintype.card_bool] at h
  omega

private theorem allocate_surplus_safe {k : ℕ} (hk : 5 ≤ k) (p : Fin k × Bool)
    (hp : p.1.val < 2) :
    allocate hk p ≠ (⟨1, by omega⟩ : Fin k).castSucc ∧ allocate hk p ≠ Fin.last k := by
  let d : Fin k := ⟨1, by omega⟩
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have H := (allocate_eq_old hk p d).mp h
    have hv : (slot hk d).1.val = p.1.val := congrArg (fun q => q.1.val) H
    have hvd : (slot hk d).1.val = 4 := by norm_num [slot, slotCode, d]
    omega
  · rcases p with ⟨i,a⟩
    have hi : i.val = 0 ∨ i.val = 1 := by change i.val < 2 at hp; omega
    have H : ∃ q : Fin k, slot hk q = (i,a) := by
      rcases hi with h0 | h1
      · cases a
        · refine ⟨⟨0, by omega⟩, Prod.ext (Fin.ext ?_) (by norm_num [slot, slotCode])⟩
          simpa [slot, slotCode] using h0.symm
        · refine ⟨⟨2, by omega⟩, Prod.ext (Fin.ext ?_) (by norm_num [slot, slotCode])⟩
          simpa [slot, slotCode] using h0.symm
      · cases a
        · refine ⟨⟨3, by omega⟩, Prod.ext (Fin.ext ?_) (by norm_num [slot, slotCode])⟩
          simpa [slot, slotCode] using h1.symm
        · refine ⟨⟨4, by omega⟩, Prod.ext (Fin.ext ?_) (by norm_num [slot, slotCode])⟩
          simpa [slot, slotCode] using h1.symm
    obtain ⟨q,hq⟩ := H
    exact Fin.castSucc_ne_last q (((allocate_eq_old hk (i,a) q).mpr hq).symm.trans h)

private theorem edges_extend_cross {k : ℕ} (l : Fin k → Fin k)
    (g : Fin k → Bool → Fin k → Bool → Fin k) (fresh : Fin k × Bool → Fin (k+1))
    (q : Fin (k+1)) :
    edges (crossNew k) (colorByBlocks (extendLabel l) (extendCross g fresh)) q =
      (univ.filter fun p => fresh p = q).card * 2 := by
  unfold edges crossNew
  rw [filter_map, card_map]
  have F : (((univ : Finset (Fin k × Bool)).filter fun p => fresh p = q) ×ˢ (univ : Finset Bool)).card =
      (univ.filter fun p => fresh p = q).card * 2 := by simp [card_product]
  rw [← F]
  let changeParity (p : (Fin k × Bool) × Bool) := ((p.1.1, p.1.2 != p.2),p.1.2)
  apply card_bij (fun p _ => changeParity p)
  · rintro ⟨⟨i,a⟩,b⟩ hp
    simp only [mem_filter, mem_univ, true_and, Function.comp_apply] at hp
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, (color_extend_cross l g fresh i a b).symm ▸ hp⟩,
      mem_univ _⟩
  · rintro ⟨⟨i,a⟩,b⟩ _ ⟨⟨j,c⟩,d⟩ _ hp
    simp only [changeParity, Prod.mk.injEq] at hp ⊢
    obtain ⟨⟨rfl,he⟩,rfl⟩ := hp
    exact ⟨⟨rfl,rfl⟩, by cases a <;> cases b <;> cases d <;> simp_all⟩
  · rintro ⟨⟨i,t⟩,a⟩ hp
    have h := (mem_filter.mp (mem_product.mp hp).1).2
    have par : (a != (a != t)) = t := by cases a <;> cases t <;> rfl
    refine ⟨((i,a), a != t), ?_, by simp [changeParity, par]⟩
    simp only [mem_filter, mem_univ, true_and, Function.comp_apply, color_extend_cross, par]
    exact h

private theorem edges_insert_fresh {V C : Type*} [DecidableEq V] [DecidableEq C]
    (M : Finset (Sym2 V)) (e : Sym2 V) (he : e ∉ M)
    (c : Sym2 V → C) (q : C) :
    edges (insert e M) c q = edges M c q + if c e = q then 1 else 0 := by
  unfold edges
  rw [filter_insert]
  split_ifs
  · rw [card_insert_of_notMem fun h => he (mem_filter.mp h).1]
  · rw [add_zero]

private theorem balance_extend {k : ℕ} (hk : 5 ≤ k) (l : Fin k → Fin k)
    (g : Fin k → Bool → Fin k → Bool → Fin k) (hb : Balanced 1 (colorByBlocks l g)) :
    Balanced 1 (colorByBlocks (extendLabel l) (extendCross g (allocate hk))) := by
  intro q
  let c := colorByBlocks (extendLabel l) (extendCross g (allocate hk))
  let old := (host : Finset (Sym2 (Fin k × Bool))).map (embedVertex k).sym2Map
  have hOldNew : Disjoint old (crossNew k) := old_cross_disjoint k _
  have hLast : block (Fin.last k) ∉ old ∪ crossNew k := by
    simp only [mem_union, not_or]
    exact ⟨last_not_old k _, last_not_cross k⟩
  have hU : edges (old ∪ crossNew k) c q = edges old c q + edges (crossNew k) c q := by
    unfold edges
    rw [filter_union, card_union_of_disjoint]
    exact hOldNew.mono (filter_subset _ _) (filter_subset _ _)
  change edges host c q = _
  rw [host_succ]
  change edges ((old ∪ crossNew k) ∪ {block (Fin.last k)}) c q = _
  rw [union_comm, singleton_union, edges_insert_fresh _ _ hLast, hU]
  unfold old c
  rw [edges_extend_old, edges_extend_cross, colorByBlocks_block]
  induction q using Fin.lastCases with
  | last =>
    rw [allocate_last_count hk]
    simp [extendLabel, Fintype.card_prod]
    omega
  | cast q =>
    rw [allocate_old_count]
    have h := hb q
    unfold Balanced at hb
    dsimp [extendLabel] at h ⊢
    simp only [Fin.lastCases_castSucc, Fin.lastCases_last, Ne.symm (Fin.castSucc_ne_last q),
      ↓reduceIte, add_zero, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, one_mul] at h ⊢
    omega


private def shifted {C : Type*} [DecidableEq C] (v : C → ℤ) (i j a b : C) (q : C) : ℤ :=
  v q - (if q = i then 1 else 0) - (if q = j then 1 else 0) +
    (if q = a then 1 else 0) + (if q = b then 1 else 0)

private def profile {C : Type*} [DecidableEq C] (s d : C) (q : C) : ℤ :=
  (if q = s then 1 else 0) - (if q = d then 1 else 0)

private theorem profile_sum (s d : C) : ∑ q, profile s d q = 0 := by
  unfold profile
  rw [sum_sub_distrib]
  simp

private theorem sum_abs_gt_two_of_two {f : C → ℤ} (hf : ∑ i, f i = 0)
    {i j : C} (hij : i ≠ j) (hi : 0 < f i) (hj : 0 < f j) : 2 < ∑ q, |f q| := by
  have hpoint (z : ℤ) : |z| = 2 * max z 0 - z := by
    by_cases h : 0 ≤ z
    · rw [abs_of_nonneg h, max_eq_left h]
      omega
    · rw [abs_of_nonpos (by omega), max_eq_right (by omega)]
      omega
  rw [show ∑ q, |f q| = 2 * ∑ q, max (f q) 0 by
    simp_rw [hpoint]
    rw [sum_sub_distrib, ← mul_sum, hf, sub_zero]]
  have hs : (∑ q ∈ ({i,j} : Finset C), max (f q) 0) ≤ ∑ q, max (f q) 0 :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => le_max_right _ _)
  rw [sum_insert (by simp [hij]), sum_singleton, max_eq_left (le_of_lt hi),
    max_eq_left (le_of_lt hj)] at hs
  omega

private theorem new_swap_strict (s d w e a : C)
    (hsd : s ≠ d) (hsw : s ≠ w) (hdw : d ≠ w) (hed : e ≠ d) (hew : e ≠ w)
    (hsafe : e = s → a ≠ d ∧ a ≠ w) :
    2 < ∑ q, |shifted (profile s d) e w a a q| := by
  have hz : ∑ q, shifted (profile s d) e w a a q = 0 :=
    sum_shift_eq_zero (profile_sum s d) e w a a
  by_cases he : e = s
  · obtain ⟨had,haw⟩ := hsafe he
    apply large_coordinate_strict hz (i := a)
    simp only [shifted, profile, he, had, haw, ↓reduceIte, sub_zero]
    split_ifs <;> omega
  · by_cases ha : a = s
    · apply large_coordinate_strict hz (i := s)
      simp [shifted, profile, Ne.symm he, hsd, hsw, ha]
    · apply sum_abs_gt_two_of_two hz (Ne.symm ha)
      · simp [shifted, profile, Ne.symm he, hsd, hsw, Ne.symm ha]
      · simp only [shifted, profile, ha, ↓reduceIte, zero_sub]
        by_cases had : a = d
        · subst a
          simp [Ne.symm hed, hdw]
        · by_cases hae : a = e
          · subst a
            simp [hed, hew]
          · by_cases haw : a = w
            · subst a
              simp [Ne.symm hew, Ne.symm hdw]
            · simp [had, hae, haw]

private theorem strict_block_formula {m : ℕ} (l : Fin m → C)
    (g : Fin m → Bool → Fin m → Bool → C) (n : ℕ) (hs : Strict n (blocks m) (colorByBlocks l g))
    {i j : Fin m} (hij : i < j) (a b : Bool) :
    let c := colorByBlocks l g
    score n (blocks m) c <
      ∑ q, |shifted (dev n (blocks m) c) (l i) (l j) (g i (!a) j (!b)) (g i a j b) q| := by
  let u := (i,a)
  let v := (i,!a)
  let x := (j,b)
  let y := (j,!b)
  have h₁ : s(u,v) = block i := by cases a <;> simp [u,v,block,Sym2.eq_swap]
  have h₂ : s(x,y) = block j := by cases b <;> simp [x,y,block,Sym2.eq_swap]
  have hu : s(u,v) ∈ blocks m := (mem_blocks_iff _).mpr ⟨i,h₁.symm⟩
  have hx : s(x,y) ∈ blocks m := (mem_blocks_iff _).mpr ⟨j,h₂.symm⟩
  have hn : s(u,v) ≠ s(x,y) := by
    rw [h₁,h₂]
    exact fun h => (ne_of_lt hij) (block_injective m h)
  have H := hs u v x y hu hx hn
  unfold score at H
  simp_rw [dev_swap (perfect_blocks m) hu hx hn, h₁, h₂, colorByBlocks_block] at H
  change _ < ∑ q, |shifted _ _ _ _ _ q|
  simpa only [u,v,x,y, colorByBlocks_of_lt l g hij, score, shifted] using H

private theorem extend_plainLabel {k : ℕ} (s d : Fin k) :
    extendLabel (plainLabel s d) = plainLabel s.castSucc d.castSucc := by
  funext i
  induction i using Fin.lastCases with
  | last => simp [extendLabel, plainLabel, Ne.symm (Fin.castSucc_ne_last d)]
  | cast i => simp [extendLabel, plainLabel, apply_ite Fin.castSucc]

private theorem extend_comparison {k : ℕ} (l : Fin k → Fin k)
    (g : Fin k → Bool → Fin k → Bool → Fin k) (fresh : Fin k × Bool → Fin (k+1))
    {M : Finset (Sym2 (Fin k × Bool))} (hM : Perfect M)
    (hzero : score 1 M (colorByBlocks l g) = 0) :
    let N := insert (block (Fin.last k)) (M.map (embedVertex k).sym2Map)
    Perfect N ∧ score 1 N (colorByBlocks (extendLabel l) (extendCross g fresh)) = 0 := by
  refine ⟨extendMatching_perfect hM, ?_⟩
  have hh (q : Fin k) : dev 1 M (colorByBlocks l g) q = 0 := by
    have H := single_le_sum (s := (univ : Finset (Fin k)))
      (f := fun q => |dev 1 M (colorByBlocks l g) q|) (fun _ _ => abs_nonneg _) (mem_univ q)
    have H' := abs_nonneg (dev 1 M (colorByBlocks l g) q)
    unfold score at hzero
    rw [hzero] at H
    exact abs_eq_zero.mp (le_antisymm H H')
  unfold score
  apply sum_eq_zero
  intro q _
  rw [abs_eq_zero]
  unfold dev
  rw [edges_insert_fresh _ _ (last_not_old k M), edges_extend_old, colorByBlocks_block]
  induction q using Fin.lastCases with
  | last => simp [extendLabel]
  | cast q =>
    have h := hh q
    unfold dev at h
    simpa [extendLabel, Ne.symm (Fin.castSucc_ne_last q)] using h

private theorem strict_extend {k : ℕ} (hk : 5 ≤ k) (s d : Fin k)
    (hsv : s.val = 0) (hdv : d.val = 1) (hsd : s ≠ d)
    (g : Fin k → Bool → Fin k → Bool → Fin k)
    (hs : Strict 1 (blocks k) (colorByBlocks (plainLabel s d) g)) :
    Strict 1 (blocks (k+1))
      (colorByBlocks (extendLabel (plainLabel s d)) (extendCross g (allocate hk))) := by
  let l := plainLabel s d
  let c := colorByBlocks l g
  let fresh := allocate hk
  let l' := extendLabel l
  let g' := extendCross g fresh
  let c' := colorByBlocks l' g'
  let s' := s.castSucc
  let d' := d.castSucc
  let w := Fin.last k
  have hs'd' : s' ≠ d' := fun h => hsd (Fin.castSucc_inj.mp h)
  have hprof (q : Fin k) : dev 1 (blocks k) c q = profile s d q := by
    rw [dev_blocks]
    exact dev_plainLabel hsd q
  have hprof' (q : Fin (k+1)) : dev 1 (blocks (k+1)) c' q = profile s' d' q := by
    change dev 1 (blocks (k+1)) (colorByBlocks (extendLabel (plainLabel s d)) g') q = _
    rw [extend_plainLabel, dev_blocks]
    exact dev_plainLabel hs'd' q
  have hscore := score_profile c 1 hsd hprof
  have hscore' := score_profile c' 1 hs'd' hprof'
  apply strict_blocks l' g' 1
  intro i j hij a b
  change score 1 (blocks (k+1)) c' <
    ∑ q, |shifted (dev 1 (blocks (k+1)) c') (l' i) (l' j) (g' i (!a) j (!b)) (g' i a j b) q|
  rw [hscore']
  rw [show dev 1 (blocks (k+1)) c' = profile s' d' from funext hprof']
  induction i using Fin.lastCases with
  | last => exact (not_lt_of_ge (Fin.le_last j) hij).elim
  | cast i =>
    induction j using Fin.lastCases with
    | cast j =>
      have H := strict_block_formula l g 1 hs (show i < j from hij) a b
      change score 1 (blocks k) c <
        ∑ q, |shifted (dev 1 (blocks k) c) (l i) (l j) (g i (!a) j (!b)) (g i a j b) q| at H
      rw [hscore] at H
      rw [show dev 1 (blocks k) c = profile s d from funext hprof] at H
      rw [Fin.sum_univ_castSucc]
      have hzero : shifted (profile s' d') (l' i.castSucc) (l' j.castSucc)
          (g' i.castSucc (!a) j.castSucc (!b)) (g' i.castSucc a j.castSucc b) w = 0 := by
        simp [l',g',extendLabel,extendCross,w,profile,shifted,s',d',
          Ne.symm (Fin.castSucc_ne_last _)]
      rw [hzero, abs_zero, add_zero]
      have eq_old (q : Fin k) : shifted (profile s' d') (l' i.castSucc) (l' j.castSucc)
          (g' i.castSucc (!a) j.castSucc (!b)) (g' i.castSucc a j.castSucc b) q.castSucc =
          shifted (profile s d) (l i) (l j) (g i (!a) j (!b)) (g i a j b) q := by
        simp [l',g',extendLabel,extendCross,profile,shifted,s',d']
      simpa only [eq_old] using H
    | last =>
      have hpar : ((!a) != (!b)) = (a != b) := by cases a <;> cases b <;> rfl
      simp only [l',g',extendLabel,extendCross,Fin.lastCases_castSucc,Fin.lastCases_last,hpar]
      refine new_swap_strict s' d' w (l i).castSucc (fresh (i,a != b)) hs'd'
        (Fin.castSucc_ne_last _) (Fin.castSucc_ne_last _) ?_ (Fin.castSucc_ne_last _) ?_
      · intro h
        have H : l i = d := Fin.castSucc_inj.mp h
        by_cases hi : i = d
        · exact hsd (by simpa [l,plainLabel,hi] using H)
        · simp [l, plainLabel, hi] at H
      · intro h
        have H : l i = s := Fin.castSucc_inj.mp h
        have hilt : i.val < 2 := by
          by_cases hi : i = d
          · rw [hi, hdv]
            decide
          · have hi' : i = s := by simpa [l,plainLabel,hi] using H
            rw [hi',hsv]
            decide
        have Hd : d = ⟨1, by omega⟩ := Fin.ext hdv
        simpa only [d', Hd] using allocate_surplus_safe hk (i,a != b) hilt

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
private theorem balanced_positive_witness (k : ℕ) (hk : 5 ≤ k) :
    ∃ (g : Fin k → Bool → Fin k → Bool → Fin k) (M : Finset (Sym2 (Fin k × Bool))),
      let s : Fin k := ⟨0, by omega⟩
      let d : Fin k := ⟨1, by omega⟩
      let c := colorByBlocks (plainLabel s d) g
      Balanced 1 c ∧ Strict 1 (blocks k) c ∧ Perfect M ∧ score 1 M c = 0 := by
  induction k, hk using Nat.le_induction with
  | base =>
    refine ⟨crossFive, comparisonFive, ?_, ?_, ?_, ?_⟩
    · change Balanced 1 colorFive
      unfold Balanced
      decide
    · apply strict_blocks (plainLabel 0 1) crossFive 1
      decide
    · have loops : ∀ e ∈ comparisonFive, ¬e.IsDiag := by decide
      have one : ∀ v : Fin 5 × Bool, (comparisonFive.filter fun e => v ∈ e).card = 1 := by decide
      refine ⟨loops, fun v => ?_⟩
      obtain ⟨e, he⟩ := card_eq_one.mp (one v)
      have H : ∀ z : Sym2 (Fin 5 × Bool), z ∈ comparisonFive ∧ v ∈ z ↔ z = e := by
        intro z
        exact (mem_filter (s := comparisonFive) (p := fun e => v ∈ e)).symm.trans
          (by rw [he, mem_singleton])
      exact ⟨e, (H e).mpr rfl, fun z hz => (H z).mp hz⟩
    · change score 1 comparisonFive colorFive = 0
      decide
  | succ k hk ih =>
    obtain ⟨g,M,hb,hs,hM,h0⟩ := ih
    let s : Fin k := ⟨0, by omega⟩
    let d : Fin k := ⟨1, by omega⟩
    have hsd : s ≠ d := fun h => Nat.zero_ne_one (congrArg Fin.val h)
    let l := plainLabel s d
    let fresh := allocate hk
    let N := insert (block (Fin.last k)) (M.map (embedVertex k).sym2Map)
    refine ⟨extendCross g fresh, N, ?_⟩
    have hb' := balance_extend hk l g hb
    have hs' := strict_extend hk s d rfl rfl hsd g hs
    have hN := extend_comparison l g fresh hM h0
    have h : extendLabel l = plainLabel s.castSucc d.castSucc := extend_plainLabel s d
    rw [h] at hb' hs' hN
    exact ⟨hb',hs',hN.1,hN.2⟩


set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
/-- The attainable maximum over positive target sizes, and the gap to an actual minimizer. -/
private theorem arbitraryHost (k : ℕ) (_hk : 0 < k) :
    (∀ (V : Type*) [DecidableEq V] [Fintype V] (n : ℕ), 0 < n →
      Fintype.card V = 2 * (k * n) →
      ∀ (c : Sym2 V → Fin k) (M : Finset (Sym2 V)), Perfect M → Strict n M c →
        score n M c ≤ (if k ≤ 2 then 0 else 2) ∧
          ∃ N : Finset (Sym2 V), Perfect N ∧
            (∀ P : Finset (Sym2 V), Perfect P → score n N c ≤ score n P c) ∧
            0 ≤ score n M c - score n N c ∧ score n M c - score n N c ≤ 2) ∧
    ∃ (n m : ℕ), 0 < n ∧ m = k * n ∧
      ∃ (c : Sym2 (Fin m × Bool) → Fin k) (M : Finset (Sym2 (Fin m × Bool))),
        Perfect M ∧ Strict n M c ∧ score n M c = if k ≤ 2 then 0 else 2 := by
  constructor
  · intro V _ _ n hn hV c M hM hs
    have hcard : Fintype.card V = 2 * (Fintype.card (Fin k) * n) := by simpa using hV
    refine ⟨by simpa using unrestricted_upper n hn hcard M c hM hs, ?_⟩
    classical
    have hex : ∃ i : ℕ, ∃ N : Finset (Sym2 V), Perfect N ∧ (score n N c).toNat = i :=
      ⟨_, M, hM, rfl⟩
    obtain ⟨N, hN, hscore⟩ := Nat.find_spec hex
    have hmin (P : Finset (Sym2 V)) (hP : Perfect P) : score n N c ≤ score n P c := by
      have h := Nat.find_min' hex ⟨P, hP, rfl⟩
      rw [← hscore] at h
      have hnN := score_nonneg n N c
      have hnP := score_nonneg n P c
      omega
    exact ⟨N, hN, hmin, sub_nonneg.mpr (hmin M hM), gap_upper n hn hcard M N c hM hs⟩
  · by_cases h3 : k = 3
    · subst k
      refine ⟨2, 6, by decide, rfl, colorByBlocks labelThree crossThree,
        blocks 6, perfect_blocks 6, ?_, ?_⟩
      · apply strict_blocks labelThree crossThree 2
        decide
      · decide
    · exact ⟨1, k, Nat.one_pos, (Nat.mul_one k).symm, unrestricted_attained k⟩

/-- A balanced host attains the strict local-to-global gap of two for every palette of size at
least five. The comparison matching is globally optimal because its score is zero. -/
private theorem sharpBalancedGap (k : ℕ) (hk : 5 ≤ k) :
    ∃ (c : Sym2 (Fin k × Bool) → Fin k) (M N : Finset (Sym2 (Fin k × Bool))),
      Balanced 1 c ∧ Perfect M ∧ Strict 1 M c ∧ score 1 M c = 2 ∧
        Perfect N ∧ score 1 N c = 0 := by
  obtain ⟨g, N, hb, hs, hN, hzero⟩ := balanced_positive_witness k hk
  let s : Fin k := ⟨0, by omega⟩
  let d : Fin k := ⟨1, by omega⟩
  let c := colorByBlocks (plainLabel s d) g
  have hsd : s ≠ d := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  have hz (q : Fin k) : dev 1 (blocks k) c q = profile s d q := by
    rw [dev_blocks]
    exact dev_plainLabel hsd q
  exact ⟨c, blocks k, N, hb, perfect_blocks k, hs, score_profile c 1 hsd hz, hN, hzero⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
/-- The exact maximum with the source paper's equal host colour counts. -/
private theorem balancedHost (k : ℕ) (hk : 0 < k) :
    (∀ (V : Type*) [DecidableEq V] [Fintype V] [Fintype (Sym2 V)] (n : ℕ), 0 < n →
      Fintype.card V = 2 * (k * n) →
      ∀ (c : Sym2 V → Fin k) (M : Finset (Sym2 V)), Perfect M → Strict n M c → Balanced n c →
        score n M c ≤ (if k ≤ 3 then 0 else 2)) ∧
    ∃ (n m : ℕ), 0 < n ∧ m = k * n ∧
      ∃ (c : Sym2 (Fin m × Bool) → Fin k) (M : Finset (Sym2 (Fin m × Bool))),
        Balanced n c ∧ Perfect M ∧ Strict n M c ∧ score n M c = if k ≤ 3 then 0 else 2 := by
  constructor
  · intro V _ _ _ n hn hV c M hM hs hb
    have hcard : Fintype.card V = 2 * (Fintype.card (Fin k) * n) := by simpa using hV
    simpa using balanced_upper n hn hcard M c hM hs hb
  · by_cases h3 : k ≤ 3
    · have hg (i j : Fin k) (a b : Bool) :
          rainbowCross i (!a) j (!b) = rainbowCross i a j b := by
        cases a <;> cases b <;> rfl
      obtain ⟨hs, hz⟩ := rainbow_witness k rainbowCross hg
      have hb : Balanced 1 (colorByBlocks id (@rainbowCross k)) := by
        have small : k = 1 ∨ k = 2 ∨ k = 3 := by omega
        rcases small with rfl | rfl | rfl <;> unfold Balanced <;> decide
      exact ⟨1, k, Nat.one_pos, (Nat.mul_one k).symm, _, blocks k, hb,
        perfect_blocks k, hs, by simpa only [h3, ite_true] using hz⟩
    · by_cases h4 : k = 4
      · subst k
        refine ⟨2, 8, by decide, rfl, colorFour, blocks 8, ?_, perfect_blocks 8, ?_, ?_⟩
        · unfold Balanced
          decide
        · apply strict_blocks labelFour crossFour 2
          decide
        · decide
      · have h5 : 5 ≤ k := by omega
        obtain ⟨c, M, _, hb, hM, hs, hscore, _, _⟩ := sharpBalancedGap k h5
        exact ⟨1, k, Nat.one_pos, (Nat.mul_one k).symm, c, M, hb, hM, hs,
          by simpa only [h3, ite_false] using hscore⟩

/-- The maximum strict one-swap score for both host readings of Hollom's question,
with attainment and the sharp gap from the optimum in the same colouring. -/
theorem result (k : ℕ) (hk : 0 < k) :
    ((∀ (V : Type*) [DecidableEq V] [Fintype V] (n : ℕ), 0 < n →
        Fintype.card V = 2 * (k * n) →
        ∀ (c : Sym2 V → Fin k) (M : Finset (Sym2 V)), Perfect M → Strict n M c →
          score n M c ≤ (if k ≤ 2 then 0 else 2) ∧
            ∃ N : Finset (Sym2 V), Perfect N ∧
              (∀ P : Finset (Sym2 V), Perfect P → score n N c ≤ score n P c) ∧
              0 ≤ score n M c - score n N c ∧ score n M c - score n N c ≤ 2) ∧
      ∃ (n m : ℕ), 0 < n ∧ m = k * n ∧
        ∃ (c : Sym2 (Fin m × Bool) → Fin k) (M : Finset (Sym2 (Fin m × Bool))),
          Perfect M ∧ Strict n M c ∧ score n M c = if k ≤ 2 then 0 else 2) ∧
    ((∀ (V : Type*) [DecidableEq V] [Fintype V] [Fintype (Sym2 V)] (n : ℕ), 0 < n →
        Fintype.card V = 2 * (k * n) →
        ∀ (c : Sym2 V → Fin k) (M : Finset (Sym2 V)), Perfect M → Strict n M c → Balanced n c →
          score n M c ≤ (if k ≤ 3 then 0 else 2)) ∧
      ∃ (n m : ℕ), 0 < n ∧ m = k * n ∧
        ∃ (c : Sym2 (Fin m × Bool) → Fin k) (M : Finset (Sym2 (Fin m × Bool))),
          Balanced n c ∧ Perfect M ∧ Strict n M c ∧ score n M c = if k ≤ 3 then 0 else 2) ∧
    (5 ≤ k →
      ∃ (c : Sym2 (Fin k × Bool) → Fin k) (M N : Finset (Sym2 (Fin k × Bool))),
        Balanced 1 c ∧ Perfect M ∧ Strict 1 M c ∧ score 1 M c = 2 ∧
          Perfect N ∧ score 1 N c = 0) :=
  ⟨arbitraryHost k hk, balancedHost k hk, sharpBalancedGap k⟩

end D5.S3.Combinatorics.PerfectMatchings.HollomSwap
