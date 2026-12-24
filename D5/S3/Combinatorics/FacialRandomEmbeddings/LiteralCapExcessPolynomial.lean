/- GID: D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralCapExcessPolynomial
   generality: I
   mirror-B: D5/B/S3/Combinatorics/FacialRandomEmbeddings/LiteralCapExcessPolynomial
   mirror-E: none(waiver:literal-signed-word-excess)
   anchors: []
   utility: none
   digest: Direct product excess polynomials for both original signed-word fibres. -/
import D5.S3.Combinatorics.FacialRandomEmbeddings.LiteralCollisionCountGain
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Sum

namespace ActualDiamondDecoder
open scoped BigOperators
open Polynomial DiamondExterior DiamondLiteralPartition DiamondDirectedJoin
open DiamondCapOwnedMarkGluing.CyclicFlags DiamondCapLabelledDeficit
open UniformFibreDecoder
noncomputable section

def flagExcess (a : Fin 64) : ℕ := mark a-1

def flagFibre (wantCap collisionFree : Bool) : Finset (Fin 64) :=
   Finset.univ.filter fun w =>
     (decide (returnType w=2)=wantCap) ∧ (collisionFree=true → mark w=1 ∨ mark w=2)

private theorem mark_bound (w : Fin 64) : mark w≤6 := by
  unfold mark ownedMarkCount
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin 6)

private theorem mark_table (t : Kind) (d : Fin 7) :
    (Finset.univ.filter fun w : Fin 64=>returnType w=t ∧ mark w=d.val).card =
      if t=2 then (if d.val=1 then 18 else 0)
      else if d.val=1 then 7 else if d.val=2 then 4 else if d.val=3 then 8 else if d.val=6 then 4 else 0 := by
  have h := DiamondLiteralMarkTable.inventory_of_exterior t 2 [] d
  dsimp only at h
  have hk : encoded (caps ([(2 : Fin 64)].map returnType))
      (swaps ([(2 : Fin 64)].map returnType))=2 := by decide
  have hr (w : Fin 64) : ownedMarkCount w (rawConsWord 2 [])=mark w := by
    simpa only [hk,mark] using ownedMarkCountExact w 2 []
  simp only [hr,hk] at h
  rw [h]
  fin_cases t <;> fin_cases d <;> decide

theorem mark_pos (w : Fin 64) : 1≤mark w := by
  by_contra hn
  have hz : mark w=0 := by omega
  have h := mark_table (returnType w) 0
  have hzero : (Finset.univ.filter (fun a : Fin 64=>returnType a=returnType w ∧ mark a=0)).card=0 := by
    simpa using h
  have hmem : w∈Finset.univ.filter (fun a : Fin 64=>returnType a=returnType w ∧ mark a=0) := by simp [hz]
  have hcard := Finset.card_pos.mpr ⟨w,hmem⟩
  exact (Nat.ne_of_gt hcard) hzero

private theorem local_type_excess (t : Kind) (cf : Bool) :
    (∑ w∈Finset.univ.filter (fun w : Fin 64=>returnType w=t ∧ (cf=true → mark w=1 ∨ mark w=2)),
      (X : ℕ[X])^flagExcess w) =
    if t=2 then 18 else if cf=true then 7+4*X else 7+4*X+8*X^2+4*X^5 := by
  classical
  let f := Finset.univ.filter (fun w : Fin 64=>returnType w=t ∧ (cf=true → mark w=1 ∨ mark w=2))
  let d (w : Fin 64) : Fin 7 := ⟨mark w,Nat.lt_succ_of_le (mark_bound w)⟩
  change (∑ w∈f,(X : ℕ[X])^flagExcess w)=_
  calc
    _ = ∑ j : Fin 7, ∑ w∈f with d w=j, (X : ℕ[X])^(j.val-1) := by
      simpa [d,flagExcess] using (Finset.sum_fiberwise' f d (fun j=>(X : ℕ[X])^(j.val-1))).symm
    _ = _ := by
      have ht (j : Fin 7) : (f.filter (fun w=>d w=j)).card =
          if cf=true ∧ j.val≠1 ∧ j.val≠2 then 0 else
          (Finset.univ.filter fun w : Fin 64=>returnType w=t ∧ mark w=j.val).card := by
        by_cases hj : cf=true ∧ j.val≠1 ∧ j.val≠2
        · rw [ite_eq_left hj]
          apply Finset.card_eq_zero.mpr
          ext w
          simp only [f,Finset.mem_filter,Finset.mem_univ,true_and,Finset.notMem_empty,iff_false]
          intro hw
          have hval : mark w=j.val := congrArg Fin.val hw.2
          have hh := hw.1.2 hj.1
          omega
        · rw [ite_eq_right hj]
          congr 1
          ext w
          simp only [f,Finset.mem_filter,Finset.mem_univ,true_and]
          constructor
          · intro hw
            exact ⟨hw.1.1,congrArg Fin.val hw.2⟩
          · intro hw
            refine ⟨⟨hw.1,?_⟩,Fin.ext hw.2⟩
            intro hcf
            have h := not_and.mp hj hcf
            omega
      simp only [Finset.sum_const,nsmul_eq_mul,ht,mark_table]
      fin_cases t <;> cases cf <;> norm_num [Fin.sum_univ_succ,Fin.val_succ]
      all_goals ring

theorem local_flag_excess (cap cf : Bool) :
    (∑ w∈flagFibre cap cf,(X : ℕ[X])^flagExcess w) =
    if cap=true then 18 else if cf=true then 14+8*X else 14+8*X+16*X^2+8*X^5 := by
  classical
  cases cap
  · have hf : flagFibre false cf =
        (Finset.univ.filter (fun w : Fin 64=>returnType w=0 ∧ (cf=true → mark w=1 ∨ mark w=2))) ∪
        (Finset.univ.filter (fun w : Fin 64=>returnType w=1 ∧ (cf=true → mark w=1 ∨ mark w=2))) := by
      ext w
      simp only [flagFibre,Finset.mem_filter,Finset.mem_union,Finset.mem_univ,true_and,decide_eq_false_iff_not]
      generalize returnType w=t
      fin_cases t <;> simp
    have hd : Disjoint
        (Finset.univ.filter fun w : Fin 64=>returnType w=0 ∧ (cf=true → mark w=1 ∨ mark w=2))
        (Finset.univ.filter fun w : Fin 64=>returnType w=1 ∧ (cf=true → mark w=1 ∨ mark w=2)) := by
      rw [Finset.disjoint_left]
      intro w h0 h1
      have hh : (0:Fin 3)=1 := ((Finset.mem_filter.mp h0).2.1).symm.trans (Finset.mem_filter.mp h1).2.1
      exact (by decide : (0:Fin 3)≠1) hh
    rw [hf,Finset.sum_union hd,local_type_excess,local_type_excess]
    norm_num
    cases cf <;> simp <;> ring
  · simpa only [flagFibre,decide_eq_true_eq,ite_true] using local_type_excess (2:Kind) cf

#print axioms mark_pos
#print axioms local_flag_excess
end
end ActualDiamondDecoder

namespace ActualDiamondDecoder
open scoped BigOperators
open Polynomial DiamondExterior DiamondLiteralPartition DiamondDirectedJoin
open DiamondCapOwnedMarkGluing.CyclicFlags DiamondCapLabelledDeficit
open UniformFibreDecoder
noncomputable section

def excessPolynomial {n : ℕ} (A : Finset (Fin (n+2))) (cf : Bool) : ℕ[X] :=
  ∑ w ∈ Fintype.piFinset (fun i=>flagFibre (decide (i∈A)) cf),
    (X : ℕ[X])^(∑ i,flagExcess (w i))

/-- The exact excess polynomial for a prescribed original cap mask, with
the collision-free switch selecting the actual mark-one/two subfibre. -/
theorem excessPolynomial_factor {n : ℕ} (A : Finset (Fin (n+2))) (cf : Bool) :
    excessPolynomial A cf =
      18^A.card*(if cf=true then 14+8*X else 14+8*X+16*X^2+8*X^5)^(n+2-A.card) := by
  classical
  unfold excessPolynomial
  simp_rw [←Finset.prod_pow_eq_pow_sum]
  rw [←Finset.prod_univ_sum (fun i : Fin (n+2)=>flagFibre (decide (i∈A)) cf) (fun _ w=>(X : ℕ[X])^flagExcess w)]
  simp_rw [local_flag_excess,decide_eq_true_eq]
  rw [Finset.prod_ite]
  simp only [Finset.prod_const,Finset.filter_mem_eq_inter,Finset.univ_inter]
  congr 2
  have he : (Finset.univ.filter (fun i : Fin (n+2)=>i∉A))=Finset.univ\A := by ext i; simp
  rw [he,Finset.card_sdiff_of_subset (Finset.subset_univ _)]
  simp

theorem sum_mark_eq_excess {n : ℕ} (w : Fin (n+2)→Fin 64) (h : 2≤(typePositions w 2).card) :
    literalOwnedMarkTotal w=n+2+∑ i,flagExcess (w i) := by
  unfold literalOwnedMarkTotal
  simp_rw [cyclic_ownedMarkCount_of_two_caps w _ h]
  change (∑ i,mark (w i))=n+2+∑ i,flagExcess (w i)
  have hh (i : Fin (n+2)) : mark (w i)=1+flagExcess (w i) := by
    have h := mark_pos (w i)
    unfold flagExcess
    omega
  simp_rw [hh,Finset.sum_add_distrib]
  simp

/-- The coefficient counts actual signed words, not artificial
independent flags: two or more pinned caps justify the literal sum. -/
theorem excessPolynomial_card {n : ℕ} (R A : Finset (Fin (n+2))) (δ : ℕ) (cf : Bool)
    (hR : 2≤R.card) (hRA : R⊆A) :
    (excessPolynomial A cf).coeff δ =
      (fibre (if cf=true then collisionFree R δ else physical R δ)
        (fun w=>typePositions w 2) A).card := by
  classical
  unfold excessPolynomial
  rw [finsetSum_coeff]
  simp only [coeff_X_pow]
  rw [Finset.sum_boole]
  apply congrArg Finset.card
  ext w
  simp only [Finset.mem_filter,Fintype.mem_piFinset,flagFibre,Finset.mem_univ,true_and,
    decide_eq_decide]
  have ha : (∀ i,returnType (w i)=2 ↔ i∈A) ↔ typePositions w 2=A := by
    constructor
    · intro h
      ext i
      simpa [typePositions] using h i
    · intro h i
      rw [←h]
      simp [typePositions]
  constructor
  · intro hw
    have hA : typePositions w 2=A := ha.mp (fun i=>(hw.1 i).1)
    have hcap : 2≤(typePositions w 2).card := by rw [hA]; exact hR.trans (Finset.card_le_card hRA)
    have ht := sum_mark_eq_excess w hcap
    have hphys : w∈physical R δ := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,?_,?_⟩
      · rwa [hA]
      · omega
    cases cf
    · exact Finset.mem_filter.mpr ⟨hphys,hA⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hphys,fun i=>(hw.1 i).2 rfl⟩,hA⟩
  · intro hw
    have hp : w∈physical R δ ∧ typePositions w 2=A := by
      cases cf
      · exact Finset.mem_filter.mp hw
      · exact ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).1,(Finset.mem_filter.mp hw).2⟩
    have hA := hp.2
    have hcap : 2≤(typePositions w 2).card := by rw [hA]; exact hR.trans (Finset.card_le_card hRA)
    have ht := sum_mark_eq_excess w hcap
    have htot := (Finset.mem_filter.mp hp.1).2.2
    refine ⟨?_,by omega⟩
    intro i
    refine ⟨ha.mpr hA i,?_⟩
    intro hc
    subst cf
    exact (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2 i

#print axioms excessPolynomial_factor
#print axioms excessPolynomial_card
end
end ActualDiamondDecoder

namespace ActualDiamondDecoder
open scoped BigOperators
open Polynomial DiamondExterior DiamondLiteralPartition DiamondDirectedJoin
open DiamondCapOwnedMarkGluing.CyclicFlags DiamondCapLabelledDeficit
open UniformFibreDecoder
noncomputable section

def physicalSwitch {n : ℕ} (R : Finset (Fin (n+2))) (δ : ℕ) (cf : Bool) :=
  if cf=true then collisionFree R δ else physical R δ

theorem switched_pins {n : ℕ} (R : Finset (Fin (n+2))) (δ : ℕ) (cf : Bool)
    {w : Fin (n+2)→Fin 64} (hw : w∈physicalSwitch R δ cf) :
    R⊆typePositions w 2 := by
  cases cf
  · exact (Finset.mem_filter.mp hw).2.1
  · exact (Finset.mem_filter.mp (Finset.mem_filter.mp hw).1).2.1

def noncapPoly (cf : Bool) : ℕ[X] :=
  if cf=true then 14+8*X else 14+8*X+16*X^2+8*X^5

theorem exact_mask_coeff {n : ℕ} (R A : Finset (Fin (n+2))) (δ : ℕ) (cf : Bool)
    (hR : 2≤R.card) (hRA : R⊆A) :
    (fibre (physicalSwitch R δ cf) (fun w=>typePositions w 2) A).card =
      18^A.card*((noncapPoly cf)^(n+2-A.card)).coeff δ := by
  unfold physicalSwitch noncapPoly
  rw [←excessPolynomial_card R A δ cf hR hRA,excessPolynomial_factor]
  change ((18:ℕ[X])^A.card*(noncapPoly cf)^(n+2-A.card)).coeff δ=_
  rw [←C_ofNat,←map_pow,coeff_C_mul]
  rfl

theorem cap_count_polynomial {n : ℕ} (R : Finset (Fin (n+2))) (δ j : ℕ) (cf : Bool)
    (hR : 2≤R.card) :
    (fibre (physicalSwitch R δ cf) capCount (R.card+j)).card =
      (n+2-R.card).choose j*18^(R.card+j)*
        ((noncapPoly cf)^(n+2-R.card-j)).coeff δ := by
  classical
  let S := physicalSwitch R δ cf
  let F := fibre S capCount (R.card+j)
  let extra (w : Fin (n+2)→Fin 64) := typePositions w 2\R
  let masks := (Finset.univ\R).powersetCard j
  have hmap (w : Fin (n+2)→Fin 64) (hw : w∈F) : extra w∈masks := by
    have hs : w∈S := (Finset.mem_filter.mp hw).1
    have hc : capCount w=R.card+j := (Finset.mem_filter.mp hw).2
    have hp := switched_pins R δ cf hs
    rw [Finset.mem_powersetCard]
    refine ⟨?_,?_⟩
    · intro i hi
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,(Finset.mem_sdiff.mp hi).2⟩
    · unfold extra
      rw [Finset.card_sdiff_of_subset hp]
      change capCount w-R.card=j
      omega
  have hsum := Finset.sum_fiberwise_of_maps_to (s:=F) (t:=masks) (g:=extra) hmap (fun _=> (1:ℕ))
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one] at hsum
  have hsumN : (∑ A∈masks,(F.filter (fun w=>extra w=A)).card)=F.card := by exact_mod_cast hsum
  change F.card=_
  rw [←hsumN]
  have hterm (A : Finset (Fin (n+2))) (hA : A∈masks) :
      (F.filter (fun w=>extra w=A)).card =
      18^(R.card+j)*((noncapPoly cf)^(n+2-R.card-j)).coeff δ := by
    have hAd := (Finset.mem_powersetCard.mp hA).1
    have hAc := (Finset.mem_powersetCard.mp hA).2
    have hd : Disjoint R A := by
      rw [Finset.disjoint_left]
      intro i hi hia
      exact (Finset.mem_sdiff.mp (hAd hia)).2 hi
    have hcard : (R∪A).card=R.card+j := by rw [Finset.card_union_of_disjoint hd,hAc]
    have hfi : F.filter (fun w=>extra w=A) = fibre S (fun w=>typePositions w 2) (R∪A) := by
      ext w
      constructor
      · intro hw
        obtain ⟨hf,he⟩ := Finset.mem_filter.mp hw
        have hs : w∈S := (Finset.mem_filter.mp hf).1
        have hp := switched_pins R δ cf hs
        exact Finset.mem_filter.mpr ⟨hs,by rw [←he]; exact (Finset.union_sdiff_of_subset hp).symm⟩
      · intro hw
        obtain ⟨hs,he⟩ := Finset.mem_filter.mp hw
        change typePositions w 2=R∪A at he
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hs,?_⟩,?_⟩
        · unfold capCount
          rw [he,hcard]
        · unfold extra
          rw [he]
          ext i
          simp only [Finset.mem_sdiff,Finset.mem_union]
          constructor
          · intro h
            exact h.1.resolve_left h.2
          · intro h
            exact ⟨Or.inr h,fun hi=>Finset.disjoint_left.mp hd hi h⟩
    rw [hfi,exact_mask_coeff R (R∪A) δ cf hR Finset.subset_union_left,hcard,Nat.sub_sub]
  rw [Finset.sum_congr rfl hterm,Finset.sum_const,nsmul_eq_mul]
  unfold masks
  rw [Finset.card_powersetCard,Finset.card_sdiff_of_subset (Finset.subset_univ _),Finset.card_univ,Fintype.card_fin]
  simp only [Nat.cast_id, Nat.mul_assoc]

#print axioms exact_mask_coeff
#print axioms cap_count_polynomial
end
end ActualDiamondDecoder

namespace ActualDiamondDecoder
open scoped BigOperators
open Polynomial UniformFibreDecoder
noncomputable section

/-- Exact coefficient of a two-term inventory. -/
theorem linear_inventory_coeff (a b l d : ℕ) :
    ((C a+C b*X : ℕ[X])^l).coeff d =
      l.choose d * b^d * a^(l-d) := by
  rw [add_comm,add_pow,finsetSum_coeff]
  have ht (i : ℕ) : (((C b*X : ℕ[X])^i * (C a)^(l-i) * ↑(l.choose i)).coeff d) =
      if d=i then l.choose i*b^i*a^(l-i) else 0 := by
    rw [mul_pow,←C_pow,←C_pow,←C_eq_natCast]
    simp only [Nat.cast_id]
    have h : C (b^i)*X^i*C (a^(l-i))*C (l.choose i) =
        C (l.choose i*b^i*a^(l-i))*X^i := by rw [C_mul,C_mul]; ring
    rw [h,coeff_C_mul,coeff_X_pow]
    split <;> simp_all
  simp_rw [ht]
  by_cases hd:d≤l
  · rw [Finset.sum_eq_single d]
    · simp
    · intro i hi hne; simp [Ne.symm hne]
    · intro hn; exact False.elim (hn (Finset.mem_range.mpr (by omega)))
  · rw [Nat.choose_eq_zero_of_lt (by omega : l<d),zero_mul,zero_mul]
    apply Finset.sum_eq_zero
    intro i hi
    have hne : d≠i := by have hi' := Finset.mem_range.mp hi; omega
    simp [hne]

/-- The actual collision-free cap count has a binomial profile in the
remaining mark-one positions. Its exact unnormalized mass is shown here. -/
theorem collision_count_closed {n : ℕ} (R : Finset (Fin (n+2))) (δ j : ℕ)
    (hR : 2≤R.card) :
    (fibre (collisionFree R δ) capCount (R.card+j)).card =
      (n+2-R.card).choose j*18^(R.card+j)*
      ((n+2-R.card-j).choose δ*8^δ*14^(n+2-R.card-j-δ)) := by
  have h := cap_count_polynomial R δ j true hR
  change (fibre (collisionFree R δ) capCount (R.card+j)).card =
      (n+2-R.card).choose j*18^(R.card+j)*((14+8*X : ℕ[X])^(n+2-R.card-j)).coeff δ at h
  rw [h,show (14+8*X : ℕ[X])=C 14+C 8*X by norm_num,linear_inventory_coeff]

#print axioms linear_inventory_coeff
#print axioms collision_count_closed
end
end ActualDiamondDecoder

namespace ActualDiamondDecoder
open scoped BigOperators
open Polynomial
noncomputable section

theorem shifted_inventory_coeff (a k l d : ℕ) (Q : ℕ[X]) :
    ((C a*X^k+Q)^l).coeff d =
      ∑ i∈Finset.range (l+1),
        if k*i≤d then l.choose i*a^i*(Q^(l-i)).coeff (d-k*i) else 0 := by
  rw [add_pow,finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro i hi
  rw [mul_pow,←C_pow,←pow_mul,←C_eq_natCast]
  simp only [Nat.cast_id]
  have h : C (a^i)*X^(k*i)*Q^(l-i)*C (l.choose i) =
      C (l.choose i*a^i)*(X^(k*i)*Q^(l-i)) := by rw [C_mul]; ring
  rw [h,coeff_C_mul,coeff_X_pow_mul']
  split <;> simp_all

/-- The two independent collision multiplicities mark-three and mark-six
are resolved exactly in the literal noncap coefficient. -/
theorem physical_inventory_expansion (l d : ℕ) :
    ((noncapPoly false)^l).coeff d =
      ∑ c∈Finset.range (l+1),
        if 5*c≤d then
         l.choose c*8^c*
            ∑ b∈Finset.range (l-c+1),
              if 2*b≤d-5*c then
                (l-c).choose b*16^b*((l-c-b).choose (d-5*c-2*b)*
                  8^(d-5*c-2*b)*14^(l-c-b-(d-5*c-2*b)))
              else 0
        else 0 := by
  have h1 : noncapPoly false=C 8*X^5+(C 16*X^2+(C 14+C 8*X)) := by
    simp [noncapPoly]
    ring
  rw [h1,shifted_inventory_coeff]
  apply Finset.sum_congr rfl
  intro c hc
  split
  · rw [shifted_inventory_coeff]
    congr 1
    apply Finset.sum_congr rfl
    intro b hb
    split
    · rw [linear_inventory_coeff]
    · rfl
  · rfl

#print axioms shifted_inventory_coeff
#print axioms physical_inventory_expansion
end
end ActualDiamondDecoder

namespace ActualDiamondDecoder
open scoped BigOperators
noncomputable section

def multinomial3 (l c b a : ℕ) : ℚ :=
  (l.choose c : ℚ) * ((l-c).choose b : ℚ) * ((l-c-b).choose a : ℚ)

/-- The multinomial bin coefficient changes by just one rational factor
when one noncap site is added. -/
theorem multinomial3_step (l c b a : ℕ) (h : c+b+a≤l) :
    multinomial3 l c b a * (l+1:ℚ) =
      multinomial3 (l+1) c b a * ((l+1:ℚ)-c-b-a) := by
  have hc : c≤l := by omega
  have hb : b≤l-c := by omega
  have ha : a≤l-c-b := by omega
  have h1 := congrArg (fun z : ℕ=>(z:ℚ)) (Nat.choose_mul_succ_eq l c)
  have h2 := congrArg (fun z : ℕ=>(z:ℚ)) (Nat.choose_mul_succ_eq (l-c) b)
  have h3 := congrArg (fun z : ℕ=>(z:ℚ)) (Nat.choose_mul_succ_eq (l-c-b) a)
  have hs1 : l-c+1=l+1-c := by omega
  have hs2 : l-c-b+1=l+1-c-b := by omega
  -- use casts of natural subtraction, preserving the literal choose indices
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub (show c≤l+1 by omega)] at h1
  simp only [Nat.cast_mul,hs1] at h2
  simp only [Nat.cast_mul,hs2] at h3
  have hcp : c≤l+1 := by omega
  have hbp : b≤l+1-c := by omega
  have hap : a≤l+1-c-b := by omega
  push_cast [hcp,hbp,hap] at h2 h3
  unfold multinomial3
  -- Three telescoping factors, no cancellation at a zero count.
  calc
    _ = ((l.choose c:ℚ)*(l+1))*((l-c).choose b:ℚ)*((l-c-b).choose a:ℚ) := by ring
    _ = _ := by
      rw [h1]
      calc
        _ = ((l+1).choose c:ℚ)*(((l-c).choose b:ℚ)*((l:ℚ)+1-c))*((l-c-b).choose a:ℚ) := by ring
        _ = _ := by
          have h2' : ((l-c).choose b:ℚ)*((l:ℚ)+1-c)=((l+1-c).choose b:ℚ)*((l:ℚ)+1-c-b) := by linarith only [h2]
          rw [h2']
          calc
            _ = ((l+1).choose c:ℚ)*((l+1-c).choose b:ℚ)*(((l-c-b).choose a:ℚ)*((l:ℚ)+1-c-b)) := by ring
            _ = _ := by
              have h3' : ((l-c-b).choose a:ℚ)*((l:ℚ)+1-c-b)=((l+1-c-b).choose a:ℚ)*((l:ℚ)+1-c-b-a) := by linarith only [h3]
              rw [h3']
              ring

def collision_ratio (l c b a δ : ℕ) : ℚ := multinomial3 l c b a / (l.choose δ:ℚ)

/-- Each fixed collision class has a decreasing relative likelihood as
the noncap carrier grows. The two inventory powers cancel exactly. -/
theorem collision_ratio_step (l c b a δ : ℕ) (h : c+b+a≤δ) (hd : δ≤l) :
    collision_ratio (l+1) c b a δ =
      collision_ratio l c b a δ * ((l+1:ℚ)-δ)/((l+1:ℚ)-c-b-a) := by
  have h1 := multinomial3_step l c b a (h.trans hd)
  have h2 := congrArg (fun z : ℕ=>(z:ℚ)) (Nat.choose_mul_succ_eq l δ)
  simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub (show δ≤l+1 by omega)] at h2
  have hp : (0:ℚ)<l.choose δ := by exact_mod_cast Nat.choose_pos hd
  have hp' : (0:ℚ)<(l+1).choose δ := by exact_mod_cast Nat.choose_pos (by omega : δ≤l+1)
  have hk : (0:ℚ)<(l+1:ℚ)-c-b-a := by
    have hh : (c:ℚ)+b+a≤l := by exact_mod_cast h.trans hd
    linarith
  unfold collision_ratio
  field_simp
  apply mul_right_cancel₀ (show (l+1:ℚ)≠0 by positivity)
  linear_combination (multinomial3 (l+1) c b a)*((l+1:ℚ)-c-b-a)*h2 - ((l+1).choose δ:ℚ)*((l+1:ℚ)-δ)*h1

#print axioms multinomial3_step
#print axioms collision_ratio_step
end
end ActualDiamondDecoder

namespace ActualDiamondDecoder
open scoped BigOperators
open Polynomial
noncomputable section

def classWeight (δ c b : ℕ) : ℚ :=
  let a := δ-5*c-2*b
  (8:ℚ)^c * 16^b * 8^a * 14^(δ-c-b-a)/8^δ

def coefficientRatio (l δ : ℕ) : ℚ :=
  ((noncapPoly false)^l).coeff δ / (((noncapPoly true)^l).coeff δ : ℚ)

/-- Fixed finite summation domain for all collision classes; it is
independent of the number of noncap sites, as long as l≥δ. -/
def classSum (l δ : ℕ) : ℚ :=
  ∑ c∈Finset.range (δ+1),
    if 5*c≤δ then
      ∑ b∈Finset.range (δ-5*c+1),
        if 2*b≤δ-5*c then classWeight δ c b*collision_ratio l c b (δ-5*c-2*b) δ
        else 0
    else 0

theorem physical_inventory_fixed_domain (l δ : ℕ) (hd : δ≤l) :
    ((noncapPoly false)^l).coeff δ =
      ∑ c∈Finset.range (δ+1),
        if 5*c≤δ then
         l.choose c*8^c*
            ∑ b∈Finset.range (δ-5*c+1),
              if 2*b≤δ-5*c then
                (l-c).choose b*16^b*((l-c-b).choose (δ-5*c-2*b)*
                  8^(δ-5*c-2*b)*14^(l-c-b-(δ-5*c-2*b)))
              else 0
        else 0 := by
  rw [physical_inventory_expansion]
  have hsub : Finset.range (δ+1)⊆Finset.range (l+1) :=
    Finset.range_subset_range.mpr (by omega)
  calc
    _ = ∑ c∈Finset.range (δ+1), if 5*c≤δ then
      l.choose c*8^c*
        ∑ b∈Finset.range (l-c+1), if 2*b≤δ-5*c then
          (l-c).choose b*16^b*((l-c-b).choose (δ-5*c-2*b)*8^(δ-5*c-2*b)*14^(l-c-b-(δ-5*c-2*b)))
        else 0
      else 0 := by
      symm
      apply Finset.sum_subset hsub
      intro c _ hc
      have hc' : ¬5*c≤δ := by simp only [Finset.mem_range,not_lt] at hc; omega
      rw [ite_eq_right hc']
    _ = _ := by
      apply Finset.sum_congr rfl
      intro c hc
      split
      · have hs : Finset.range (δ-5*c+1)⊆Finset.range (l-c+1) := Finset.range_subset_range.mpr (by omega)
        congr 1
        symm
        apply Finset.sum_subset hs
        intro b _ hb
        have hb' : ¬2*b≤δ-5*c := by simp only [Finset.mem_range,not_lt] at hb; omega
        rw [ite_eq_right hb']
      · rfl

theorem classSum_eq_ratio (l δ : ℕ) (hd : δ≤l) :
    coefficientRatio l δ=classSum l δ := by
  unfold coefficientRatio classSum
  rw [physical_inventory_fixed_domain l δ hd]
  have hlin : noncapPoly true=C 14+C 8*X := by simp [noncapPoly]
  rw [hlin,linear_inventory_coeff]
  push_cast
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro c hc
  by_cases h5:5*c≤δ
  · simp only [h5,ite_true]
    rw [Finset.mul_sum,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro b hb
    by_cases h2:2*b≤δ-5*c
    · simp only [h2,ite_true]
      let a := δ-5*c-2*b
      have hsum : c+b+a≤δ := by dsimp [a]; omega
      have hpow : l-c-b-a=l-δ+(δ-c-b-a) := by omega
      change ((l.choose c:ℚ)*8^c*(((l-c).choose b:ℚ)*16^b*(((l-c-b).choose a:ℚ)*8^a*14^(l-c-b-a)))) /
        ((l.choose δ:ℚ)*8^δ*14^(l-δ)) = _
      rw [hpow,pow_add]
      unfold classWeight collision_ratio multinomial3
      dsimp only
      have hn : (l.choose δ:ℚ)≠0 := by exact_mod_cast (Nat.choose_pos hd).ne'
      field_simp
      ring
    · simp [h2]
  · simp [h5]

#print axioms physical_inventory_fixed_domain
#print axioms classSum_eq_ratio
end
end ActualDiamondDecoder

namespace ActualDiamondDecoder
open scoped BigOperators
noncomputable section

theorem collision_ratio_pos (l c b a δ : ℕ) (h : c+b+a≤δ) (hd : δ≤l) :
    0<collision_ratio l c b a δ := by
  unfold collision_ratio multinomial3
  exact div_pos
    (mul_pos (mul_pos (by exact_mod_cast Nat.choose_pos (by omega : c≤l))
      (by exact_mod_cast Nat.choose_pos (by omega : b≤l-c)))
      (by exact_mod_cast Nat.choose_pos (by omega : a≤l-c-b)))
    (by exact_mod_cast Nat.choose_pos hd)

theorem collision_ratio_decreasing (l c b a δ : ℕ) (h : c+b+a≤δ) (hd : δ≤l) :
    collision_ratio (l+1) c b a δ≤collision_ratio l c b a δ := by
  rw [collision_ratio_step l c b a δ h hd]
  have hp := collision_ratio_pos l c b a δ h hd
  have hh : (c:ℚ)+b+a≤δ := by exact_mod_cast h
  have hl : (δ:ℚ)≤l := by exact_mod_cast hd
  have hz : 0<(l+1:ℚ)-c-b-a := by linarith
  have hr : ((l+1:ℚ)-δ)/((l+1:ℚ)-c-b-a)≤1 := (div_le_one₀ hz).mpr (by linarith)
  rw [mul_div_assoc]
  simpa using mul_le_mul_of_nonneg_left hr hp.le

theorem collision_ratio_strict (l c b a δ : ℕ) (h : c+b+a<δ) (hd : δ≤l) :
    collision_ratio (l+1) c b a δ<collision_ratio l c b a δ := by
  rw [collision_ratio_step l c b a δ h.le hd]
  have hp := collision_ratio_pos l c b a δ h.le hd
  have hh : (c:ℚ)+b+a<δ := by exact_mod_cast h
  have hl : (δ:ℚ)≤l := by exact_mod_cast hd
  have hz : 0<(l+1:ℚ)-c-b-a := by linarith
  have hr : ((l+1:ℚ)-δ)/((l+1:ℚ)-c-b-a)<1 := (div_lt_one₀ hz).mpr (by linarith)
  rw [mul_div_assoc]
  simpa using mul_lt_mul_of_pos_left hr hp

/-- The literal noncap polynomial ratio is strictly decreasing when
there is room for a mark-three collision. -/
theorem literal_coefficient_ratio_strict (l δ : ℕ) (hd : δ≤l) (h2 : 2≤δ) :
    coefficientRatio (l+1) δ<coefficientRatio l δ := by
  rw [classSum_eq_ratio (l+1) δ (by omega),classSum_eq_ratio l δ hd]
  unfold classSum
  have hp (c b : ℕ) : 0<classWeight δ c b := by unfold classWeight; positivity
  have hmono (c b : ℕ) (hc : 5*c≤δ) :
    (if 2*b≤δ-5*c then classWeight δ c b*collision_ratio (l+1) c b (δ-5*c-2*b) δ else 0)≤
    (if 2*b≤δ-5*c then classWeight δ c b*collision_ratio l c b (δ-5*c-2*b) δ else 0) := by
    split
    · exact mul_le_mul_of_nonneg_left (collision_ratio_decreasing l c b (δ-5*c-2*b) δ (by omega) hd) (hp c b).le
    · simp
  apply Finset.sum_lt_sum
  · intro c hc
    split
    · rename_i hc'
      apply Finset.sum_le_sum
      intro b _
      exact hmono c b hc'
    · simp
  · refine ⟨0,Finset.mem_range.mpr (by omega),?_⟩
    simp only [mul_zero,Nat.zero_le,ite_true,Nat.sub_zero]
    apply Finset.sum_lt_sum
    · intro b _
      exact hmono 0 b (by omega)
    · refine ⟨1,Finset.mem_range.mpr (by omega),?_⟩
      simp only [mul_one,h2,ite_true]
      exact mul_lt_mul_of_pos_left (collision_ratio_strict l 0 1 (δ-2) δ (by omega) hd) (hp 0 1)

#print axioms collision_ratio_decreasing
#print axioms collision_ratio_strict
#print axioms literal_coefficient_ratio_strict
end
end ActualDiamondDecoder

namespace ActualDiamondDecoder
open scoped BigOperators
open Polynomial UniformFibreDecoder
noncomputable section

def physicalCountRatio {n : ℕ} (R : Finset (Fin (n+2))) (δ j : ℕ) : ℚ :=
  ((fibre (physical R δ) capCount (R.card+j)).card:ℚ) /
    (fibre (collisionFree R δ) capCount (R.card+j)).card

theorem actual_count_ratio_eq {n : ℕ} (R : Finset (Fin (n+2))) (δ j : ℕ)
    (hR : 2≤R.card) (hj : j≤n+2-R.card) (hd : δ≤n+2-R.card-j) :
    physicalCountRatio R δ j = coefficientRatio (n+2-R.card-j) δ := by
  have hp := cap_count_polynomial R δ j false hR
  have he := cap_count_polynomial R δ j true hR
  change (fibre (physical R δ) capCount (R.card+j)).card=_ at hp
  change (fibre (collisionFree R δ) capCount (R.card+j)).card=_ at he
  unfold physicalCountRatio coefficientRatio
  rw [hp,he]
  push_cast
  have hc : (0:ℚ)<(n+2-R.card).choose j := by exact_mod_cast Nat.choose_pos hj
  have hlin : noncapPoly true=C 14+C 8*X := by simp [noncapPoly]
  have hn : (0:ℚ)<((noncapPoly true)^(n+2-R.card-j)).coeff δ := by
    rw [hlin,linear_inventory_coeff]
    push_cast
    have hh : (0:ℚ)<(n+2-R.card-j).choose δ := by exact_mod_cast Nat.choose_pos hd
    positivity
  field_simp

/-- In the original physical signed-word laws the cap count has a
strict monotone likelihood ratio on the entire shared support. -/
theorem actual_count_ratio_increasing {n : ℕ} (R : Finset (Fin (n+2))) (δ j : ℕ)
    (hR : 2≤R.card) (h2 : 2≤δ) (hj : j<n+2-R.card-δ) :
    physicalCountRatio R δ j<physicalCountRatio R δ (j+1) := by
  rw [actual_count_ratio_eq R δ j hR (by omega) (by omega),
    actual_count_ratio_eq R δ (j+1) hR (by omega) (by omega)]
  have h : n+2-R.card-j=(n+2-R.card-(j+1))+1 := by omega
  rw [h]
  exact literal_coefficient_ratio_strict _ δ (by omega) h2

#print axioms actual_count_ratio_eq
#print axioms actual_count_ratio_increasing
end
end ActualDiamondDecoder

namespace ActualDiamondDecoder
open FiniteThreshold UniformFibreDecoder
noncomputable section

def literalCountThreshold {n : ℕ} (R : Finset (Fin (n+2))) (δ j : ℕ) : ℚ :=
  1/(1+((collisionFree R δ).card:ℚ)/(physical R δ).card*physicalCountRatio R δ j)

theorem literal_count_threshold_strict {n : ℕ} (R : Finset (Fin (n+2))) (δ j : ℕ)
    (hR : 2≤R.card) (h2 : 2≤δ) (hj : j<n+2-R.card-δ) :
    literalCountThreshold R δ (j+1)<literalCountThreshold R δ j := by
  let α : ℚ := ((collisionFree R δ).card:ℚ)/(physical R δ).card
  have hn := actual_collision_nonempty R δ hR (by omega : δ≤n+2-R.card)
  have ha : 0<α := div_pos (by exact_mod_cast hn.card_pos)
    (by exact_mod_cast (hn.mono (collision_subset R δ)).card_pos)
  have hr := actual_count_ratio_increasing R δ j hR h2 hj
  have h0 : 0≤physicalCountRatio R δ j := by unfold physicalCountRatio; positivity
  have h1 : 0≤physicalCountRatio R δ (j+1) := by unfold physicalCountRatio; positivity
  have hden0 : 0<1+α*physicalCountRatio R δ j := by positivity
  have hden1 : 0<1+α*physicalCountRatio R δ (j+1) := by positivity
  change 1/(1+α*physicalCountRatio R δ (j+1))<1/(1+α*physicalCountRatio R δ j)
  apply (div_lt_div_iff₀ hden1 hden0).mpr
  have hh := mul_lt_mul_of_pos_left hr ha
  linarith

#print axioms literal_count_threshold_strict
end
end ActualDiamondDecoder

namespace ActualDiamondDecoder
open FiniteThreshold FiniteDecoder UniformFibreDecoder
noncomputable section

/-- The explicit count threshold is exactly the primal-dual breakpoint
of the actual conditional decoder, wherever that row has nonzero loss. -/
theorem literal_threshold_is_decoder_breakpoint {n : ℕ} (R : Finset (Fin (n+2))) (δ j : ℕ)
    (hR : 2≤R.card) (hj : j≤n+2-R.card-δ)
    (hd : δ≤n+2-R.card)
    (a : labels (physical R δ) capCount) (ha : a.val=R.card+j)
    (htv : 0<tv (row (physical R δ) (physical R δ) capCount a)
      (row (physical R δ) (collisionFree R δ) capCount a)) :
    threshold
      (fun a=>weight (physical R δ) (physical R δ) capCount a *
        tv (row (physical R δ) (physical R δ) capCount a) (row (physical R δ) (collisionFree R δ) capCount a))
      (fun a=>weight (physical R δ) (collisionFree R δ) capCount a *
        tv (row (physical R δ) (physical R δ) capCount a) (row (physical R δ) (collisionFree R δ) capCount a)) a =
       literalCountThreshold R δ j := by
  let S := physical R δ
  let E := collisionFree R δ
  let P : ℚ := (fibre S capCount a.val).card
  let Q : ℚ := (fibre E capCount a.val).card
  let d := tv (row S S capCount a) (row S E capCount a)
  have hP : 0<P := by unfold P; exact_mod_cast (source_nonempty S capCount a).card_pos
  have hQ : 0<Q := by
    unfold Q
    rw [ha,collision_count_closed R δ j hR]
    push_cast
    have h1 : (0:ℚ)<(n+2-R.card).choose j := by exact_mod_cast Nat.choose_pos (by omega : j≤n+2-R.card)
    have h2 : (0:ℚ)<(n+2-R.card-j).choose δ := by exact_mod_cast Nat.choose_pos (by omega : δ≤n+2-R.card-j)
    positivity
  have hEn := actual_collision_nonempty R δ hR hd
  have hE : (0:ℚ)<E.card := by exact_mod_cast hEn.card_pos
  have hS : (0:ℚ)<S.card := by exact_mod_cast (hEn.mono (collision_subset R δ)).card_pos
  have hD : 0<d := htv
  unfold threshold literalCountThreshold physicalCountRatio
  change (Q/E.card*d)/(P/S.card*d+Q/E.card*d) =
    1/(1+((E.card:ℚ)/S.card)*(((fibre S capCount (R.card+j)).card:ℚ)/(fibre E capCount (R.card+j)).card))
  have hpq : 0<P/S.card*d+Q/E.card*d := by positivity
  rw [←ha]
  change (Q/E.card*d)/(P/S.card*d+Q/E.card*d)=1/(1+((E.card:ℚ)/S.card)*(P/Q))
  have hden : 0<1+((E.card:ℚ)/S.card)*(P/Q) := by positivity
  field_simp
  ring

#print axioms literal_threshold_is_decoder_breakpoint
end
end ActualDiamondDecoder
