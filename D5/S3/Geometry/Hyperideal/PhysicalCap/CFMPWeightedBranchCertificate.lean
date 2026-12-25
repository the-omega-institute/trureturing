/- GID: D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPWeightedBranchCertificate
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/PhysicalCap/CFMPWeightedBranchCertificate
   mirror-E: none(waiver:actual-literal-weighted-genuine-branch-certificate)
   anchors: []
   utility: none
   digest: Exact positive integer fourteenth-power raw route on the actual owner-star carrier. -/

import D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPWeightedBranchFirstHalf
import D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPWeightedBranchSecondHalf
import D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPWeightedOwnerBudget

namespace D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPWeightedBranchCertificate
open D5.S3.Geometry.Hyperideal.ProjectiveVolume.CFMPSharedLengthImbalance
open D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPWeightedBranchData
open D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPWeightedOwnerBudget

private theorem tileCosts (t : Fin 160) :
    ∀ k : Fin 6,costOK (6*t.val+k.val) := by
  intro k
  have ht160 := t.isLt
  by_cases ht : t.val < 80
  · exact CFMPWeightedBranchFirstHalf.tile_costs ⟨t.val,ht⟩ k
  · let u : Fin 80 := ⟨t.val-80,by omega⟩
    have hu : u.val+80=t.val := by dsimp [u]; omega
    have h := CFMPWeightedBranchSecondHalf.tile_costs u k
    rw [hu] at h
    exact h

private theorem cost_valid (j : ℕ) (hj : j<960) : costOK j := by
  let t : Fin 160 := ⟨j/6,by omega⟩
  let k : Fin 6 := ⟨j%6,by omega⟩
  have h := tileCosts t k
  have he : 6*t.val+k.val=j := by dsimp [t,k]; omega
  rw [he] at h
  exact h

private theorem valid_slot (e : Fin 25) (j : ℕ) (hj : j∈ownerFiber e.val) :
    j<960 :=
  of_decide_eq_true (List.all_eq_true.mp (starInfo e).2 j hj)

private theorem actual_baseline (e : Fin 25) :
    (∑ j∈(ownerFiber e.val).toFinset,Ncost j)=683^14*baseline e := by
  unfold Ncost
  rw [←Finset.mul_sum]
  congr 1
  calc
    (∑ j∈(ownerFiber e.val).toFinset,narrowRawSum j (narrowHChoice j))=
        ∑ j∈(ownerFiber e.val).toFinset,cachedNarrow j := by
      apply Finset.sum_congr rfl
      intro j hj
      exact (cost_valid j (valid_slot e j (List.mem_toFinset.mp hj))).2.1.symm
    _=((ownerFiber e.val).map cachedNarrow).sum :=
      List.sum_toFinset cachedNarrow (starInfo e).1
    _=baseline e := checked_baseline e

private theorem weighted_route_balance (e : Fin 25) (i : ℕ)
    (hi : i∈ownerFiber e.val)
    (ha : (wideChildren e i).1∈ownerFiber e.val)
    (hb : (wideChildren e i).2∈ownerFiber e.val)
    (hab : (wideChildren e i).1≠(wideChildren e i).2)
    (hai : (wideChildren e i).1≠i) (hbi : (wideChildren e i).2≠i) :
    rawRouteCost e i+Ncost i+Ncost (wideChildren e i).1+Ncost (wideChildren e i).2=
      683^14*baseline e+Wcost (wideChildren e i).1+Wcost (wideChildren e i).2 := by
  classical
  let a := (wideChildren e i).1
  let b := (wideChildren e i).2
  let S := (ownerFiber e.val).toFinset
  let L := (ownerFiber e.val).filter fun j => j != i
  let R := ((S.erase i).erase a).erase b
  let f (j : ℕ) := if j==a || j==b then Wcost j else Ncost j
  have hiS : i∈S := List.mem_toFinset.mpr hi
  have haS : a∈S.erase i := Finset.mem_erase.mpr ⟨hai,List.mem_toFinset.mpr ha⟩
  have hbS : b∈(S.erase i).erase a :=
    Finset.mem_erase.mpr ⟨Ne.symm hab,Finset.mem_erase.mpr ⟨hbi,List.mem_toFinset.mpr hb⟩⟩
  have hL : L.toFinset=S.erase i := by
    ext j
    simp [L,S,and_comm]
  have hroute : rawRouteCost e i=∑ j∈S.erase i,f j := by
    change L.foldl (fun s j=>s+f j) 0=_
    rw [←List.foldl_map (f:=f) (g:=fun s x=>s+x),
      ←List.sum_eq_foldl_nat,←List.sum_toFinset f ((starInfo e).1.filter _),hL]
  have hfa : f a=Wcost a := by simp [f]
  have hfb : f b=Wcost b := by simp [f]
  have hsame : (∑ j∈R,f j)=∑ j∈R,Ncost j := by
    apply Finset.sum_congr rfl
    intro j hj
    have hja : j≠a := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
    have hjb : j≠b := (Finset.mem_erase.mp hj).1
    simp [f,hja,hjb]
  have hf1 := Finset.sum_erase_add (S.erase i) f haS
  have hf2 := Finset.sum_erase_add ((S.erase i).erase a) f hbS
  change (∑ j∈R,f j)+f b=(∑ j∈(S.erase i).erase a,f j) at hf2
  rw [hfa] at hf1
  rw [hsame,hfb] at hf2
  have hn1 := Finset.sum_erase_add S Ncost hiS
  have hn2 := Finset.sum_erase_add (S.erase i) Ncost haS
  have hn3 := Finset.sum_erase_add ((S.erase i).erase a) Ncost hbS
  change (∑ j∈R,Ncost j)+Ncost b=(∑ j∈(S.erase i).erase a,Ncost j) at hn3
  have hbase : (∑ j∈S,Ncost j)=683^14*baseline e := actual_baseline e
  change rawRouteCost e i+Ncost i+Ncost a+Ncost b=
    683^14*baseline e+Wcost a+Wcost b
  omega

/-- Actual weighted narrow-parent branch certificate. The protected
owner star supplies both distinct fresh wide occurrences; every
narrow packet's chosen constant edges are a genuine opposite pair
disjoint from the selected edge. Its positive integer raw weights
obey the strict weighted fourteenth-power budget at every incoming
incidence. The angular block, uniform nonlinear collar continuation
and the infinite-tree summability remain separate mathematics. -/
theorem actual_weighted_raw_route (e : Fin 25) (i : ℕ)
    (hi : i ∈ ownerFiber e.val) :
    let star := ownerFiber e.val
    let (a,b) := wideChildren e i
    let q := narrowHChoice i
    0 < branchWeight i ∧ branchWeight i ≤ 20000 ∧
      a ∈ star ∧ b ∈ star ∧ a ≠ b ∧ a ≠ i ∧ b ≠ i ∧
      q < 3 ∧ q ≠ i%6 ∧ oppositeSlot q ≠ i%6 ∧
      1000 * rawRouteCost e i < 993 * 1000^14 * branchWeight i := by
  have hc : localOK e i := of_decide_eq_true (List.all_eq_true.mp (allActual e) i hi)
  let a := (wideChildren e i).1
  let b := (wideChildren e i).2
  obtain ⟨hp,hmax,ha,hb,hab,hai,hbi,hfast⟩ := hc
  have ci := cost_valid i (valid_slot e i hi)
  have ca := cost_valid a (valid_slot e a ha)
  have cb := cost_valid b (valid_slot e b hb)
  have ⟨_,_,hq,hqi,hqo⟩ := ci
  refine ⟨hp,hmax,ha,hb,hab,hai,hbi,hq,hqi,hqo,?_⟩
  have hbal := weighted_route_balance e i hi ha hb hab hai hbi
  change 1000*(683^14*baseline e+650^14*cachedWide a+650^14*cachedWide b) <
        993*1000^14*branchWeight i+
          1000*(683^14*cachedNarrow i+683^14*cachedNarrow a+683^14*cachedNarrow b) at hfast
  rw [ca.1,cb.1,ci.2.1,ca.2.1,cb.2.1] at hfast
  change 1000*(683^14*baseline e+Wcost a+Wcost b) <
    993*1000^14*branchWeight i+1000*(Ncost i+Ncost a+Ncost b) at hfast
  change rawRouteCost e i+Ncost i+Ncost a+Ncost b=
    683^14*baseline e+Wcost a+Wcost b at hbal
  rw [←hbal] at hfast
  omega

#print axioms actual_weighted_raw_route

end D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPWeightedBranchCertificate
