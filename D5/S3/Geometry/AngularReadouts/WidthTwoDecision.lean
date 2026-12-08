/- GID: D5/S3/Geometry/AngularReadouts/WidthTwoDecision
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/WidthTwoDecision
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: An endpoint search over the five residual directions decides a width-two rectangle at binary depth with linearly many candidates in the sparse observations. -/
import D5.S3.Geometry.AngularReadouts.WidthTwoFrames
import D5.S3.Geometry.AngularReadouts.UnitWidthDecision

namespace D5.S3.Geometry.AngularReadouts.WidthTwoDecision
open IntervalSlotReader IntervalTape IntervalRayColoring SparseSlotOrientations FreeSlotPolynomial
open WidthTwoFrames WidthTwoRays PackedSlotQueries QuotientRayWalk
open UnitWidthDecision (sites candidates)
set_option autoImplicit false
variable {n : ℕ}

private def prefixAt (k : ℕ) (h : Gate) (mid : List Gate) (j : ℕ) : Fin 9 :=
  repeatResidue (min j k) (modNine h) + ((mid.take (j-k)).map modNine).sum
private def gateAt (k : ℕ) (h : Gate) (mid : List Gate) (i : ℕ) :=
  if i<k then h else (mid[i-k]?).getD 63
private def windowAt (k : ℕ) (h : Gate) (mid : List Gate) (w : Window) :=
  1+prefixAt k h mid (max w.first w.last)-prefixAt k h mid w.first
def observed (ps : Pins n) (ws : List Window) (k : ℕ) (h : Gate) (mid : List Gate) :=
  ws.all (fun w => decide (windowAt k h mid w=obs w.color)) &&
  ps.entries.all (fun t => decide (slot (gateAt k h mid t.1.val)=readName t.2))

private theorem pref (k n : ℕ) (h : Gate) (mid : List Gate) (j : ℕ) :
    prefixValue (tape n k h mid) j=1+prefixAt k h mid j := by
  simp only [prefixValue,fold_add,tape,List.append_assoc,List.take_append,List.length_replicate,
    List.take_replicate,List.map_append,List.map_replicate,List.sum_append,List.sum_replicate,
    show modNine 63=0 by decide,smul_zero,add_zero,repeatResidue_eq,prefixAt]

private theorem visible (k : ℕ) (h : Gate) (mid : List Gate) (size : k+mid.length≤n) (i : Fin n) :
    (tape n k h mid)[i.val]?=some (gateAt k h mid i.val) := by
  have := i.isLt
  simp only [tape,List.append_assoc,gateAt]
  by_cases front : i.val<k
  · rw [List.getElem?_append_left (by simpa using front)]
    simp [front]
  · rw [List.getElem?_append_right (by simp; omega)]
    simp only [List.length_replicate,ite_eq_right front]
    by_cases inside : i.val-k < mid.length
    · rw [List.getElem?_append_left inside,List.getElem?_eq_getElem inside]; rfl
    · rw [List.getElem?_append_right (by omega),List.getElem?_eq_none (by omega : mid.length ≤ i.val-k)]
      simp [show i.val-k-mid.length<n-k-mid.length by omega]

private theorem window (n k : ℕ) (h : Gate) (mid : List Gate) (w : Window) :
    (SlotCompletion.slice (tape n k h mid) w).foldl accumulate 1=windowAt k h mid w := by
  by_cases ordered : w.first≤w.last
  · rw [SlotCompletion.slice,endpoint_difference _ _ _ ordered,pref,pref,windowAt,max_eq_right ordered]; abel
  · simp [SlotCompletion.slice,show w.last-w.first=0 by omega,windowAt,max_eq_left (by omega : w.last≤w.first)]

theorem observed_exact (ps : Pins n) (ws : List Window) (k : ℕ) (h : Gate) (mid : List Gate)
    (fit : k+mid.length≤n) : observed ps ws k h mid=true ↔ SlotCompletion.tests (tape n k h mid) ws ∧
      ∀ t∈ps.entries, ((tape n k h mid)[t.1.val]?).map slot=some (readName t.2) := by
  simp only [observed,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,SlotCompletion.tests,window,
    visible k h mid fit,Option.map_some,Option.some.injEq]

/-- Starts of a transition of length at most t that can cover an observed position. -/
def shifted (t : ℕ) (ps : Pins n) (ws : List Window) :=
  (sites ps ws).flatMap fun j => (List.range t).map fun d => j-d

def positions (ps : Pins n) (ws : List Window) := shifted 2 ps ws

theorem shift_count (t : ℕ) (ps : Pins n) (ws : List Window) :
    (shifted t ps ws).length=t*(2*ws.length+ps.entries.length) := by
  have count (xs : List ℕ) :
      (xs.flatMap fun j => (List.range t).map fun d => j-d).length=t*xs.length := by
    induction xs <;> simp_all [Nat.mul_succ,Nat.add_comm]
  rw [shifted,count,UnitWidthDecision.site_count]

theorem observed_agrees (t : ℕ) (positive : 0<t) (ps : Pins n) (ws : List Window) (l k : ℕ)
    (le : l≤k) (res : l%9=k%9)
    (sides : ∀ j∈shifted t ps ws, (j<l ↔ j<k) ∧ (j≤l ↔ j≤k))
    (h : Gate) (mid : List Gate) (short : mid.length≤t) :
    observed ps ws l h mid=observed ps ws k h mid := by
  by_cases eq : l=k
  · rw [eq]
  have away (j : ℕ) (hj : j∈sites ps ws) : j<l ∨ k+t≤j := by
    have site (d : ℕ) (hd : d<t) := sides (j-d) (List.mem_flatMap.mpr
      ⟨j,hj,List.mem_map.mpr ⟨d,List.mem_range.mpr hd,rfl⟩⟩)
    have atj := site 0 positive
    simp only [Nat.sub_zero] at atj
    by_cases before : j<k
    · exact Or.inl (atj.1.mpr before)
    · by_contra! near
      have atStart := site (j-k) (by omega)
      rw [show j-(j-k)=k by omega] at atStart
      omega
  have prefixEq (j : ℕ) (hj : j∈sites ps ws) : prefixAt l h mid j=prefixAt k h mid j := by
    rcases away j hj with small|big
    · simp [prefixAt,min_eq_left small.le,min_eq_left (by omega : j≤k),
        show j-l=0 by omega,show j-k=0 by omega]
    · have times : repeatResidue l (modNine h)=repeatResidue k (modNine h) := by
        apply Fin.ext
        change (l*_)%9=(k*_)%9
        rw [Nat.mul_mod l,Nat.mul_mod k,res]
      simp [prefixAt,min_eq_right (by omega : l≤j),min_eq_right (by omega : k≤j),times,
        List.take_of_length_le (by omega : mid.length≤j-l),List.take_of_length_le (by omega : mid.length≤j-k)]
  have gateEq (i : ℕ) (hi : i∈sites ps ws) : gateAt l h mid i=gateAt k h mid i := by
    rcases away i hi with small|big
    · simp [gateAt,small,show i<k by omega]
    · simp only [gateAt,ite_eq_right (by omega : ¬i<l),ite_eq_right (by omega : ¬i<k)]
      rw [List.getElem?_eq_none (l:=mid) (by omega : mid.length ≤ i-k),
        List.getElem?_eq_none (l:=mid) (by omega : mid.length ≤ i-l)]
  unfold observed
  congr 1
  · apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true]
    apply forall_congr'
    intro w
    apply forall_congr'
    intro hw
    have site (j : ℕ) (hj : j∈[w.first,max w.first w.last]) : j∈sites ps ws :=
      List.mem_append_left _ (List.mem_flatMap.mpr ⟨w,hw,hj⟩)
    rw [show windowAt l h mid w=windowAt k h mid w by
      unfold windowAt
      rw [prefixEq _ (site _ (by simp : w.first∈_)),prefixEq _ (site _ (by simp : max w.first w.last∈_))]]
  · apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true]
    apply forall_congr'
    intro t
    apply forall_congr'
    intro ht
    rw [gateEq _ (List.mem_append_right _ (List.mem_map.mpr ⟨t,ht,rfl⟩))]

theorem round_observed (t : ℕ) (positive : 0<t) (ps : Pins n) (ws : List Window) (k : ℕ) :
    ∃ l∈candidates (shifted t ps ws), l≤k ∧ ∀ (h : Gate) (mid : List Gate), mid.length≤t →
      observed ps ws l h mid=observed ps ws k h mid := by
  obtain ⟨l,mem,le,res,sides⟩ := UnitWidthDecision.round_down (shifted t ps ws) k
  exact ⟨l,mem,le,observed_agrees t positive ps ws l k le res sides⟩

def search (ps : Pins n) (ws : List Window) (X : ℕ) (c : Fin 3) : Bool :=
  (candidates (positions ps ws)).any fun k => bases.any fun q => (List.finRange 3).any fun r =>
    decide (3*k+r.val+(core q).length≤3*n ∧ (extend (3*k+r.val) q).1≤X) &&
      observed ps ws k (headGate c) (middle q r c)

theorem exact_search (ps : Pins n) (ws : List Window) (X : ℕ) (c : Fin 3) :
    search ps ws X c=BoxWitnessSearch.rectangular ps ws c (X,2,2) := by
  apply Bool.eq_iff_iff.mpr
  rw [rectangle]
  simp only [search,List.any_eq_true,List.mem_finRange,true_and,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨k,_,q,hq,r,⟨fit,cap⟩,ok⟩
    exact ⟨q,hq,3*k+r.val,fit,cap,(tests_iff ps ws c q hq r k fit).mpr
      ((observed_exact ps ws k _ _ (fits q hq r n k c fit)).mp ok)⟩
  · rintro ⟨q,hq,s,fit,cap,ok⟩
    let k := s/3
    let r : Fin 3 := ⟨s%3,Nat.mod_lt _ (by decide)⟩
    have decomp : 3*k+r.val=s := by dsimp [k,r]; omega
    rw [←decomp] at fit cap ok
    obtain ⟨l,mem,le,reuse⟩ := round_observed 2 (by decide) ps ws k
    have fit' : 3*l+r.val+(core q).length≤3*n := by change 3*k+r.val+(core q).length≤3*n at fit; omega
    have cap' : (extend (3*l+r.val) q).1≤X :=
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (show 3*l+r.val≤3*k+r.val by omega)) _).trans cap
    exact ⟨l,mem,q,hq,r,⟨fit',cap'⟩,(reuse _ _ (short q hq r c)).trans
      ((observed_exact ps ws k _ _ (fits q hq r n k c fit)).mpr ((tests_iff ps ws c q hq r k fit).mp ok))⟩

theorem candidate_count (ps : Pins n) (ws : List Window) :
    (candidates (positions ps ws)).length*bases.length*(List.finRange 3).length=
      135*(1+8*ws.length+4*ps.entries.length) := by
  rw [UnitWidthDecision.count,positions,shift_count]
  change _*5*3=_
  omega

end D5.S3.Geometry.AngularReadouts.WidthTwoDecision
