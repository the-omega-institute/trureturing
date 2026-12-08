/- GID: D5/S3/Geometry/AngularReadouts/UnitWidthDecision
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/UnitWidthDecision
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Sparse observations decide a unit-width rectangle from endpoint comparisons and the residue of its initial run length, at binary depth. -/
import D5.S3.Geometry.AngularReadouts.UnitWidthRay

namespace D5.S3.Geometry.AngularReadouts.UnitWidthDecision
open IntervalBlueprintSlots IntervalSlotReader IntervalTape SparseSlotOrientations FreeSlotPolynomial
open PackedRayFrames PackedSlotQueries IntervalRayColoring UnitWidthRay
set_option autoImplicit false
variable {n : ℕ}

private def middle (r : ℕ) : Block := if r=1 then (1,0,0) else (1,1,0)
private def headGate (c : Fin 3) := (frameRead c (1,1,1)).1
private def midGate (c : Fin 3) (r : ℕ) := (frameRead c (middle r)).1

private def runs (c : Fin 3) (n k r : ℕ) : List GateRun :=
  [(headGate c,k),(midGate c r,if r=0 then 0 else 1),(63,n-k-(if r=0 then 0 else 1))]

private theorem expansion (c : Fin 3) (n k r : ℕ) :
    expand (runs c n k r)=gates c (blocks n k r) := by
  have hold : ∀ c : Fin 3, (frameRead c (1,1,1)).2=c ∧ (frameRead c (1,0,0)).2=c ∧
      (frameRead c (1,1,0)).2=c ∧ frameRead c (0,0,0)=(63,c) := by decide
  have uniform (b : Block) (h : (frameRead c b).2=c) (m : ℕ) (bs : List Block) :
      gates c (List.replicate m b ++ bs)=List.replicate m (frameRead c b).1 ++ gates c bs := by
    induction m with
    | zero => rfl
    | succ m ih => simp [List.replicate_succ,gates,h,ih]
  have tail (m : ℕ) : gates c (List.replicate m (0,0,0))=List.replicate m 63 := by
    simpa [gates,(hold c).2.2.2] using uniform (0,0,0) (by rw [(hold c).2.2.2]) m []
  by_cases z : r=0 <;> by_cases one : r=1 <;>
    simp [runs,expand,UnitWidthRay.blocks,headGate,midGate,middle,z,one,List.append_assoc,
      uniform _ (hold c).1,gates,(hold c).2.1,(hold c).2.2.1,tail]

private def atFrame (c : Fin 3) (k r i : ℕ) : Gate :=
  if i<k then headGate c else if i=k ∧ r≠0 then midGate c r else 63

private theorem lookup (c : Fin 3) (k r : ℕ) (fit : 3*k+r≤3*n) (i : Fin n) :
    SparsePinnedRay.gateAt (runs c n k r) i.val=some (atFrame c k r i.val) := by
  have := i.isLt
  simp only [runs,SparsePinnedRay.gateAt,atFrame]
  split_ifs <;> first | rfl | omega

private def prefixAt (c : Fin 3) (k r j : ℕ) : Fin 9 :=
  repeatResidue (min j k) (modNine (headGate c)) + if k<j ∧ r≠0 then modNine (midGate c r) else 0

private theorem prefix_formula (c : Fin 3) (n k r j : ℕ) :
    prefixSum j (runs c n k r)=prefixAt c k r j := by
  rw [prefix_exact]
  simp only [runs,expand,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    List.take_append,List.length_replicate,List.take_replicate,List.map_append,
    List.map_replicate,List.sum_append,List.sum_replicate,
    show modNine 63=0 by decide,smul_zero,add_zero,prefixAt]
  by_cases z : r=0 <;> by_cases h : k<j <;>
    simp [repeatResidue_eq,z,h,show ¬k<j → j-k=0 by omega,show k<j → min (j-k) 1=1 by omega]

private def windowAt (c : Fin 3) (k r : ℕ) (w : Window) : Fin 9 :=
  1+prefixAt c k r (max w.first w.last)-prefixAt c k r w.first

private def observed (ps : Pins n) (ws : List Window) (c : Fin 3) (k r : ℕ) : Bool :=
  ws.all (fun w => decide (windowAt c k r w=obs w.color)) &&
  ps.entries.all (fun t => decide (slot (atFrame c k r t.1.val)=readName t.2))

private theorem matches_iff (ps : Pins n) (ws : List Window) (c : Fin 3) (k r : ℕ)
    (fit : 3*k+r≤3*n) : observed ps ws c k r=true ↔
    SlotCompletion.tests (gates c (blocks n k r)) ws ∧
    ∀ t∈ps.entries, ((gates c (blocks n k r))[t.1.val]?).map slot=some (readName t.2) := by
  rw [←expansion,←tests_exact]
  simp only [observed,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,windowValue,
    prefix_formula,windowAt,←SparsePinnedRay.gateAt_exact,lookup c k r fit,Option.map_some,Option.some.injEq]
  refine and_congr_left (fun _ => forall_congr' fun _ => forall_congr' fun _ => ?_)
  exact ⟨of_decide_eq_true,decide_eq_true⟩

def sites (ps : Pins n) (ws : List Window) :=
  ws.flatMap (fun w => [w.first,max w.first w.last]) ++ ps.entries.map (fun t => t.1.val)

def cuts (js : List ℕ) := 0 :: js.flatMap (fun j => [j,j+1])
def candidates (js : List ℕ) := (cuts js).flatMap (fun b => (List.range 9).map (b+·))

theorem round_down (js : List ℕ) (k : ℕ) :
    ∃ l∈candidates js, l≤k ∧ l%9=k%9 ∧
      ∀ j∈js, (j<l ↔ j<k) ∧ (j≤l ↔ j≤k) := by
  let bases := (cuts js).toFinset.filter (·≤k)
  have mem (j) : j∈bases ↔ j∈cuts js ∧ j≤k := by simp [bases]
  have nz : bases.Nonempty := ⟨0,(mem 0).mpr ⟨List.mem_cons_self,Nat.zero_le _⟩⟩
  let b := bases.max' nz
  have hb := (mem b).mp (Finset.max'_mem _ _)
  let l := b+(k-b)%9
  have le : l≤k := by dsimp [l]; omega
  have bl : b≤l := Nat.le_add_right _ _
  refine ⟨l,List.mem_flatMap.mpr ⟨b,hb.1,List.mem_map.mpr ⟨(k-b)%9,
    List.mem_range.mpr (Nat.mod_lt _ (by decide)),rfl⟩⟩,le,?_,?_⟩
  · dsimp [l]; omega
  · intro j hj
    have cut (i : ℕ) (hi : i∈[j,j+1]) (bound : i≤k) : i≤b :=
      Finset.le_max' _ _ ((mem i).mpr ⟨List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨j,hj,hi⟩),bound⟩)
    have first := cut j (by simp)
    have next := cut (j+1) (by simp)
    omega

private theorem prefix_agrees (c : Fin 3) (k l r j : ℕ) (res : l%9=k%9) (side : j≤l ↔ j≤k) :
    prefixAt c l r j=prefixAt c k r j := by
  by_cases h : j≤l
  · have h' := side.mp h
    simp [prefixAt,min_eq_left h,min_eq_left h',Nat.not_lt.mpr h,Nat.not_lt.mpr h']
  · have hl : l<j := by omega
    have hk : k<j := by omega
    simp only [prefixAt,min_eq_right hl.le,min_eq_right hk.le,hl,hk,true_and]
    have same : repeatResidue l (modNine (headGate c))=repeatResidue k (modNine (headGate c)) := by
      apply Fin.ext
      change (l*_)%9=(k*_)%9
      rw [Nat.mul_mod l,Nat.mul_mod k,res]
    rw [same]

private theorem observed_agrees (ps : Pins n) (ws : List Window) (c : Fin 3) (k l r : ℕ)
    (res : l%9=k%9) (sides : ∀ j∈sites ps ws, (j<l ↔ j<k) ∧ (j≤l ↔ j≤k)) :
    observed ps ws c l r=observed ps ws c k r := by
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
    simp only [windowAt,prefix_agrees c k l r _ res (sides _ (site _ (by simp : w.first∈_))).2,
      prefix_agrees c k l r _ res (sides _ (site _ (by simp : max w.first w.last∈_))).2]
    constructor <;> intro ok <;> exact decide_eq_true (of_decide_eq_true ok)
  · apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true]
    apply forall_congr'
    intro t
    apply forall_congr'
    intro ht
    have ⟨lt,le⟩ := sides t.1.val (List.mem_append_right _ (List.mem_map.mpr ⟨t,ht,rfl⟩))
    have eq : t.1.val=l ↔ t.1.val=k := by omega
    simp only [atFrame,lt,eq]
    constructor <;> intro ok <;> exact decide_eq_true (of_decide_eq_true ok)

/-- Enumerate residue representatives next to observed positions. All comparisons
    and residue computations operate on the original binary integers. -/
def search (ps : Pins n) (ws : List Window) (X : ℕ) (c : Fin 3) : Bool :=
  (candidates (sites ps ws)).any fun k => (List.range 3).any fun r =>
    decide (3*k+r≤3*n ∧ 2*(3*k+r)+1≤X) && observed ps ws c k r

theorem search_exact (ps : Pins n) (ws : List Window) (X : ℕ) (c : Fin 3) :
    search ps ws X c=BoxWitnessSearch.rectangular ps ws c (X,1,1) := by
  apply Bool.eq_iff_iff.mpr
  rw [witness]
  simp only [search,List.any_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨k,_,r,hr,⟨fit,cap⟩,ok⟩
    exact ⟨k,r,hr,fit,cap,(matches_iff ps ws c k r fit).mp ok⟩
  · rintro ⟨k,r,hr,fit,cap,ok⟩
    obtain ⟨l,member,le,res,sides⟩ := round_down (sites ps ws) k
    exact ⟨l,member,r,hr,⟨by omega,by omega⟩, (observed_agrees ps ws c k l r res sides).trans
      ((matches_iff ps ws c k r fit).mpr ok)⟩

theorem cuts_length (js : List ℕ) : (cuts js).length=1+2*js.length := by
  have doubled (xs : List ℕ) : (xs.flatMap (fun j => [j,j+1])).length=2*xs.length := by
    induction xs <;> simp_all [Nat.mul_succ]
  simp [cuts,doubled,Nat.add_comm]

theorem count (js : List ℕ) : (candidates js).length=9*(1+2*js.length) := by
  have nine (xs : List ℕ) : (xs.flatMap (fun b => (List.range 9).map (b+·))).length=9*xs.length := by
    induction xs <;> simp_all [Nat.mul_succ,Nat.add_comm]
  rw [candidates,nine,cuts_length]

theorem site_count (ps : Pins n) (ws : List Window) :
    (sites ps ws).length=2*ws.length+ps.entries.length := by
  have pairs (xs : List Window) : (xs.flatMap (fun w => [w.first,max w.first w.last])).length=2*xs.length := by
    induction xs <;> simp_all [Nat.mul_succ]
  simp [sites,pairs]

theorem candidate_count (ps : Pins n) (ws : List Window) :
    (candidates (sites ps ws)).length=9*(1+4*ws.length+2*ps.entries.length) := by
  rw [count,site_count]
  omega

end D5.S3.Geometry.AngularReadouts.UnitWidthDecision
