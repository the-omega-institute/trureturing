/- GID: D5/S3/Geometry/AngularReadouts/SectionRayDecision
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/SectionRayDecision
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: At any fixed transverse rectangle, sparse endpoint tests decide a native box without expanding its binary depth or its long coordinate bound. -/
import D5.S3.Geometry.AngularReadouts.SectionRaySeeds
import D5.S3.Geometry.AngularReadouts.WidthTwoDecision

namespace D5.S3.Geometry.AngularReadouts.SectionRayDecision
open BlueprintRayAddress ProjectiveRayTerminal QuotientRayWalk SparsePinnedRay SparseSlotOrientations
open IntervalBlueprintSlots IntervalSlotReader IntervalTape WidthTwoFrames WidthTwoDecision SectionRaySeeds
open UnitWidthDecision (candidates)
set_option autoImplicit false

/-- Group into triples with at most two final central digits. -/
def align : Word → List Block
  | [] => []
  | [a] => [(a,0,0)]
  | [a,b] => [(a,b,0)]
  | a::b::c::ds => (a,b,c)::align ds

private theorem align_spec (ds : Word) :
    (align ds).length=(ds.length+2)/3 ∧
    word (align ds)=ds++List.replicate (3*(align ds).length-ds.length) 0 := by
  induction ds using align.induct with
  | case1 => exact ⟨rfl,rfl⟩
  | case2 a => simp only [align,List.length_cons,List.length_nil]; decide +revert
  | case3 a b => simp only [align,List.length_cons,List.length_nil]; decide +revert
  | case4 a b c ds ih =>
    obtain ⟨size,read⟩ := ih
    simp only [align,List.length_cons]
    constructor
    · omega
    · change a::b::c::word (align ds)=a::b::c::(ds++List.replicate _ 0)
      rw [read,show 3*((align ds).length+1)-(ds.length+1+1+1)=3*(align ds).length-ds.length by omega]

def transition (r : Fin 3) (w : Word) := align (List.replicate r.val 1 ++ w)

theorem transition_length (r : Fin 3) (w : Word) :
    (transition r w).length=(r.val+w.length+2)/3 := by
  rw [transition,(align_spec _).1]
  congr 2
  exact List.length_append.trans (by rw [List.length_replicate])

theorem read_frames {n : ℕ} {q : Ray}
    (pos : positive q) {w : Word} (found : seed q=some w) (r : Fin 3) (k : ℕ)
    (fit : 3*k+r.val+w.length≤3*n) :
    primitiveRead (3*n) (extend (3*k+r.val) q)=some (word (surround (transition r w) n k)) := by
  let b := transition r w
  have size : b.length=(r.val+w.length+2)/3 := transition_length ..
  have shape : word b=List.replicate r.val 1 ++ w ++ List.replicate (3*b.length-r.val-w.length) 0 := by
    change word (align _) = _
    rw [(align_spec _).2]
    have len : (List.replicate r.val (1 : Fin 4) ++ w).length=r.val+w.length :=
      List.length_append.trans (by rw [List.length_replicate])
    rw [len,Nat.sub_sub]
    rfl
  rw [WidthTwoRays.translate _ pos,ite_eq_left (by omega),exact_read _ pos,found]
  simp only [Option.bind_some,WidthTwoRays.pad,ite_eq_left (by omega : w.length≤3*n-(3*k+r.val)),
    Option.map_some,Option.some.injEq]
  exact surround_word _ _ _ _ _ size shape fit

theorem observes {n : ℕ} (ps : Pins n) (ws : List Window) (c : Fin 3) {q : Ray}
    (pos : positive q) {w : Word} (found : seed q=some w) (r : Fin 3) (k : ℕ)
    (fit : 3*k+r.val+w.length≤3*n) :
    observed ps ws k (headGate c) (gates c (transition r w))=verify ps ws c (extend (3*k+r.val) q) := by
  have seen := read_frames pos found r k fit
  apply Bool.eq_iff_iff.mpr
  rw [tests_of_read ps ws c _ _ _ seen]
  exact observed_exact ps ws k _ _ (by rw [gates_length,transition_length]; omega)

def width (Y Z : ℕ) := (fuel (2*(Y+Z))+4)/3+1

private theorem short {Y Z : ℕ} {q : Ray} (hq : q∈residuals Y Z) {w : Word}
    (found : seed q=some w) (c r : Fin 3) : (gates c (transition r w)).length≤width Y Z := by
  have le := bounded hq
  have prod : mass q*(mass q+1)≤(2*(Y+Z))*(2*(Y+Z)+1) := Nat.mul_le_mul le (Nat.succ_le_succ le)
  have len := length_bound found
  have := r.isLt
  rw [gates_length,transition_length,width]
  unfold fuel at *
  omega

variable {n : ℕ}

def search (ps : Pins n) (ws : List Window) (X Y Z : ℕ) (c : Fin 3) : Bool :=
  (residuals Y Z).any fun q =>
    match seed q with
    | none => false
    | some w => (List.finRange 3).any fun r =>
      let mid := gates c (transition r w)
      (candidates (shifted (max 1 mid.length) ps ws)).any fun k => decide (3*k+r.val+w.length≤3*n ∧ (extend (3*k+r.val) q).1≤X) &&
        observed ps ws k (headGate c) mid

theorem exact_search (ps : Pins n) (ws : List Window) (X Y Z : ℕ) (c : Fin 3) :
    search ps ws X Y Z c=BoxWitnessSearch.rectangular ps ws c (X,Y,Z) := by
  apply Bool.eq_iff_iff.mpr
  rw [rectangle]
  simp only [search,List.any_eq_true]
  constructor
  · rintro ⟨q,hq,ok⟩
    cases found : seed q with
    | none => simp [found] at ok
    | some w =>
      simp only [found,List.any_eq_true,List.mem_finRange,true_and,Bool.and_eq_true,decide_eq_true_eq] at ok
      obtain ⟨r,k,_,⟨fit,cap⟩,ok⟩ := ok
      exact ⟨q,hq,w,found,3*k+r.val,fit,cap,(observes ps ws c ((in_section ..).mp hq).1 found r k fit) ▸ ok⟩
  · rintro ⟨q,hq,w,found,s,fit,cap,ok⟩
    refine ⟨q,hq,?_⟩
    simp only [found,List.any_eq_true,List.mem_finRange,true_and,Bool.and_eq_true,decide_eq_true_eq]
    let k := s/3
    let r : Fin 3 := ⟨s%3,Nat.mod_lt _ (by decide)⟩
    have decomp : 3*k+r.val=s := by dsimp [k,r]; omega
    rw [←decomp] at fit cap ok
    let mid := gates c (transition r w)
    obtain ⟨l,mem,le,reuse⟩ := round_observed (max 1 mid.length) (by omega) ps ws k
    have cap' : (extend (3*l+r.val) q).1≤X :=
      (Nat.add_le_add_left (Nat.mul_le_mul_right _ (show 3*l+r.val≤3*k+r.val by omega)) _).trans cap
    exact ⟨r,l,mem,⟨by omega,cap'⟩,(reuse _ mid (le_max_right _ _)).trans
      ((observes ps ws c ((in_section ..).mp hq).1 found r k fit).trans ok)⟩

private theorem flat_bound {α β : Type*} (xs : List α) (f : α → List β) (B : ℕ)
    (bound : ∀ a∈xs, (f a).length≤B) : (xs.flatMap f).length≤xs.length*B := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    have head := bound x List.mem_cons_self
    have tail := ih (fun a ha => bound a (List.mem_cons_of_mem _ ha))
    omega

theorem residual_count (Y Z : ℕ) : (residuals Y Z).length≤Y*(Z*(Y+Z)) := by
  unfold residuals
  apply (flat_bound _ _ (Z*(Y+Z)) _).trans (by simp)
  intro y hy
  apply (flat_bound _ _ (Y+Z) _).trans (by simp)
  intro z hz
  simp only [List.mem_range] at hy hz
  simp only [List.length_map,List.length_range]
  omega

/-- Number of triples inspected before early exits, allowing every possible start. -/
def count (ps : Pins n) (ws : List Window) (Y Z : ℕ) (c : Fin 3) :=
  ((residuals Y Z).map fun q => match seed q with
    | none => 0
    | some w => ((List.finRange 3).map fun r =>
      (candidates (shifted (max 1 (gates c (transition r w)).length) ps ws)).length).sum).sum

private theorem sum_bound {α : Type*} (xs : List α) (f : α → ℕ) (B : ℕ)
    (bound : ∀ x∈xs, f x≤B) : (xs.map f).sum≤xs.length*B := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    have head := bound x List.mem_cons_self
    have tail := ih (fun a ha => bound a (List.mem_cons_of_mem _ ha))
    omega

theorem candidate_bound (ps : Pins n) (ws : List Window) (Y Z : ℕ) (c : Fin 3) :
    count ps ws Y Z c ≤ Y*(Z*(Y+Z))*(3*(9*(1+2*(width Y Z*(2*ws.length+ps.entries.length))))) := by
  let B := 9*(1+2*(width Y Z*(2*ws.length+ps.entries.length)))
  unfold count
  apply (sum_bound _ _ (3*B) _).trans (Nat.mul_le_mul_right _ (residual_count Y Z))
  intro q hq
  cases found : seed q with
  | none => exact Nat.zero_le _
  | some w =>
    apply (sum_bound _ _ B _).trans (by simp)
    intro r _
    rw [UnitWidthDecision.count,shift_count]
    have ht : max 1 (gates c (transition r w)).length≤width Y Z :=
      max_le (by unfold width; omega) (short hq found c r)
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_left
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ ht)) _)

end D5.S3.Geometry.AngularReadouts.SectionRayDecision
