/- GID: D5/S3/Geometry/AngularReadouts/CentralTailPolynomial
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/CentralTailPolynomial
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The native rectangular polynomial splits into old primitive rays times the central suffix monomial and newly arrived rays. Above saturation the suffix is a common factor or a conflicting late pin annihilates the sum. -/
import D5.S3.Geometry.AngularReadouts.CentralTailRecords
import D5.S3.Geometry.AngularReadouts.AxisFramePolynomial

namespace D5.S3.Geometry.AngularReadouts.CentralTailPolynomial
open BlueprintRayAddress ProjectiveRayTerminal SparsePinnedRay SparseSlotOrientations IntervalSlotReader
open IntervalTape IntervalBlueprintSlots SortedRayRecords FreeSlotPolynomial AxisRaySums
open CentralTailRecords MvPolynomial Classical
set_option autoImplicit false
variable {m k n : ℕ}

private theorem verified (ps : Pins n) (ws : List Window) (c : Fin 3) (p : Ray) :
    verify ps ws c p=true ↔ ∃ bs, blocks n p=some bs ∧ BoundedSlotDepth.good ps ws (gates c bs) := by
  rw [verify_iff]; unfold Reads
  apply exists_congr
  intro bs
  simp only [blocks_iff,primitive_iff,word_size,Nat.mul_right_inj (by decide : (3:ℕ)≠0)]
  by_cases len : bs.length=n
  · have sz : (gates c bs).length=n := (gates_length ..).trans len
    have hits (x : Pin n) : ((gates c bs)[x.1.val]?).map slot=some (readName x.2) ↔
        slot (((gates c bs)[x.1.val]?).getD 63)=readName x.2 := by
      rw [List.getElem?_eq_getElem (sz ▸ x.1.isLt)]; simp
    simp only [BoundedSlotDepth.good,hits]
  · simp [len]

private theorem score_some {R : Type*} [Zero R] (f : List Gate → R) (ps : Pins n)
    (ws : List Window) (c : Fin 3) (p : Ray) (bs : List Block) (record : blocks n p=some bs) :
    score f ps ws c p = (if BoundedSlotDepth.good ps ws (gates c bs) then f (gates c bs) else 0) := by
  have ok := verified ps ws c p
  rw [record] at ok
  simp only [Option.some.injEq,exists_eq_left'] at ok
  have get : ((primitiveRead (3*n) p).bind fun ds => (parse ds).map fun ks => f (gates c ks)) =
      some (f (gates c bs)) := by
    have hit := congrArg (Option.map (fun ks => f (gates c ks))) record
    simpa only [CentralTailRecords.blocks,Option.map_bind,Option.map_some,Function.comp_apply,Function.comp_def] using hit
  by_cases yes : verify ps ws c p=true
  · simp [score,yes,get,ok.mp yes]
  · simp [score,yes,ok.not.mp yes]

private theorem score_none {R : Type*} [Zero R] (f : List Gate → R) (ps : Pins n)
    (ws : List Window) (c : Fin 3) (p : Ray) (record : blocks n p=none) : score f ps ws c p=0 := by
  have ok := verified ps ws c p
  simp only [record,reduceCtorEq,false_and,exists_false,iff_false] at ok
  simp [score,ok]

def embed (k : ℕ) (i : AxisFramePolynomial.Var m) : AxisFramePolynomial.Var (m+k) :=
  (i.1.castAdd k,i.2)

noncomputable def suffix (m k : ℕ) : MvPolynomial (AxisFramePolynomial.Var (m+k)) ℚ :=
  ∏ j : Fin k, X (j.natAdd m,name (slot 63))

theorem term_pad (gs : List Gate) (len : gs.length=m) (k : ℕ) :
    AxisFramePolynomial.term (m+k) (gs++List.replicate k 63) =
      rename (embed k) (AxisFramePolynomial.term m gs)*suffix m k := by
  let a : Fin m → Gate := fun i => gs[i.val]'(len ▸ i.isLt)
  have eq : List.ofFn a=gs := by subst m; exact List.ofFn_get gs
  let long : Fin (m+k) → Gate := Fin.addCases a (fun _ : Fin k => (63 : Gate))
  have rows : List.ofFn long = gs++List.replicate k 63 := by
    rw [List.ofFn_add]
    change List.ofFn (fun i => long (i.castAdd k)) ++ List.ofFn (fun i => long (i.natAdd m)) = _
    simp [long,List.ofFn_const,eq]
  rw [←rows,←eq,AxisFramePolynomial.term_on,AxisFramePolynomial.term_on,Fin.prod_univ_add,map_prod]
  simp [long,embed,suffix]

noncomputable def fresh (ps : Pins (m+k)) (ws : List Window) (c : Fin 3) (box : Ray) :=
  ∑ p ∈ (Finset.Iic box).filter (fun p => (blocks m p).isNone),
    score (AxisFramePolynomial.term (m+k)) ps ws c p

/-- Every old ray contributes its old monomial with new, independently indexed central variables. -/
theorem split (ps : Pins (m+k)) (ws : List Window) (c : Fin 3) (box : Ray) :
    AxisFramePolynomial.polynomial ps ws c box =
      (if tailOK m ps then
        rename (embed k) (AxisFramePolynomial.polynomial (prefixPins m ps) ws c box)*suffix m k
      else 0) + fresh ps ws c box := by
  classical
  unfold AxisFramePolynomial.polynomial fresh
  rw [map_sum,Finset.sum_mul,Finset.sum_filter]
  split <;> rename_i cond
  · rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p _
    cases h : blocks m p with
    | none => simp [score_none _ _ _ _ _ h]
    | some bs =>
      have deep := padded p bs h k
      have len := (gates_length bs c).trans ((blocks_iff ..).mp h).1
      rw [score_some _ _ _ _ _ _ deep,score_some _ _ _ _ _ _ h,gates_pad,good_pad,pins_split _ _ _ len]
      simp only [cond,and_true,Option.isNone_some,Bool.false_eq_true,ite_false,add_zero]
      split <;> simp_all [term_pad]
  · rw [zero_add]
    apply Finset.sum_congr rfl
    intro p _
    cases h : blocks m p with
    | none => simp
    | some bs =>
      have len := (gates_length bs c).trans ((blocks_iff ..).mp h).1
      rw [score_some _ _ _ _ _ _ (padded p bs h k),gates_pad,good_pad,pins_split _ _ _ len]
      simp [cond]

/-- Contributing new rays have first raw depth in (3m,3(m+k)]. -/
theorem fresh_range (ps : Pins (m+k)) (ws : List Window) (c : Fin 3) (box : Ray) :
    fresh ps ws c box = ∑ p ∈ (Finset.Iic box).filter (fun p =>
      (blocks m p).isNone && (blocks (m+k) p).isSome), score (AxisFramePolynomial.term (m+k)) ps ws c p := by
  classical
  simp only [fresh,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro p _
  cases h : blocks (m+k) p <;> simp [score_none, *]

def Saturated (m : ℕ) (box : Ray) := ∀ p ≤ box, content p=1 → ∀ v,
  ProjectiveDepthProfile.profile p=some v → v.firstDepth≤3*m

theorem mass_cutoff (m : ℕ) (box : Ray) (budget : 2*mass box ≤ 3*m+6) : Saturated m box := by
  intro p inside _ v hp
  obtain ⟨span,_,pos,d,e⟩ := ProjectiveProfileBounds.prepare_bound _ _ _ hp
  have massLe : mass p ≤ mass box := by
    obtain ⟨a,b,c⟩ := inside; unfold mass; omega
  have floor : 6 ≤ SingleTerminalSlot.potential v.ray := by
    simp [SingleTerminalSlot.potential,BlueprintRayAddress.mass,QuotientRayWalk.spread,d,e]; omega
  have cap : SingleTerminalSlot.potential p ≤ 2*mass p := Nat.sub_le ..
  omega

theorem stable (ps : Pins (m+k)) (ws : List Window) (c : Fin 3) (box : Ray) (sat : Saturated m box) :
    AxisFramePolynomial.polynomial ps ws c box =
      if tailOK m ps then
        rename (embed k) (AxisFramePolynomial.polynomial (prefixPins m ps) ws c box)*suffix m k
      else 0 := by
  rw [split]
  suffices fresh ps ws c box = 0 by rw [this,add_zero]
  rw [fresh_range]
  apply Finset.sum_eq_zero
  intro p hp
  obtain ⟨mem,bad⟩ := Finset.mem_filter.mp hp
  obtain ⟨no,yes⟩ := Bool.and_eq_true_iff.mp bad
  obtain ⟨one,v,prof,_⟩ := (hit ..).mp yes
  have earlier := (hit m p).mpr ⟨one,v,prof,sat p (Finset.mem_Iic.mp mem) one v prof⟩
  cases h : blocks m p <;> simp [h] at *

/-- Unit specialization counts accepted primitive coordinates, even if some monomials coincide. -/
theorem unit_score (ps : Pins n) (ws : List Window) (c : Fin 3) (p : Ray) :
    aeval (fun _ : AxisFramePolynomial.Var n => (1:ℚ)) (score (AxisFramePolynomial.term n) ps ws c p) =
      if verify ps ws c p then 1 else 0 := by
  by_cases yes : verify ps ws c p=true
  · obtain ⟨gs,len,rfl,_,_⟩ := (RectangularRayQueries.gate_witness ..).mp yes
    rw [score_address _ _ _ _ _ len yes,ite_eq_left yes]
    let a : Fin n → Gate := fun i => gs[i.val]'(len ▸ i.isLt)
    have eq : List.ofFn a=gs := by subst n; exact List.ofFn_get gs
    rw [←eq,AxisFramePolynomial.term_on,map_prod]; simp
  · simp [score,yes]

def arrivals (ps : Pins (m+k)) (ws : List Window) (c : Fin 3) (box : Ray) : Finset Ray :=
  (Finset.Iic box).filter (fun p => (blocks m p).isNone && verify ps ws c p)

theorem fresh_count (ps : Pins (m+k)) (ws : List Window) (c : Fin 3) (box : Ray) :
    aeval (fun _ => (1:ℚ)) (fresh ps ws c box) = (arrivals ps ws c box).card := by
  rw [fresh,map_sum,arrivals]
  simp only [unit_score,Finset.sum_filter,Finset.card_filter, Bool.and_eq_true]
  push_cast
  apply Finset.sum_congr rfl
  intro p _
  cases (blocks m p).isNone <;> cases verify ps ws c p <;> simp

theorem fresh_zero (ps : Pins (m+k)) (ws : List Window) (c : Fin 3) (box : Ray) :
    fresh ps ws c box=0 ↔ arrivals ps ws c box=∅ := by
  constructor
  · intro zero
    have total := fresh_count ps ws c box
    rw [zero,map_zero] at total
    exact Finset.card_eq_zero.mp (by exact_mod_cast total.symm)
  · intro empty
    apply Finset.sum_eq_zero
    intro p hp
    obtain ⟨boxMem,absent⟩ := Finset.mem_filter.mp hp
    have no : ¬verify ps ws c p=true := by
      intro yes
      have mem : p∈arrivals ps ws c box :=
        Finset.mem_filter.mpr ⟨boxMem,Bool.and_eq_true_iff.mpr ⟨absent,yes⟩⟩
      simp [empty] at mem
    simp [score,no]

theorem factor_iff (ps : Pins (m+k)) (ws : List Window) (c : Fin 3) (box : Ray) :
    AxisFramePolynomial.polynomial ps ws c box =
      (if tailOK m ps then rename (embed k) (AxisFramePolynomial.polynomial (prefixPins m ps) ws c box)*suffix m k
       else 0) ↔ arrivals ps ws c box=∅ := by
  rw [split,← fresh_zero]; simp

/-- A conflicting late pin can still admit a ray appearing in that frame. -/
theorem conflicting_tail :
    let ps := RectangularRayQueries.diagonalPin 0
    tailOK (k:=1) 0 ps=false ∧ AxisFramePolynomial.polynomial ps [] 0 (7,1,1)≠0 := by
  dsimp only
  let ps := RectangularRayQueries.diagonalPin 0
  have conflict : tailOK (k:=1) 0 ps=false := by decide
  refine ⟨conflict,?_⟩
  change AxisFramePolynomial.polynomial ps [] 0 (7,1,1)≠0
  rw [split (m:=0) (k:=1)]
  simp only [conflict,Bool.false_eq_true,ite_false,zero_add,ne_eq]
  have mem : (7,1,1)∈arrivals (m:=0) (k:=1) ps [] 0 (7,1,1) :=
    Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr le_rfl,by decide⟩
  exact fun h => Finset.ne_empty_of_mem mem ((fresh_zero (m:=0) (k:=1) ..).mp h)

end D5.S3.Geometry.AngularReadouts.CentralTailPolynomial
