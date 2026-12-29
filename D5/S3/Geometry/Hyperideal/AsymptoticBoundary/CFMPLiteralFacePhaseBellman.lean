/- GID: D5/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPLiteralFacePhaseBellman
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/AsymptoticBoundary/CFMPLiteralFacePhaseBellman
   mirror-E: none(waiver:exact-boundary-certificate)
   anchors: []
   utility: none
   digest: Actual fourteen-cell face-phase ring states and exact rational Bellman supersolution. -/
import D5.S3.Geometry.Hyperideal.ActualCornerTransport
import Mathlib.Tactic
import Mathlib.Data.Fintype.Prod
set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 10000
open scoped BigOperators
namespace D5.S3.Geometry.Hyperideal.AsymptoticBoundary.CFMPLiteralFacePhaseBellman
open D5.S3.Geometry.Hyperideal.ActualCornerTransport

abbrev Cell := Fin 14
abbrev Owner := Fin 9

/-- Literal whole-face mates, same face label and identity face slots. -/
def mate (t : Cell) (f : Fin 4) : Cell :=
  ((#[#[7,9,13,12],#[8,11,12,9],#[9,13,7,10],#[10,7,11,8],#[11,12,8,13],#[12,8,10,11],#[13,10,9,7],#[0,3,2,6],#[1,5,4,3],#[2,0,6,1],#[3,6,5,2],#[4,1,3,5],#[5,4,1,0],#[6,2,0,4]] : Array (Array (Cell))).getD t.val #[]).getD f.val 0

def pairing : Pairing Cell where
  p := fun o=>(mate o.1 o.2,o.2)
  involutive := by
    rintro ⟨t,f⟩
    fin_cases f <;> revert t <;> decide
  fixedPointFree := by
    rintro ⟨t,f⟩
    fin_cases f <;> revert t <;> decide
  sigma := fun _=>Equiv.refl _
  compatible := by intros; rfl

def labels (t : Cell) (j : Fin 6) : Owner :=
  ((#[#[0,1,2,3,4,5],#[0,1,2,6,7,8],#[0,1,2,3,4,8],#[0,1,2,3,7,8],#[0,1,2,6,7,5],#[0,1,2,6,7,5],#[0,1,2,3,4,5],#[0,1,2,3,4,5],#[0,1,2,6,7,8],#[0,1,2,3,4,8],#[0,1,2,3,7,8],#[0,1,2,6,7,5],#[0,1,2,6,7,5],#[0,1,2,3,4,5]] : Array (Array (Owner))).getD t.val #[]).getD j.val 0
def slotLabel (o : Occurrence Cell) : Owner := labels o.1 o.2
def representative : Owner→Occurrence Cell :=
  ![(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,3),(1,4),(1,5)]

/-- Each literal face slot preserves the declared owner label. -/
theorem label_mate (i : Slot Cell) :
    slotLabel (edge i)=slotLabel (edge (J pairing i)) := by
  rcases i with ⟨⟨t,f⟩,r⟩
  fin_cases f <;> fin_cases r <;> revert t <;> decide

theorem label_rel {o z : Occurrence Cell}
    (h : Relation.EqvGen (edgeRel pairing) o z) : slotLabel o=slotLabel z := by
  induction h with
  | rel _ _ h =>
    obtain ⟨i,hi,hj⟩ := h
    rw [←hi,←hj]
    exact label_mate i
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

def ownerIndex : GlobalEdge pairing→Owner :=
  Quotient.lift slotLabel (fun _ _ h=>label_rel h)

/-- A finite parent route from each occurrence to its owner representative. -/
def hopFace (t : Cell) (j : Fin 6) : Fin 4 :=
  ((#[#[2,1,1,0,0,0],#[2,3,1,0,0,0],#[2,1,1,0,2,0],#[3,3,1,1,2,3],#[3,1,2,0,2,3],#[3,3,2,1,0,0],#[2,1,2,1,0,3],#[3,1,2,0,0,0],#[2,1,1,0,0,0],#[3,1,1,1,0,3],#[2,3,1,0,2,0],#[2,1,2,1,0,3],#[3,3,1,0,2,3],#[2,3,2,1,2,0]] : Array (Array (Fin 4))).getD t.val #[]).getD j.val 0
def hopSlot (t : Cell) (j : Fin 6) : Fin 3 :=
  ((#[#[2,2,1,0,1,2],#[2,1,1,0,1,2],#[2,2,1,0,0,2],#[2,1,1,0,0,0],#[2,2,1,0,0,0],#[2,1,1,0,1,2],#[2,2,1,0,1,0],#[2,2,1,0,1,2],#[2,2,1,0,1,2],#[2,2,1,0,1,0],#[2,1,1,0,0,2],#[2,2,1,0,1,0],#[2,1,1,0,0,0],#[2,1,1,0,0,2]] : Array (Array (Fin 3))).getD t.val #[]).getD j.val 0
def hop (o : Occurrence Cell) : Slot Cell :=
  ((o.1,hopFace o.1 o.2),hopSlot o.1 o.2)

theorem hop_edge (o : Occurrence Cell) : edge (hop o)=o := by
  rcases o with ⟨t,j⟩
  fin_cases j <;> revert t <;> decide

def next (o : Occurrence Cell) : Occurrence Cell :=
  if o=representative (slotLabel o) then o else edge (J pairing (hop o))

theorem next_preserves_owner (o : Occurrence Cell) : P pairing o=P pairing (next o) := by
  unfold next
  split
  · rfl
  · apply Quotient.sound
    apply Relation.EqvGen.rel
    exact ⟨hop o,hop_edge o,rfl⟩

def walk : ℕ→Occurrence Cell→Occurrence Cell
  | 0, o => o
  | n+1, o => walk n (next o)

theorem walk_preserves_owner (n : ℕ) (o : Occurrence Cell) :
    P pairing o=P pairing (walk n o) := by
  induction n generalizing o with
  | zero => rfl
  | succ n ih =>
    exact (next_preserves_owner o).trans (ih (next o))

/-- The finite rank certificate decreases by one along every nontrivial owner hop. -/
def routeRank (t : Cell) (j : Fin 6) : ℕ :=
  ((#[#[0,0,0,0,0,0],#[2,2,6,0,0,0],#[6,4,2,2,2,2],#[4,6,4,2,4,2],#[2,2,6,2,2,4],#[6,4,4,2,2,2],#[4,6,2,4,2,2],#[5,7,3,1,1,1],#[3,5,5,1,1,1],#[3,1,1,1,3,1],#[7,5,3,3,3,3],#[5,3,5,1,3,3],#[1,1,7,3,1,1],#[1,3,1,3,1,3]] : Array (Array (ℕ))).getD t.val #[]).getD j.val 0

def rankOf (o : Occurrence Cell) : ℕ := routeRank o.1 o.2

theorem rank_zero_iff (o : Occurrence Cell) :
    rankOf o=0 ↔ o=representative (slotLabel o) := by
  rcases o with ⟨t,j⟩
  fin_cases j <;> revert t <;> decide

theorem rank_next (o : Occurrence Cell) :
    o≠representative (slotLabel o) → rankOf (next o)+1=rankOf o := by
  rcases o with ⟨t,j⟩
  fin_cases j <;> revert t <;> decide

theorem rank_bound (o : Occurrence Cell) : rankOf o≤7 := by
  rcases o with ⟨t,j⟩
  fin_cases j <;> revert t <;> decide

theorem next_label (o : Occurrence Cell) : slotLabel (next o)=slotLabel o :=
  (congrArg ownerIndex (next_preserves_owner o)).symm

theorem walk_reaches (n : ℕ) (o : Occurrence Cell) (h : rankOf o≤n) :
    walk n o=representative (slotLabel o) := by
  induction n generalizing o with
  | zero =>
    have hz : rankOf o=0 := by omega
    exact (rank_zero_iff o).mp hz
  | succ n ih =>
    have hl : rankOf (next o)≤n := by
      by_cases ho : o=representative (slotLabel o)
      · have hz := (rank_zero_iff o).mpr ho
        have hn : next o=o := ite_eq_left ho
        rw [hn,hz]
        omega
      · have hd := rank_next o ho
        omega
    calc
      walk (n+1) o = walk n (next o) := rfl
      _ = representative (slotLabel (next o)) := ih (next o) hl
      _ = representative (slotLabel o) := congrArg representative (next_label o)

/-- Every occurrence reaches its representative in the certified finite bound. -/
theorem walk_to_rep (o : Occurrence Cell) :
    walk 7 o=representative (slotLabel o) :=
  walk_reaches 7 o (rank_bound o)

theorem slotLabel_rep (e : Owner) : slotLabel (representative e)=e := by
  fin_cases e <;> rfl

/-- Exact quotient-owner identification: no supplied abstract label map
or unpaired-cell assumption. -/
def actualOwnerEquiv : GlobalEdge pairing ≃ Owner where
  toFun := ownerIndex
  invFun := fun e=>P pairing (representative e)
  left_inv := by
    intro e
    refine Quotient.inductionOn e ?_
    intro o
    change P pairing (representative (slotLabel o))=P pairing o
    rw [←walk_to_rep o]
    exact (walk_preserves_owner 7 o).symm
  right_inv := by intro e; exact slotLabel_rep e

theorem ownerIndex_occurrence (o : Occurrence Cell) :
    actualOwnerEquiv (P pairing o)=slotLabel o := rfl

/-- Exact owner occurrence degree, computed on all 84 local slots. -/
def degree (e : Owner) : ℕ :=
  (Finset.univ.filter fun o : Occurrence Cell=>slotLabel o=e).card

theorem degree_table (e : Owner) :
    degree e=(![14,14,14,8,6,8,6,8,6] : Owner→ℕ) e := by
  fin_cases e <;> decide

theorem same_owner_iff (o z : Occurrence Cell) :
    P pairing o=P pairing z↔slotLabel o=slotLabel z := by
  constructor
  · intro h
    exact congrArg actualOwnerEquiv h
  · intro h
    exact actualOwnerEquiv.injective h

/-- Actual degree counts literal quotient equality, rather than a
supplied owner prepartition. -/
noncomputable def actualDegree (e : Owner) : ℕ := by
  classical
  exact (Finset.univ.filter fun o : Occurrence Cell =>
      P pairing o=P pairing (representative e)).card

theorem actual_degree_table (e : Owner) :
    actualDegree e=(![14,14,14,8,6,8,6,8,6] : Owner→ℕ) e := by
  classical
  rw [←degree_table]
  unfold actualDegree degree
  apply congrArg Finset.card
  ext o
  simp [same_owner_iff,slotLabel_rep]

abbrev State := Fin 84

/-- Positive-side representative of an actual paired-face slot. -/
def stateSlot (s : State) : Slot Cell :=
  ((Fin.ofNat 14 (s.val/12),Fin.ofNat 4 (s.val/3)),Fin.ofNat 3 s.val)

def stateIndex (i : Slot Cell) : State :=
  let t := i.1.1
  let f := i.1.2
  let k := if t.val<7 then t else mate t f
  Fin.ofNat 84 (12*k.val+3*f.val+i.2.val)

theorem state_index_pair (i : Slot Cell) :
    stateIndex (J pairing i)=stateIndex i := by
  rcases i with ⟨⟨t,f⟩,r⟩
  fin_cases f <;> fin_cases r <;> revert t <;> decide

theorem state_index_rep (s : State) : stateIndex (stateSlot s)=s := by
  fin_cases s <;> decide

theorem state_rep_complete (i : Slot Cell) :
    i=stateSlot (stateIndex i) ∨ i=J pairing (stateSlot (stateIndex i)) := by
  rcases i with ⟨⟨t,f⟩,r⟩
  fin_cases f <;> fin_cases r <;> revert t <;> decide

def stateOwner (s : State) : Owner := slotLabel (edge (stateSlot s))

theorem state_actual_owner (s : State) :
    actualOwnerEquiv (P pairing (edge (stateSlot s)))=stateOwner s := rfl

def successor (s : State) : State :=
  (#[39,30,81,0,79,22,1,4,59,2,5,8,63,54,45,12,43,70,13,16,11,14,17,20,3,78,21,24,7,58,25,28,83,26,29,32,75,66,33,36,31,82,37,40,71,38,41,44,15,42,69,48,19,10,49,52,47,50,53,56,51,18,9,60,55,46,61,64,35,62,65,68,27,6,57,72,67,34,73,76,23,74,77,80] : Array State).getD s.val 0

def predecessor (s : State) : State :=
  (#[3,6,9,24,7,10,73,28,11,62,53,20,15,18,21,48,19,22,61,52,23,26,5,80,27,30,33,72,31,34,1,40,35,38,77,68,39,42,45,0,43,46,49,16,47,14,65,56,51,54,57,60,55,58,13,64,59,74,29,8,63,66,69,12,67,70,37,76,71,50,17,44,75,78,81,36,79,82,25,4,83,2,41,32] : Array State).getD s.val 0

def directedCell (s : State) : Cell :=
  (#[0,0,0,9,0,0,13,13,0,12,12,12,1,1,1,11,1,1,12,12,1,9,9,9,2,2,2,13,2,2,7,7,2,10,10,10,3,3,3,7,3,3,11,11,3,8,8,8,4,4,4,12,4,4,8,8,4,13,13,13,5,5,5,8,5,5,10,10,5,11,11,11,6,6,6,10,6,6,9,9,6,7,7,7] : Array Cell).getD s.val 0

def directedSlot (s : State) : Slot Cell :=
  ((directedCell s,(stateSlot s).1.2),(stateSlot s).2)

theorem directed_slot_index (s : State) :
    stateIndex (directedSlot s)=s := by
  fin_cases s <;> decide

theorem actual_forward_sector (s : State) :
    edge (J pairing (directedSlot s))=edge (directedSlot (successor s)) ∧
    (J pairing (directedSlot s)).1.2≠(directedSlot (successor s)).1.2 := by
  fin_cases s <;> decide

theorem successor_inverse (s : State) :
    successor (predecessor s)=s ∧ predecessor (successor s)=s := by
  fin_cases s <;> decide

def ringList (e : Owner) : List State :=
  (#[[8,59,56,47,44,71,68,35,32,83,80,23,20,11],[5,22,17,70,65,46,41,82,77,34,29,58,53,10],[4,79,76,67,64,55,52,19,16,43,40,31,28,7],[0,39,36,75,72,27,24,3],[1,30,25,78,73,6],[2,81,74,57,50,69,62,9],[12,63,60,51,48,15],[13,54,49,42,37,66,61,18],[14,45,38,33,26,21]] : Array (List State)).getD e.val []

theorem ring_membership (e : Owner) (s : State) :
    s∈ringList e ↔ stateOwner s=e := by
  fin_cases e <;> revert s <;> decide

theorem ring_nodup (e : Owner) : (ringList e).Nodup := by
  fin_cases e <;> decide

theorem ring_successor_list (e : Owner) :
    (ringList e).map successor=(ringList e).drop 1++(ringList e).take 1 := by
  fin_cases e <;> decide

theorem ring_length (e : Owner) :
    (ringList e).length=(![14,14,14,8,6,8,6,8,6] : Owner→ℕ) e := by
  fin_cases e <;> decide

/-- Both child states are the other two slots in the actual same paired face. -/
def childOne (s : State) : State :=
  Fin.ofNat 84 (3*(s.val/3)+(s.val+1)%3)

def childTwo (s : State) : State :=
  Fin.ofNat 84 (3*(s.val/3)+(s.val+2)%3)

theorem actual_child_slots (s : State) :
    (stateSlot (childOne s)).1=(stateSlot s).1 ∧
    (stateSlot (childTwo s)).1=(stateSlot s).1 ∧
    (stateSlot (childOne s)).2≠(stateSlot s).2 ∧
    (stateSlot (childTwo s)).2≠(stateSlot s).2 ∧
    (stateSlot (childOne s)).2≠(stateSlot (childTwo s)).2 := by
  fin_cases s <;> decide

/-- Current-two interior detours exclude the five consecutive old/apex
positions centered at the state. -/
def allowed (s z : State) : Bool :=
  decide (z≠s ∧ z≠successor s ∧ z≠successor (successor s) ∧
    z≠predecessor s ∧ z≠predecessor (predecessor s))

def options (s : State) : List State :=
  (ringList (stateOwner s)).filter (allowed s)

theorem options_iff (s z : State) :
    z∈options s ↔ stateOwner z=stateOwner s ∧
      z≠s ∧ z≠successor s ∧ z≠successor (successor s) ∧
      z≠predecessor s ∧ z≠predecessor (predecessor s) := by
  rw [options,List.mem_filter,ring_membership]
  simp [allowed]

theorem options_length (s : State) :
    (options s).length+5=(![14,14,14,8,6,8,6,8,6] : Owner→ℕ) (stateOwner s) := by
  fin_cases s <;> decide

def potentialNum (s : State) : ℕ :=
  (#[8,19,8,10,4,4,38,4,4,10,4,4,19,8,19,27,4,4,10,4,4,27,4,4,8,19,19,10,4,4,27,4,4,38,4,4,8,8,19,10,4,4,10,4,4,38,4,4,19,8,8,38,4,4,10,4,4,10,4,4,19,8,8,27,4,4,10,4,4,10,4,4,8,19,8,10,4,4,27,4,4,10,4,4] : Array ℕ).getD s.val 0

def potential (s : State) : ℚ := (potentialNum s : ℚ)/10

def reciprocalSum (U : State→ℚ) (s : State) : ℚ :=
  ((options s).map fun z=>(1+U (childOne z)+U (childTwo z))⁻¹).sum

def fractionSum : List ℕ→ℕ×ℕ
  | []=>(0,1)
  | d::ds=>let p:=fractionSum ds; (p.2+d*p.1,d*p.2)

theorem fraction_den_pos (ds : List ℕ) (h : ∀ d∈ds,0<d) :
    0<(fractionSum ds).2 := by
  induction ds with
  | nil => decide
  | cons d ds ih =>
    exact Nat.mul_pos (h d (by simp)) (ih (fun x hx=>h x (by simp [hx])))

theorem fraction_sum_correct (ds : List ℕ) (h : ∀ d∈ds,0<d) :
    ((fractionSum ds).1:ℚ)/(fractionSum ds).2 =
      (ds.map fun d : ℕ=>(d:ℚ)⁻¹).sum := by
  induction ds with
  | nil => norm_num [fractionSum]
  | cons d ds ih =>
    have hd : 0<d := h d (by simp)
    have hs : ∀ z∈ds,0<z := fun z hz=>h z (by simp [hz])
    have hp := fraction_den_pos ds hs
    have hdq : (d:ℚ)≠0 := by exact_mod_cast hd.ne'
    have hpq : ((fractionSum ds).2:ℚ)≠0 := by exact_mod_cast hp.ne'
    simp only [fractionSum,Nat.cast_add,Nat.cast_mul,List.map_cons,List.sum_cons,←ih hs]
    field_simp

def denominators (s : State) : List ℕ :=
    (options s).map fun z=>10+potentialNum (childOne z)+potentialNum (childTwo z)

def rowFraction (s : State) : ℕ×ℕ := fractionSum (denominators s)

theorem denominators_pos (s : State) (d : ℕ) (h : d∈denominators s) : 0<d := by
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
  omega

/-- Exact integer cross-multiplication for the 84 rational rows. -/
theorem integer_certificate (s : State) :
    41*(rowFraction s).2≤40*potentialNum s*(rowFraction s).1 := by
  fin_cases s <;> decide

theorem potential_num_pos (s : State) : 0<potentialNum s := by
  fin_cases s <;> decide

theorem potential_pos (s : State) : 0<potential s := by
  unfold potential
  apply div_pos _ (by norm_num)
  exact_mod_cast potential_num_pos s

theorem reciprocal_potential_factor (z : State) :
    (1+potential (childOne z)+potential (childTwo z))⁻¹=
      10*((10+potentialNum (childOne z)+potentialNum (childTwo z):ℕ):ℚ)⁻¹ := by
  have hp : (0:ℚ)<10+(potentialNum (childOne z):ℚ)+potentialNum (childTwo z) := by positivity
  have hq : (0:ℚ)<1+(potentialNum (childOne z):ℚ)/10+(potentialNum (childTwo z):ℚ)/10 := by positivity
  unfold potential
  push_cast
  field_simp [hp.ne',hq.ne']

theorem reciprocalSum_potential_eq (s : State) :
    reciprocalSum potential s =
      10*((rowFraction s).1:ℚ)/(rowFraction s).2 := by
  have hh := fraction_sum_correct (denominators s) (denominators_pos s)
  unfold rowFraction
  rw [mul_div_assoc,hh]
  unfold reciprocalSum denominators
  simp only [List.map_map,Function.comp_def,reciprocal_potential_factor,List.sum_map_mul_left]

/-- All actual finite-state rational strict supersolution inequalities. -/
theorem strict_certificate (s : State) :
    (41/40:ℚ)≤potential s*reciprocalSum potential s := by
  have hd : 0<(rowFraction s).2 := fraction_den_pos (denominators s) (denominators_pos s)
  have hdq : (0:ℚ)<(rowFraction s).2 := by exact_mod_cast hd
  have hq : (41:ℚ)*(rowFraction s).2≤40*(potentialNum s:ℚ)*(rowFraction s).1 := by
    exact_mod_cast integer_certificate s
  calc
    (41/40:ℚ)≤((potentialNum s:ℚ)*(rowFraction s).1)/(rowFraction s).2 :=
      (div_le_div_iff₀ (by norm_num) hdq).2 (by simpa [mul_comm,mul_left_comm,mul_assoc] using hq)
    _=potential s*reciprocalSum potential s := by
      rw [reciprocalSum_potential_eq]
      unfold potential
      ring

/-- The two literal unique options of the obstructing owner compression. -/
theorem forced_options :
    options 6=[25] ∧ options 45=[26] ∧
    stateOwner 6=4 ∧ stateOwner 45=8 ∧
    stateOwner (childOne 25)=8 ∧ stateOwner (childTwo 25)=3 ∧
    stateOwner (childOne 26)=3 ∧ stateOwner (childTwo 26)=4 := by decide

theorem owner_constant_impossible (U : Owner→ℚ)
    (hU : ∀ e,0≤U e)
    (h : ∀ s,1≤U (stateOwner s)*reciprocalSum (fun z=>U (stateOwner z)) s) :
    False := by
  have h1 := h 6
  have h2 := h 45
  rcases forced_options with ⟨h6,h45,hO6,hO45,h251,h252,h261,h262⟩
  simp only [hO6,reciprocalSum,h6,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,add_zero,h251,h252] at h1
  simp only [hO45,reciprocalSum,h45,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,add_zero,h261,h262] at h2
  have hp1 : 0<1+U 8+U 3 := by linarith [hU 8,hU 3]
  have hp2 : 0<1+U 3+U 4 := by linarith [hU 3,hU 4]
  have h1' : 1+U 8+U 3≤U 4 := by
    have hh := (le_div_iff₀ hp1).mp (show (1:ℚ)≤U 4/(1+U 8+U 3) by simpa [div_eq_mul_inv] using h1)
    simpa using hh
  have h2' : 1+U 3+U 4≤U 8 := by
    have hh := (le_div_iff₀ hp2).mp (show (1:ℚ)≤U 8/(1+U 3+U 4) by simpa [div_eq_mul_inv] using h2)
    simpa using hh
  linarith [hU 3]

end D5.S3.Geometry.Hyperideal.AsymptoticBoundary.CFMPLiteralFacePhaseBellman
