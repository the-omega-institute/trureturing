/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantNumeratorTape
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantNumeratorTape
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A fixed one-tape machine obtains the signed-lift test directly from delimited physical numerator bits. It detects zero numerators internally and uses exactly the encoded length plus one local instruction. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantMaskTape

namespace D5.S3.Geometry.AngularReadouts.KleinOctantNumeratorTape
set_option autoImplicit false

open KleinOctantResidueAutomaton KleinOctantSynchronousRows KleinOctantSynchronousWeights
open KleinOctantGridReadback KleinOctantResidueReadback TernarySupportTransfer
open KleinOctantMaskTape (Control)
variable {m b : ℕ}

inductive Phase where
  | boundary
  | payload (allZero : Bool)
  | inside (allZero : Bool)
  deriving DecidableEq, Fintype

abbrev State (A : Machine) := Phase × Control A
def step (A : Machine) : State A → Bool → State A
  | (.boundary,st),false => (.payload true,st)
  | (.boundary,st),true => (.boundary,KleinOctantMaskTape.step A st true)
  | (.inside z,st),false => (.payload z,st)
  | (.inside z,st),true => (.boundary,KleinOctantMaskTape.step A st z)
  | (.payload z,st),x => (.inside (z && !x),st)

def initial (A : Machine) : State A := (.boundary,KleinOctantMaskTape.start A)
def finish (A : Machine) (s : State A) := decide (s.1=Phase.boundary) && KleinOctantMaskTape.finish A s.2

/-- Each digit is tagged with zero. A single one in tag position ends a numeral. -/
def numeral (bits : List Bool) := bits.flatMap (fun v => [false,v])++[true]
def flagged (bits : List Bool) := bits.all (!·)

private theorem inside (A : Machine) (bits : List Bool) (z : Bool) (st : Control A) :
    (numeral bits).foldl (step A) (.inside z,st)=(.boundary,KleinOctantMaskTape.step A st (z && flagged bits)) := by
  induction bits generalizing z with
  | nil => simp [numeral,step,flagged]
  | cons x xs ih =>
    change (numeral xs).foldl (step A) (.inside (z && !x),st)=_
    rw [ih]
    simp [flagged,Bool.and_assoc]

private theorem one (A : Machine) (bits : List Bool) (st : Control A) :
    (numeral bits).foldl (step A) (.boundary,st)=(.boundary,KleinOctantMaskTape.step A st (flagged bits)) := by
  cases bits with
  | nil => rfl
  | cons v xs =>
    change (numeral xs).foldl (step A) (.inside (true && !v),st)=_
    rw [inside]
    simp [flagged]

theorem scan (A : Machine) (words : List (List Bool)) (st : Control A) :
    (words.flatMap numeral).foldl (step A) (.boundary,st)=
      (.boundary,(words.map flagged).foldl (KleinOctantMaskTape.step A) st) := by
  induction words generalizing st with
  | nil => rfl
  | cons x xs ih => rw [List.flatMap_cons,List.foldl_append,one,ih,List.map_cons,List.foldl_cons]

def digits (w : Word m b) (i : Fin (m+1)) (j : Fin 107) :=
  List.ofFn fun h => decide (w h (physical i j)≠0)

def words (w : Word m b) :=
  (List.finRange (m+1)).flatMap fun i => List.ofFn (digits w i)
def input (w : Word m b) := (words w).flatMap numeral

theorem flags (w : Word m b) :
    (words w).map flagged=(List.ofFn (maskOf w)).flatMap KleinOctantMaskTape.encode := by
  have bit (i j) : flagged (digits w i j)=decide (j∈maskOf w i) := by
    apply Bool.eq_iff_iff.mpr
    simp [flagged,digits,List.all_eq_true,List.mem_ofFn,maskOf]
  unfold words
  rw [List.map_flatMap,List.ofFn_eq_map,List.flatMap_map]
  apply List.flatMap_congr
  intro i _
  rw [List.map_ofFn]
  exact congrArg List.ofFn (funext (bit i))

theorem input_length (w : Word m b) : (input w).length=(m+1)*107*(2*b+1) := by
  have nlen (bits : List Bool) : (numeral bits).length=2*bits.length+1 := by
    induction bits with
    | nil => rfl
    | cons v vs ih =>
      change ((numeral vs).length+1)+1=2*(vs.length+1)+1
      rw [ih]; omega
  have eq (ws : List (List Bool)) (same : ∀ s ∈ ws, s.length=b) :
      (ws.flatMap numeral).length=ws.length*(2*b+1) := by
    induction ws with
    | nil => simp
    | cons s ss ih =>
      rw [List.flatMap_cons,List.length_append,nlen,same s (by simp),ih (fun a h => same a (by simp [h])),
        List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_comm]
  have blocks (xs : List (Fin (m+1))) : (xs.flatMap (fun i => List.ofFn (digits w i))).length=xs.length*107 := by
    induction xs with
    | nil => rfl
    | cons i ss ih => simp only [List.flatMap_cons,List.length_append,List.length_ofFn,ih,List.length_cons]; omega
  unfold input
  rw [eq,words,blocks,List.length_finRange]
  intro s hs
  obtain ⟨i,_,h⟩ := List.mem_flatMap.mp hs
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp h
  exact List.length_ofFn

noncomputable def tape (A : Machine) : Complexity.Machine := by
  let _ := Fintype.ofFinite (State A)
  exact FiniteControlBitScan.machine (initial A) (step A) (finish A)

theorem time (A : Machine) (xs : List Bool) :
    (∃ t, Complexity.runInput (tape A) (xs.length+1) xs=
      some (finish A (xs.foldl (step A) (initial A)),t)) ∧
    (∀ fuel≤xs.length, Complexity.runInput (tape A) fuel xs=none) := by
  let _ := Fintype.ofFinite (State A)
  exact FiniteControlBitScan.exact_time (initial A) (step A) (finish A) xs

theorem binary_in_p (A : Machine) : Complexity.InP (fun xs => finish A (xs.foldl (step A) (initial A))=true) := by
  let _ := Fintype.ofFinite (State A)
  exact FiniteControlBitScan.in_p (initial A) (step A) (finish A)

theorem geometric : ∃ A : Machine, ∀ {m b} (d : Fin b → Digit) (w : Word m b), 0<readWord d →
    (admissible d w ↔ rowsMatch lines d w (fun _ => 0) ∧ pinned w ∧ ¬zeroAt w tipCell ∧
      ∃ t, Complexity.runInput (tape A) ((m+1)*107*(2*b+1)+1) (input w)=some (true,t)) := by
  obtain ⟨A,test⟩ := fixed_machine
  refine ⟨A,?_⟩
  intro m b d w hd
  rw [test d w hd]
  repeat' apply and_congr_right; intro _
  obtain ⟨t,h⟩ := (time A (input w)).1
  rw [input_length] at h
  simp only [input,initial,scan,finish,decide_true,Bool.true_and,flags] at h
  change _=some (KleinOctantMaskTape.readBits A ((List.ofFn (maskOf w)).flatMap KleinOctantMaskTape.encode),t) at h
  rw [KleinOctantMaskTape.encoded] at h
  constructor
  · intro yes
    exact ⟨t,yes ▸ h⟩
  · rintro ⟨u,hu⟩
    exact congrArg Prod.fst (Option.some.inj (h.symm.trans hu))


end D5.S3.Geometry.AngularReadouts.KleinOctantNumeratorTape
