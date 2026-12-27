/- GID: D5/S3/Combinatorics/Probability/SynchronousParityErasure
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Probability/SynchronousParityErasure
   mirror-E: none(waiver:joint-finite-parity-observation)
   anchors: []
   utility: none
   digest: Literal joint flat-face parity fibres, diagnostic coverage and overlapping sample-set identifiability. -/
import D5.S3.Combinatorics.Probability.ParityBlockObservation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace D5.S3.Combinatorics.Probability.SynchronousParityErasure
open D5.S3.Combinatorics.Probability.ParityBlockObservation
noncomputable section
set_option autoImplicit false

variable {I J L : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype L] [DecidableEq L]
variable {Q : J → Type*} [∀ j,Fintype (Q j)] [∀ j,DecidableEq (Q j)]

abbrev Panel (I L : Type*) := L → Cube I

/-- Literal intersection of singleton face labels over exactly the specified raw rows. -/
def readout (sample : J → Finset L) (φ : ∀ j,Cube I → Q j)
    (x : Panel I L) : ∀ j,Finset (Q j) :=
  fun j => Finset.univ.filter fun a => ∀ r ∈ sample j, φ j (x r)=a

def rowCover (sample : J → Finset L) (face : J → Finset I) (r : L) : Prop :=
  ∀ i : I, ∃ j : J, r∈sample j ∧ i∈face j

def diagnostic (sample : J → Finset L) (face : J → Finset I)
    (Y : ∀ j,Finset (Q j)) (r : L) : Prop :=
  ∀ i : I, ∃ j : J, r∈sample j ∧ i∈face j ∧ (Y j).Nonempty

def panelWeight (w : Cube I → ℝ) (x : Panel I L) : ℝ :=
  ∏ r : L, w (x r)

def jointLaw (sample : J → Finset L) (φ : ∀ j,Cube I → Q j)
    (w : Cube I → ℝ) (Y : ∀ j,Finset (Q j)) : ℝ := by
  classical
  exact ∑ x : Panel I L, if readout sample φ x=Y then panelWeight w x else 0

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
private theorem readout_mem (sample : J → Finset L) (φ : ∀ j,Cube I → Q j)
    (x : Panel I L) (j : J) (a : Q j) :
    a∈readout sample φ x j ↔ ∀ r∈sample j,φ j (x r)=a := by
  simp [readout]

omit [Fintype I] in
private theorem flip_twice (i : I) (x : Cube I) : ParityBlockObservation.flip i (ParityBlockObservation.flip i x)=x := by
  funext j
  by_cases h : j=i <;> simp [ParityBlockObservation.flip,h,add_assoc,show (1 : ZMod 2)+1=0 by decide]

private theorem flip_parity (i : I) (x : Cube I) : parity (ParityBlockObservation.flip i x)=parity x+1 := by
  unfold parity ParityBlockObservation.flip
  rw [Finset.sum_add_distrib]
  simp

private theorem even_flip_local (i : I) (x : Cube I) : evenLaw (ParityBlockObservation.flip i x)=oddLaw x := by
  unfold evenLaw oddLaw
  rw [flip_parity]
  have h : parity x=0 ∨ parity x=1 := by
    have hv : (parity x).val < 2 := ZMod.val_lt _
    have hz : (parity x).val=0 ∨ (parity x).val=1 := by omega
    rcases hz with hz | hz
    · left; rw [←ZMod.natCast_zmod_val (parity x),hz]; simp
    · right; rw [←ZMod.natCast_zmod_val (parity x),hz]; simp
  rcases h with h | h <;> simp [h,show (1 : ZMod 2)+1=0 by decide]

def panelFlip (f : L → I) (x : Panel I L) : Panel I L :=
  fun r => ParityBlockObservation.flip (f r) (x r)

private def panelFlipEquiv (f : L → I) : Equiv.Perm (Panel I L) where
  toFun := panelFlip f
  invFun := panelFlip f
  left_inv := fun x => funext fun r => flip_twice (f r) (x r)
  right_inv := fun x => funext fun r => flip_twice (f r) (x r)

omit [DecidableEq L] in
private theorem panel_flip_weight (f : L → I) (x : Panel I L) :
    panelWeight evenLaw (panelFlip f x)=panelWeight oddLaw x := by
  unfold panelWeight panelFlip
  apply Finset.prod_congr rfl
  intro r _
  exact even_flip_local (f r) (x r)

omit [DecidableEq J] in
private theorem fibre_flip_eq
    (sample : J → Finset L) (φ : ∀ j,Cube I → Q j)
    (Y : ∀ j,Finset (Q j)) (f : L → I)
    (hf : ∀ x : Panel I L, readout sample φ x=Y → readout sample φ (panelFlip f x)=Y) :
    jointLaw sample φ evenLaw Y=jointLaw sample φ oddLaw Y := by
  classical
  have he (x : Panel I L) :
      readout sample φ (panelFlip f x)=Y ↔ readout sample φ x=Y := by
    constructor
    · intro h
      have h' := hf (panelFlip f x) h
      have hh : panelFlip f (panelFlip f x)=x := (panelFlipEquiv f).left_inv x
      rwa [hh] at h'
    · exact hf x
  unfold jointLaw
  calc
    (∑ x : Panel I L, if readout sample φ x=Y then panelWeight evenLaw x else 0) =
      ∑ x : Panel I L, if readout sample φ (panelFlipEquiv f x)=Y then
        panelWeight evenLaw (panelFlipEquiv f x) else 0 :=
      (Equiv.sum_comp (panelFlipEquiv f) (fun x => if readout sample φ x=Y then panelWeight evenLaw x else 0)).symm
    _ = ∑ x : Panel I L, if readout sample φ x=Y then panelWeight oddLaw x else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      change (if readout sample φ (panelFlip f x)=Y then panelWeight evenLaw (panelFlip f x) else 0)=_
      rw [panel_flip_weight]
      by_cases h : readout sample φ x=Y
      · simp [h,(he x).2 h]
      · have h' : ¬readout sample φ (panelFlip f x)=Y := fun hh => h ((he x).1 hh)
        simp [h,h']

omit [DecidableEq J] in
/-- Every missing-row block can be flipped separately across arbitrary overlapping
sample sets. This preserves each full literal token and exchanges the parity laws. -/
theorem overlapping_missing_row_joint_eq
    (sample : J → Finset L) (face : J → Finset I) (φ : ∀ j,Cube I → Q j)
    (hfactor : ∀ j x y, φ j x=φ j y ↔ ∀ i∈face j,x i=y i)
    (hmiss : ∀ r : L, ∃ i : I, ∀ j, r∈sample j → i∉face j) :
    jointLaw sample φ evenLaw=jointLaw sample φ oddLaw := by
  classical
  choose f hf using hmiss
  funext Y
  apply fibre_flip_eq sample φ Y f
  intro x hx
  rw [←hx]
  funext j
  ext a
  simp only [readout_mem]
  have hEq (r : L) (hr : r∈sample j) : φ j (panelFlip f x r)=φ j (x r) := by
    apply (hfactor j _ _).2
    intro i hi
    have hn : i ≠ f r := fun h => hf r j hr (h ▸ hi)
    simp [panelFlip,ParityBlockObservation.flip,hn]
  constructor <;> intro h r hr
  · rw [←hEq r hr]; exact h r hr
  · rw [hEq r hr]; exact h r hr

omit [Fintype I] [Fintype J] [DecidableEq J] [∀ j,Fintype (Q j)] [∀ j,DecidableEq (Q j)] in
private theorem common_flip_eq_iff (face : J → Finset I) (φ : ∀ j,Cube I → Q j)
    (hfactor : ∀ j x y, φ j x=φ j y ↔ ∀ i∈face j,x i=y i)
    (j : J) (i : I) (x y : Cube I) :
    φ j (ParityBlockObservation.flip i x)=φ j (ParityBlockObservation.flip i y) ↔ φ j x=φ j y := by
  rw [hfactor,hfactor]
  constructor <;> intro h a ha
  · have hh := h a ha
    exact add_right_cancel hh
  · exact congrArg (fun v : ZMod 2 => v + if a=i then 1 else 0) (h a ha)

omit [Fintype I] [Fintype J] [DecidableEq J] in
/-- A common missing bit of the nonempty output faces is an exact fibre
involution, because bottom faces remain bottom under the common flip. -/
theorem synchronous_missing_token_flip
    (face : J → Finset I) (φ : ∀ j,Cube I → Q j)
    (hfactor : ∀ j x y, φ j x=φ j y ↔ ∀ i∈face j,x i=y i)
    (r0 : L) (x : Panel I L) (i : I)
    (hi : ∀ j, (readout (fun _ : J => (Finset.univ : Finset L)) φ x j).Nonempty → i∉face j) :
    readout (fun _ : J => (Finset.univ : Finset L)) φ (panelFlip (fun _ => i) x)=
      readout (fun _ : J => (Finset.univ : Finset L)) φ x := by
  classical
  funext j
  by_cases hn : (readout (fun _ : J => (Finset.univ : Finset L)) φ x j).Nonempty
  · ext a
    simp only [readout_mem]
    have he (r : L) : φ j (ParityBlockObservation.flip i (x r))=φ j (x r) := by
      apply (hfactor j _ _).2
      intro u hu
      have hne : u≠i := fun h => hi j hn (h ▸ hu)
      simp [ParityBlockObservation.flip,hne]
    constructor <;> intro h r hr
    · rw [←he r]; exact h r hr
    · change φ j (ParityBlockObservation.flip i (x r))=a
      rw [he r]; exact h r hr
  · ext a
    constructor
    · intro ha
      exfalso
      apply hn
      refine ⟨φ j (x r0), (readout_mem _ _ _ _ _).2 ?_⟩
      intro r _
      apply (common_flip_eq_iff face φ hfactor j i (x r) (x r0)).1
      have h1 := (readout_mem _ _ _ _ _).1 ha r (Finset.mem_univ r)
      have h2 := (readout_mem _ _ _ _ _).1 ha r0 (Finset.mem_univ r0)
      exact h1.trans h2.symm
    · intro ha
      exact False.elim (hn ⟨a,ha⟩)

omit [DecidableEq J] in
/-- Complete nondiagnostic output mass is identical, not merely the
separate marginal face laws. The flipped bit may depend on the token. -/
theorem synchronous_nondiagnostic_joint_eq
    (face : J → Finset I) (φ : ∀ j,Cube I → Q j)
    (hfactor : ∀ j x y, φ j x=φ j y ↔ ∀ i∈face j,x i=y i)
    (r0 : L) (Y : ∀ j,Finset (Q j))
    (hn : ¬diagnostic (fun _ : J => (Finset.univ : Finset L)) face Y r0) :
    jointLaw (fun _ : J => (Finset.univ : Finset L)) φ evenLaw Y=
      jointLaw (fun _ : J => (Finset.univ : Finset L)) φ oddLaw Y := by
  classical
  have hm : ∃ i : I, ∀ j, (Y j).Nonempty → i∉face j := by
    unfold diagnostic at hn
    push Not at hn
    obtain ⟨i,hi⟩ := hn
    refine ⟨i,?_⟩
    intro j hy hf
    rw [hi j (Finset.mem_univ _) hf] at hy
    simp at hy
  obtain ⟨i,hi⟩:=hm
  apply fibre_flip_eq _ _ Y (fun _ => i)
  intro x hx
  have hmiss : ∀ j, (readout (fun _ : J => (Finset.univ : Finset L)) φ x j).Nonempty → i∉face j := by
    rw [hx]; exact hi
  rw [synchronous_missing_token_flip face φ hfactor r0 x i hmiss, hx]

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
/-- Under overlapping sample sets, a covered diagnostic row is uniquely
identified by its complete literal output token. -/
theorem diagnostic_row_identified
    (sample : J → Finset L) (face : J → Finset I) (φ : ∀ j,Cube I → Q j)
    (hfactor : ∀ j x y, φ j x=φ j y ↔ ∀ i∈face j,x i=y i)
    (x y : Panel I L) (r : L)
    (h : readout sample φ x=readout sample φ y)
    (hd : diagnostic sample face (readout sample φ x) r) :
    x r=y r := by
  funext i
  obtain ⟨j,hr,hf,a,ha⟩:=hd i
  have hx := (readout_mem _ _ _ _ _).1 ha r hr
  have hy : a∈readout sample φ y j := by rw [←h]; exact ha
  have hy' := (readout_mem _ _ _ _ _).1 hy r hr
  exact (hfactor j _ _).1 (hx.trans hy'.symm) i hf

def constantPanel (x : Cube I) : Panel I L := fun _ => x

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
/-- Common-panel diagnosis occurs exactly at constant panels when
the union of the synchronous menu covers the entire block set. -/
theorem synchronous_diagnostic_iff_constant
    (face : J → Finset I) (φ : ∀ j,Cube I → Q j)
    (hfactor : ∀ j x y, φ j x=φ j y ↔ ∀ i∈face j,x i=y i)
    (r0 : L) (x : Panel I L)
    (hc : rowCover (fun _ : J => (Finset.univ : Finset L)) face r0) :
    diagnostic (fun _ : J => (Finset.univ : Finset L)) face (readout (fun _ : J => (Finset.univ : Finset L)) φ x) r0 ↔
      x=constantPanel (x r0) := by
  constructor
  · intro h
    funext r i
    obtain ⟨j,_,hi,a,ha⟩:=h i
    have hr := (readout_mem _ _ _ _ _).1 ha r (Finset.mem_univ r)
    have hr0 := (readout_mem _ _ _ _ _).1 ha r0 (Finset.mem_univ r0)
    exact (hfactor j _ _).1 (hr.trans hr0.symm) i hi
  · intro h i
    obtain ⟨j,hj,hi⟩:=hc i
    refine ⟨j,hj,hi,φ j (x r0),?_⟩
    apply (readout_mem _ _ _ _ _).2
    intro r _
    conv_lhs => rw [h]
    rfl

omit [DecidableEq J] in
/-- On a covering common-panel menu each constant-panel token has exactly one
raw tuple in its fibre; the probability is the exact kth power. -/
theorem synchronous_constant_token_mass
    (face : J → Finset I) (φ : ∀ j,Cube I → Q j)
    (hfactor : ∀ j x y, φ j x=φ j y ↔ ∀ i∈face j,x i=y i)
    (r0 : L) (hc : rowCover (fun _ : J => (Finset.univ : Finset L)) face r0)
    (w : Cube I → ℝ) (x : Cube I) :
    jointLaw (fun _ : J => (Finset.univ : Finset L)) φ w
      (readout (fun _ : J => (Finset.univ : Finset L)) φ (constantPanel (L:=L) x))=
      w x ^ Fintype.card L := by
  classical
  let z : Panel I L := constantPanel x
  let sample : J → Finset L := fun _ => Finset.univ
  have hd (r : L) : diagnostic sample face (readout sample φ z) r := by
    intro i
    obtain ⟨j,_,hi⟩:=hc i
    refine ⟨j,Finset.mem_univ _,hi,φ j x,?_⟩
    exact (readout_mem _ _ _ _ _).2 (fun _ _ => rfl)
  have hf (u : Panel I L) (h : readout sample φ u=readout sample φ z) : u=z := by
    funext r
    exact diagnostic_row_identified sample face φ hfactor z u r h.symm (hd r) |>.symm
  change jointLaw sample φ w (readout sample φ z)=_
  unfold jointLaw
  rw [Finset.sum_eq_single z]
  · simp [panelWeight,z,constantPanel]
  · intro b _ hb
    have hne : readout sample φ b≠readout sample φ z := fun h => hb (hf b h)
    simp [hne]
  · simp

omit [DecidableEq J] in
/-- When any raw row of an arbitrary overlapping sample-set menu is covered,
the actual constant-panel token has positive even mass and zero odd mass. -/
theorem overlapping_covered_row_joint_ne
    (sample : J → Finset L) (face : J → Finset I) (φ : ∀ j,Cube I → Q j)
    (hfactor : ∀ j x y, φ j x=φ j y ↔ ∀ i∈face j,x i=y i)
    (i0 : I) (r : L) (hc : rowCover sample face r) :
    jointLaw sample φ evenLaw ≠ jointLaw sample φ oddLaw := by
  classical
  let u : Cube I := fun _ => 0
  let z : Panel I L := constantPanel u
  let Y := readout sample φ z
  have hd : diagnostic sample face Y r := by
    intro i
    obtain ⟨j,hr,hi⟩:=hc i
    refine ⟨j,hr,hi,φ j u,?_⟩
    exact (readout_mem _ _ _ _ _).2 (fun _ _ => rfl)
  have hzero : oddLaw u=0 := by simp [oddLaw,u,parity]
  have hpos : 0<evenLaw u := by
    have hp : parity u=0 := by simp [u,parity]
    change 0 < (if parity u=0 then 2/(Fintype.card (Cube I):ℝ) else 0)
    simp only [hp,ite_true]
    positivity
  have hOdd : jointLaw sample φ oddLaw Y=0 := by
    unfold jointLaw
    apply Finset.sum_eq_zero
    intro x _
    split
    next h =>
      have hx : x r=u := (diagnostic_row_identified sample face φ hfactor z x r h.symm hd).symm
      unfold panelWeight
      exact Finset.prod_eq_zero (Finset.mem_univ r) (by rw [hx,hzero])
    next _ => rfl
  have hEven : 0<jointLaw sample φ evenLaw Y := by
    have he := (parity_laws_disjoint i0).1
    unfold jointLaw
    have hnonneg (x : Panel I L) : 0≤(if readout sample φ x=Y then panelWeight evenLaw x else 0) := by
      split
      · exact Finset.prod_nonneg (fun r _ => he (x r))
      · exact le_rfl
    have hz : 0 < (if readout sample φ z=Y then panelWeight evenLaw z else 0) := by
      simp only [Y,ite_true,panelWeight,z,constantPanel]
      exact Finset.prod_pos (fun _ _ => hpos)
    exact hz.trans_le (Finset.single_le_sum (fun x _ => hnonneg x) (Finset.mem_univ z))
  intro h
  rw [congrFun h Y,hOdd] at hEven
  exact (lt_irrefl 0) hEven

omit [DecidableEq J] in
/-- Complete joint equality is exactly absence of a fully covered raw row,
even when the face sample sets are arbitrary overlapping nonempty panels. -/
theorem overlapping_joint_eq_iff_missing_rows
    (sample : J → Finset L) (face : J → Finset I) (φ : ∀ j,Cube I → Q j)
    (hfactor : ∀ j x y, φ j x=φ j y ↔ ∀ i∈face j,x i=y i)
    (i0 : I) :
    jointLaw sample φ evenLaw=jointLaw sample φ oddLaw ↔
      ∀ r : L, ∃ i : I, ∀ j, r∈sample j → i∉face j := by
  classical
  constructor
  · intro H r
    by_contra h
    have hc : rowCover sample face r := by
      intro i
      by_contra hn
      apply h
      refine ⟨i,?_⟩
      intro j hr hi
      exact hn ⟨j,hr,hi⟩
    exact overlapping_covered_row_joint_ne sample face φ hfactor i0 r hc H
  · exact overlapping_missing_row_joint_eq sample face φ hfactor

omit [DecidableEq J] in
/-- Summing the distinct diagnostic constant-token masses gives the exact
same-panel diagnostic reveal probability in either parity. -/
theorem synchronous_diagnostic_mass
    (face : J → Finset I) (φ : ∀ j,Cube I → Q j)
    (hfactor : ∀ j x y, φ j x=φ j y ↔ ∀ i∈face j,x i=y i)
    (i0 : I) (r0 : L) (hc : rowCover (fun _ : J => (Finset.univ : Finset L)) face r0) :
    let p : ℝ := (2/(Fintype.card (Cube I):ℝ))^(Fintype.card L-1)
    (∑ x : Cube I, jointLaw (fun _ : J => (Finset.univ : Finset L)) φ evenLaw
      (readout (fun _ : J => (Finset.univ : Finset L)) φ (constantPanel (L:=L) x)))=p ∧
    (∑ x : Cube I, jointLaw (fun _ : J => (Finset.univ : Finset L)) φ oddLaw
      (readout (fun _ : J => (Finset.univ : Finset L)) φ (constantPanel (L:=L) x)))=p := by
  classical
  have hk : 0<Fintype.card L := Fintype.card_pos_iff.mpr ⟨r0⟩
  obtain ⟨n,hn⟩ : ∃ n : ℕ,Fintype.card L=n+1 := ⟨Fintype.card L-1,by omega⟩
  let c : ℝ := 2/(Fintype.card (Cube I):ℝ)
  have he (x : Cube I) : evenLaw x^(Fintype.card L)=c^n*evenLaw x := by
    rw [hn]
    change (if parity x=0 then c else 0)^(n+1)=c^n*(if parity x=0 then c else 0)
    by_cases h : parity x=0 <;> simp [h,pow_succ]
  have ho (x : Cube I) : oddLaw x^(Fintype.card L)=c^n*oddLaw x := by
    rw [hn]
    change (if parity x=0 then 0 else c)^(n+1)=c^n*(if parity x=0 then 0 else c)
    by_cases h : parity x=0 <;> simp [h,pow_succ]
  have hnorm := parity_laws_disjoint i0
  dsimp only
  constructor
  · simp_rw [synchronous_constant_token_mass face φ hfactor r0 hc,he,←Finset.mul_sum,hnorm.2.2.1]
    simp [c,hn]
  · simp_rw [synchronous_constant_token_mass face φ hfactor r0 hc,ho,←Finset.mul_sum,hnorm.2.2.2.1]
    simp [c,hn]

/-- The full finite joint-output total variation (half the L1 difference)
is exactly the reveal probability on a covering same-panel menu. -/
theorem synchronous_joint_total_variation
    (face : J → Finset I) (φ : ∀ j,Cube I → Q j)
    (hfactor : ∀ j x y, φ j x=φ j y ↔ ∀ i∈face j,x i=y i)
    (i0 : I) (r0 : L) (hc : rowCover (fun _ : J => (Finset.univ : Finset L)) face r0) :
    (∑ Y : (∀ j,Finset (Q j)),
      |jointLaw (fun _ : J => (Finset.univ : Finset L)) φ evenLaw Y-
        jointLaw (fun _ : J => (Finset.univ : Finset L)) φ oddLaw Y|)/2 =
      (2/(Fintype.card (Cube I):ℝ))^(Fintype.card L-1) := by
  classical
  let sample : J → Finset L := fun _ => Finset.univ
  let f : Cube I → (∀ j,Finset (Q j)) := fun x => readout sample φ (constantPanel x)
  let D := Finset.univ.image f
  have hd (x : Cube I) : diagnostic sample face (f x) r0 := by
    intro i
    obtain ⟨j,hr,hi⟩:=hc i
    refine ⟨j,hr,hi,φ j x,?_⟩
    exact (readout_mem _ _ _ _ _).2 (fun _ _ => rfl)
  have hf : Function.Injective f := by
    intro x y h
    exact diagnostic_row_identified sample face φ hfactor
      (constantPanel x) (constantPanel y) r0 h (hd x)
  have hz (Y : ∀ j,Finset (Q j)) (hm : Y∉D) :
      |jointLaw sample φ evenLaw Y-jointLaw sample φ oddLaw Y|=0 := by
    by_cases hdiag : diagnostic sample face Y r0
    · have hn (z : Panel I L) : readout sample φ z≠Y := by
        intro he
        have hd' : diagnostic sample face (readout sample φ z) r0 := by rwa [he]
        have hconst := (synchronous_diagnostic_iff_constant face φ hfactor r0 z hc).1 hd'
        apply hm
        exact Finset.mem_image.mpr ⟨z r0,Finset.mem_univ _,by
          change readout sample φ (constantPanel (z r0))=Y
          rw [←hconst]; exact he⟩
      have hh (w : Cube I → ℝ) : jointLaw sample φ w Y=0 := by
        unfold jointLaw
        simp [hn]
      rw [hh,hh,sub_self,abs_zero]
    · rw [synchronous_nondiagnostic_joint_eq face φ hfactor r0 Y hdiag,sub_self,abs_zero]
  let E := jointLaw sample φ evenLaw
  let O := jointLaw sample φ oddLaw
  have hs : (∑ Y∈D, |E Y-O Y|) = ∑ Y, |E Y-O Y| :=
    Finset.sum_subset (Finset.subset_univ D) (fun Y _ hm => hz Y hm)
  have hr (x : Cube I) : |E (f x)-O (f x)| = E (f x)+O (f x) := by
    dsimp [E,O,f]
    rw [synchronous_constant_token_mass face φ hfactor r0 hc,
      synchronous_constant_token_mass face φ hfactor r0 hc]
    have hnorm := parity_laws_disjoint i0
    have hk : 0<Fintype.card L := Fintype.card_pos_iff.mpr ⟨r0⟩
    by_cases hp : parity x=0
    · have h0 : oddLaw x=0 := by simp [oddLaw,hp]
      rw [h0,zero_pow hk.ne',sub_zero,abs_of_nonneg (pow_nonneg (hnorm.1 x) _),add_zero]
    · have h0 : evenLaw x=0 := by simp [evenLaw,hp]
      rw [h0,zero_pow hk.ne',zero_sub,abs_neg,abs_of_nonneg (pow_nonneg (hnorm.2.1 x) _),zero_add]
  have ha := synchronous_diagnostic_mass face φ hfactor i0 r0 hc
  dsimp only at ha
  change (∑ Y,|E Y-O Y|)/2=_
  rw [←hs]
  change (∑ Y∈Finset.univ.image f, |E Y-O Y|)/2=_
  rw [Finset.sum_image (fun _ _ _ _ h => hf h)]
  simp_rw [hr]
  rw [Finset.sum_add_distrib]
  change ((∑ x : Cube I, jointLaw sample φ evenLaw (f x))+
      ∑ x : Cube I, jointLaw sample φ oddLaw (f x))/2=_
  rw [ha.1,ha.2]
  ring

end
end D5.S3.Combinatorics.Probability.SynchronousParityErasure
