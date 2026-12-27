/- GID: D5/S3/Combinatorics/Probability/GraphParityReadout
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Probability/GraphParityReadout
   mirror-E: none(waiver:finite-graph-readout-count)
   anchors: []
   utility: none
   digest: Exact graph-anchor parity observation failure fibres, disjoint successful tokens, and joint total variation via independent sets. -/
import D5.S3.Combinatorics.Probability.SynchronousParityErasure
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FinCases

open scoped BigOperators
namespace D5.S3.Combinatorics.Probability.GraphParityReadout
open ParityBlockObservation SynchronousParityErasure
noncomputable section
set_option autoImplicit false

variable {V : Type*} [Fintype V] [DecidableEq V]

abbrev Edge (G : Finset (V × V)) := {uv : V × V // uv ∈ G}
abbrev RawPanel (V : Type*) := Panel (Fin 2) (Option V)
abbrev Token (G : Finset (V × V)) := Option (Edge G) → Finset (ZMod 2)

/-- None denotes the anchor raw row and anchor observation. Edge observations
read the anchor and both endpoint rows. -/
def graphSample (G : Finset (V × V)) : Option (Edge G) → Finset (Option V)
  | none => {none}
  | some uv => {none, some uv.val.1, some uv.val.2}

def graphLabel (G : Finset (V × V)) : Option (Edge G) → Cube (Fin 2) → ZMod 2
  | none, x => x 0
  | some _, x => x 1

def graphToken (G : Finset (V × V)) (x : RawPanel V) : Token G :=
  readout (graphSample G) (graphLabel G) x

def selected (x : RawPanel V) : Finset V :=
  Finset.univ.filter fun v => x (some v) 0 = x none 0

def independent (G : Finset (V × V)) (S : Finset V) : Prop :=
  ∀ uv ∈ G, ¬ (uv.1 ∈ S ∧ uv.2 ∈ S)

def failure (G : Finset (V × V)) (x : RawPanel V) : Prop :=
  ∀ uv : Edge G, graphToken G x (some uv) = ∅

def homogeneous (e : ZMod 2) (x : RawPanel V) : Prop :=
  ∀ r, parity (x r) = e

local instance homogeneousDecidable (e : ZMod 2) (x : RawPanel V) : Decidable (homogeneous e x) := Classical.propDecidable _
local instance failureDecidable (G : Finset (V × V)) (x : RawPanel V) : Decidable (failure G x) := Classical.propDecidable _

private theorem bit_cases (a : ZMod 2) : a=0 ∨ a=1 := by
  have h : a.val < 2 := ZMod.val_lt _
  have h' : a.val=0 ∨ a.val=1 := by omega
  rcases h' with h' | h'
  · left; rw [←ZMod.natCast_zmod_val a,h']; simp
  · right; rw [←ZMod.natCast_zmod_val a,h']; simp

private theorem bit_add_self (a : ZMod 2) : a+a=0 := by
  rcases bit_cases a with rfl | rfl
  · norm_num
  · decide

private theorem bit_add_one_ne (a : ZMod 2) : a+1≠a := by
  intro h
  have hz : (1:ZMod 2)=0 := add_left_cancel (show a+1=a+0 by simp [h])
  exact (by decide : (1:ZMod 2)≠0) hz

private theorem bit_ne_eq (a b : ZMod 2) (h : a≠b) : a=b+1 := by
  rcases bit_cases a with rfl | rfl <;> rcases bit_cases b with rfl | rfl <;>
    simp_all [show (1:ZMod 2)+1=0 by decide]

private def word (e a : ZMod 2) : Cube (Fin 2) := fun i => if i=0 then a else a+e

private theorem word_parity (e a : ZMod 2) : parity (word e a)=e := by
  simp [parity,Fin.sum_univ_two,word,←add_assoc,bit_add_self]

private theorem word_second (e : ZMod 2) (x : Cube (Fin 2)) (h : parity x=e) :
    x 1=x 0+e := by
  have h' : x 0+x 1=e := by simpa [parity,Fin.sum_univ_two] using h
  calc
    x 1 = x 0+(x 0+x 1) := by rw [←add_assoc,bit_add_self,zero_add]
    _ = x 0+e := by rw [h']

private theorem word_reconstruct (e : ZMod 2) (x : Cube (Fin 2)) (h : parity x=e) :
    x=word e (x 0) := by
  funext i
  fin_cases i <;> simp [word,word_second e x h]

private theorem second_eq_iff (e : ZMod 2) (x y : Cube (Fin 2))
    (hx : parity x=e) (hy : parity y=e) : x 1=y 1 ↔ x 0=y 0 := by
  rw [word_second e x hx,word_second e y hy]
  exact add_right_cancel_iff

/-- The actual anchor singleton always recovers its first bit. -/
theorem graph_anchor_token (G : Finset (V × V)) (x : RawPanel V) :
    graphToken G x none={x none 0} := by
  ext a
  simp [graphToken,readout,graphSample,graphLabel,eq_comm]

/-- The actual edge token is a singleton exactly when both endpoint rows
agree with the anchor on the selected bit, and is empty otherwise. -/
theorem graph_edge_token (G : Finset (V × V)) (x : RawPanel V) (e : ZMod 2)
    (h : homogeneous e x) (uv : Edge G) :
    graphToken G x (some uv) =
      if uv.val.1 ∈ selected x ∧ uv.val.2 ∈ selected x then {x none 1} else ∅ := by
  classical
  have h1 := second_eq_iff e (x (some uv.val.1)) (x none) (h _) (h _)
  have h2 := second_eq_iff e (x (some uv.val.2)) (x none) (h _) (h _)
  by_cases hs : uv.val.1 ∈ selected x ∧ uv.val.2 ∈ selected x
  · have hs1 : x (some uv.val.1) 0=x none 0 := by simpa [selected] using hs.1
    have hs2 : x (some uv.val.2) 0=x none 0 := by simpa [selected] using hs.2
    ext a
    simp [graphToken,readout,graphSample,graphLabel,hs,h1.mpr hs1,h2.mpr hs2,eq_comm]
  · simp only [hs,ite_false]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a ha
    have he : x none 1=a ∧ x (some uv.val.1) 1=a ∧ x (some uv.val.2) 1=a := by
      simpa [graphToken,readout,graphSample,graphLabel] using ha
    apply hs
    constructor
    · simpa [selected] using h1.mp (he.2.1.trans he.1.symm)
    · simpa [selected] using h2.mp (he.2.2.trans he.1.symm)

/-- Failure of every actual edge observation is exactly an independent
selected set on homogeneous parity panels. -/
theorem graph_failure_iff (G : Finset (V × V)) (x : RawPanel V) (e : ZMod 2)
    (h : homogeneous e x) : failure G x ↔ independent G (selected x) := by
  classical
  unfold failure independent
  constructor
  · intro H uv hu
    have he := H ⟨uv,hu⟩
    rw [graph_edge_token G x e h] at he
    intro hs
    simp [hs] at he
  · intro H uv
    simp only [graph_edge_token G x e h,H uv.val uv.property,ite_false]

private def mkPanel (e : ZMod 2) (p : ZMod 2 × Finset V) : RawPanel V
  | none => word e p.1
  | some v => word e (if v∈p.2 then p.1 else p.1+1)

omit [Fintype V] in
private theorem mkPanel_homogeneous (e : ZMod 2) (p : ZMod 2 × Finset V) :
    homogeneous e (mkPanel e p) := by
  intro r
  cases r <;> exact word_parity _ _

private theorem mkPanel_selected (e : ZMod 2) (p : ZMod 2 × Finset V) :
    selected (mkPanel e p)=p.2 := by
  ext v
  by_cases h : v∈p.2 <;> simp [selected,mkPanel,word,h]

private theorem mkPanel_reconstruct (e : ZMod 2) (x : RawPanel V) (h : homogeneous e x) :
    mkPanel e (x none 0, selected x)=x := by
  funext r
  cases r with
  | none => exact (word_reconstruct e (x none) (h none)).symm
  | some v =>
    have hx : x (some v) = word e (x (some v) 0) := word_reconstruct e _ (h _)
    have hb : (if v∈selected x then x none 0 else x none 0+1)=x (some v) 0 := by
      by_cases he : x (some v) 0=x none 0
      · simp [selected,he]
      · simp [selected,bit_ne_eq _ _ he]
    rw [show mkPanel e (x none 0,selected x) (some v)=
      word e (if v∈selected x then x none 0 else x none 0+1) by rfl,hb,←hx]

private def failureEquiv (G : Finset (V × V)) (e : ZMod 2) :
    {x : RawPanel V // homogeneous e x ∧ failure G x} ≃
      ZMod 2 × {S : Finset V // independent G S} where
  toFun x := (x.val none 0, ⟨selected x.val,(graph_failure_iff G x.val e x.property.1).mp x.property.2⟩)
  invFun p :=
    ⟨mkPanel e (p.1,p.2.val), mkPanel_homogeneous e _,
      (graph_failure_iff G _ e (mkPanel_homogeneous e _)).mpr
        (by rw [mkPanel_selected]; exact p.2.property)⟩
  left_inv x := by
    apply Subtype.ext
    exact mkPanel_reconstruct e x.val x.property.1
  right_inv p := by
    apply Prod.ext
    · rfl
    · apply Subtype.ext
      exact mkPanel_selected e _

def independentCount (G : Finset (V × V)) : ℕ := by
  classical
  exact Fintype.card {S : Finset V // independent G S}

def failureCount (G : Finset (V × V)) (e : ZMod 2) : ℕ := by
  classical
  exact Fintype.card {x : RawPanel V // homogeneous e x ∧ failure G x}

/-- The exact raw-panel failure fibre has two anchor choices for every
independent selected vertex set, in either hidden parity. -/
theorem graph_failure_card (G : Finset (V × V)) (e : ZMod 2) :
    failureCount G e=2*independentCount G := by
  classical
  unfold failureCount independentCount
  rw [Fintype.card_congr (failureEquiv G e),Fintype.card_prod,ZMod.card]

/-- Select one of the protected normalized parity laws by its parity bit. -/
def parityWeight (e : ZMod 2) : Cube (Fin 2) → ℝ :=
  if e=0 then evenLaw else oddLaw

private theorem cube_card_two : Fintype.card (Cube (Fin 2))=4 := by
  norm_num [Fintype.card_fun,ZMod.card]

private theorem parityWeight_apply (e : ZMod 2) (x : Cube (Fin 2)) :
    parityWeight e x=if parity x=e then (1:ℝ)/2 else 0 := by
  have he : evenLaw x=(if parity x=0 then (1:ℝ)/2 else 0) := by
    change (if parity x=0 then 2/(Fintype.card (Cube (Fin 2)):ℝ) else 0)=_
    rw [cube_card_two]
    norm_num
  have ho : oddLaw x=(if parity x=0 then 0 else (1:ℝ)/2) := by
    change (if parity x=0 then 0 else 2/(Fintype.card (Cube (Fin 2)):ℝ))=_
    rw [cube_card_two]
    norm_num
  rcases bit_cases e with rfl | rfl <;> rcases bit_cases (parity x) with h | h <;>
    simp [parityWeight,he,ho,h]

omit [DecidableEq V] in
private theorem panelWeight_homogeneous (e : ZMod 2) (x : RawPanel V) :
    panelWeight (parityWeight e) x =
      if homogeneous e x then ((1:ℝ)/2)^Fintype.card (Option V) else 0 := by
  classical
  by_cases h : homogeneous e x
  · simp only [h,ite_true,panelWeight]
    have h' (r : Option V) : parityWeight e (x r)=1/2 := by
      rw [parityWeight_apply,h r]
      simp
    simp_rw [h']
    simp
  · simp only [h,ite_false,panelWeight]
    have hn : ∃ r, parity (x r)≠e := by
      unfold homogeneous at h
      push Not at h
      exact h
    obtain ⟨r,hr⟩ := hn
    exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [parityWeight_apply,hr])

def failedToken (G : Finset (V × V)) (Y : Token G) : Prop :=
  ∀ uv : Edge G, Y (some uv)=∅

local instance failedTokenDecidable (G : Finset (V × V)) (Y : Token G) : Decidable (failedToken G Y) := Classical.propDecidable _

/-- Actual failure event probability obtained by summing the protected joint
finite readout over tokens with no nonempty edge label. -/
def failureProbability (G : Finset (V × V)) (e : ZMod 2) : ℝ := by
  classical
  exact ∑ Y : Token G, if failedToken G Y then
    jointLaw (graphSample G) (graphLabel G) (parityWeight e) Y else 0

private theorem failureProbability_raw (G : Finset (V × V)) (e : ZMod 2) :
    failureProbability G e=
      ∑ x : RawPanel V, if failure G x then panelWeight (parityWeight e) x else 0 := by
  classical
  unfold failureProbability
  calc
    _ = ∑ Y : Token G, ∑ x : RawPanel V,
          if failedToken G Y ∧ graphToken G x=Y then panelWeight (parityWeight e) x else 0 := by
      apply Finset.sum_congr rfl
      intro Y _
      by_cases h : failedToken G Y <;> simp [h,jointLaw,graphToken]
    _ = ∑ x : RawPanel V, ∑ Y : Token G,
          if failedToken G Y ∧ graphToken G x=Y then panelWeight (parityWeight e) x else 0 :=
      Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_eq_single (graphToken G x)]
      · simp [failedToken,failure]
      · intro Y _ hy
        simp [show graphToken G x≠Y from fun h => hy h.symm]
      · simp

/-- Exact independent-set failure probability in the actual linked readout,
not merely a count of possible signatures. -/
theorem actual_graph_failure_probability (G : Finset (V × V)) (e : ZMod 2) :
    failureProbability G e=(independentCount G : ℝ)*((1:ℝ)/2)^Fintype.card V := by
  classical
  rw [failureProbability_raw]
  simp_rw [panelWeight_homogeneous]
  have he : (∑ x : RawPanel V,
      if failure G x then if homogeneous e x then ((1:ℝ)/2)^Fintype.card (Option V) else 0 else 0)=
      ∑ x : RawPanel V, if homogeneous e x ∧ failure G x then ((1:ℝ)/2)^Fintype.card (Option V) else 0 := by
    apply Finset.sum_congr rfl
    intro x _
    by_cases h1 : failure G x <;> by_cases h2 : homogeneous e x <;> simp [h1,h2]
  rw [he,←Finset.sum_filter]
  simp only [Finset.sum_const,nsmul_eq_mul]
  have hc : (Finset.univ.filter (fun x : RawPanel V => homogeneous e x ∧ failure G x)).card=failureCount G e := by
    symm
    unfold failureCount
    exact Fintype.card_subtype _
  rw [hc,graph_failure_card,Fintype.card_option,pow_succ,Nat.cast_mul]
  norm_num
  ring

/-- The protected actual linked readout, specialized to the graph menu. -/
def graphLaw (G : Finset (V × V)) (e : ZMod 2) : Token G → ℝ :=
  jointLaw (graphSample G) (graphLabel G) (parityWeight e)

private theorem parityWeight_nonneg (e : ZMod 2) (x : Cube (Fin 2)) :
    0≤parityWeight e x := by
  rw [parityWeight_apply]
  split <;> norm_num

private theorem parityWeight_sum (e : ZMod 2) :
    (∑ x : Cube (Fin 2), parityWeight e x)=1 := by
  have hn := parity_laws_disjoint (0 : Fin 2)
  rcases bit_cases e with rfl | rfl
  · simp only [parityWeight,ite_true]
    exact hn.2.2.1
  · simp only [parityWeight,one_ne_zero,ite_false]
    exact hn.2.2.2.1

private theorem graphLaw_nonneg (G : Finset (V × V)) (e : ZMod 2) (Y : Token G) :
    0≤graphLaw G e Y := by
  classical
  unfold graphLaw jointLaw
  apply Finset.sum_nonneg
  intro x _
  split
  · exact Finset.prod_nonneg (fun _ _ => parityWeight_nonneg _ _)
  · exact le_rfl

private theorem graphLaw_total (G : Finset (V × V)) (e : ZMod 2) :
    (∑ Y : Token G, graphLaw G e Y)=1 := by
  classical
  unfold graphLaw jointLaw
  rw [Finset.sum_comm]
  have hs : ∀ x : RawPanel V,
      (∑ Y : Token G, if readout (graphSample G) (graphLabel G) x=Y then panelWeight (parityWeight e) x else 0)=
        panelWeight (parityWeight e) x := by
    intro x
    rw [Finset.sum_eq_single (graphToken G x)]
    · simp [graphToken]
    · intro Y _ hy
      have hn : readout (graphSample G) (graphLabel G) x≠Y := fun h => hy h.symm
      simp [hn]
    · simp
  simp_rw [hs]
  unfold panelWeight
  rw [← Fintype.prod_sum]
  simp [parityWeight_sum]

private def flipAll (x : RawPanel V) : RawPanel V :=
  panelFlip (fun _ => (1:Fin 2)) x

omit [Fintype V] [DecidableEq V] in
private theorem flipAll_twice (x : RawPanel V) : flipAll (flipAll x)=x := by
  funext r i
  fin_cases i <;>
    simp [flipAll,panelFlip,ParityBlockObservation.flip,add_assoc,show (1 : ZMod 2)+1=0 by decide]

private def flipAllEquiv : Equiv.Perm (RawPanel V) where
  toFun := flipAll
  invFun := flipAll
  left_inv := flipAll_twice
  right_inv := flipAll_twice

private theorem flip_parity_one (x : Cube (Fin 2)) :
    parity (ParityBlockObservation.flip 1 x)=parity x+1 := by
  simp [parity,ParityBlockObservation.flip,Fin.sum_univ_two,add_assoc]

omit [DecidableEq V] in
private theorem flipAll_weight (x : RawPanel V) :
    panelWeight (parityWeight 0) (flipAll x)=panelWeight (parityWeight 1) x := by
  unfold panelWeight
  apply Finset.prod_congr rfl
  intro r _
  change parityWeight 0 (ParityBlockObservation.flip 1 (x r))=parityWeight 1 (x r)
  rw [parityWeight_apply,parityWeight_apply,flip_parity_one]
  rcases bit_cases (parity (x r)) with h | h <;>
    simp [h,show (1 : ZMod 2)+1=0 by decide]

private theorem failure_flipAll_token (G : Finset (V × V)) (x : RawPanel V)
    (hf : failedToken G (graphToken G x)) : graphToken G (flipAll x)=graphToken G x := by
  funext j
  cases j with
  | none =>
    rw [graph_anchor_token,graph_anchor_token]
    simp [flipAll,panelFlip,ParityBlockObservation.flip]
  | some uv =>
    rw [hf uv]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro a ha
    have ha' : a+1 ∈ graphToken G x (some uv) := by
      simp only [graphToken,readout,Finset.mem_filter,Finset.mem_univ,true_and] at ha ⊢
      intro r hr
      have h := ha r hr
      simp only [graphLabel,flipAll,panelFlip,ParityBlockObservation.flip,ite_true] at h ⊢
      calc
        x r 1=(x r 1+1)+1 := by rw [add_assoc,show (1 : ZMod 2)+1=0 by decide,add_zero]
        _=a+1 := by rw [h]
    rw [hf uv] at ha'
    exact Finset.notMem_empty _ ha'

/-- All failed tokens have identical masses under the two actual hidden
parity laws: a common flip of the second bit preserves the entire token. -/
theorem graph_failed_token_joint_eq (G : Finset (V × V)) (Y : Token G)
    (hf : failedToken G Y) : graphLaw G 0 Y=graphLaw G 1 Y := by
  classical
  have he (x : RawPanel V) : graphToken G (flipAll x)=Y ↔ graphToken G x=Y := by
    constructor
    · intro h
      have h' : failedToken G (graphToken G (flipAll x)) := by rwa [h]
      have ht := failure_flipAll_token G (flipAll x) h'
      rw [flipAll_twice,h] at ht
      exact ht
    · intro h
      have h' : failedToken G (graphToken G x) := by rwa [h]
      rw [failure_flipAll_token G x h',h]
  unfold graphLaw jointLaw
  calc
    (∑ x : RawPanel V, if readout (graphSample G) (graphLabel G) x=Y then
      panelWeight (parityWeight 0) x else 0) =
      ∑ x : RawPanel V, if readout (graphSample G) (graphLabel G) (flipAllEquiv x)=Y then
        panelWeight (parityWeight 0) (flipAllEquiv x) else 0 :=
      (Equiv.sum_comp flipAllEquiv (fun x => if readout (graphSample G) (graphLabel G) x=Y then
        panelWeight (parityWeight 0) x else 0)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro x _
      change (if graphToken G (flipAll x)=Y then panelWeight (parityWeight 0) (flipAll x) else 0)=
        if graphToken G x=Y then panelWeight (parityWeight 1) x else 0
      rw [flipAll_weight]
      by_cases h : graphToken G x=Y
      · simp [h,(he x).2 h]
      · simp [h,show ¬ graphToken G (flipAll x)=Y from fun hh => h ((he x).1 hh)]

private theorem graphLaw_pos_fibre (G : Finset (V × V)) (e : ZMod 2) (Y : Token G)
    (hp : 0<graphLaw G e Y) :
    ∃ x : RawPanel V, homogeneous e x ∧ graphToken G x=Y := by
  classical
  by_contra h
  have hz : graphLaw G e Y=0 := by
    unfold graphLaw jointLaw
    apply Finset.sum_eq_zero
    intro x _
    change (if graphToken G x=Y then panelWeight (parityWeight e) x else 0)=0
    by_cases ht : graphToken G x=Y
    · have hn : ¬ homogeneous e x := fun hh => h ⟨x,hh,ht⟩
      simp [ht,panelWeight_homogeneous,hn]
    · simp [ht]
  rw [hz] at hp
  exact (lt_irrefl _) hp

/-- Every successful actual graph token has zero mass in at least one parity. -/
theorem graph_success_exclusive (G : Finset (V × V)) (Y : Token G)
    (hf : ¬failedToken G Y) : graphLaw G 0 Y=0 ∨ graphLaw G 1 Y=0 := by
  classical
  by_contra h
  push Not at h
  obtain ⟨x,hx,hxt⟩ := graphLaw_pos_fibre G 0 Y
    (lt_of_le_of_ne (graphLaw_nonneg G 0 Y) (Ne.symm h.1))
  obtain ⟨y,hy,hyt⟩ := graphLaw_pos_fibre G 1 Y
    (lt_of_le_of_ne (graphLaw_nonneg G 1 Y) (Ne.symm h.2))
  unfold failedToken at hf
  push Not at hf
  obtain ⟨uv,hu⟩ := hf
  have hb0 : x none 0=y none 0 := by
    have he := congrFun (hxt.trans hyt.symm) none
    rw [graph_anchor_token,graph_anchor_token] at he
    simpa using he
  have hxs : graphToken G x (some uv)={x none 1} := by
    rw [graph_edge_token G x 0 hx]
    split
    · rfl
    · rename_i hn
      have hzero : Y (some uv)=∅ := by
        rw [←hxt,graph_edge_token G x 0 hx]
        simp [hn]
      rw [hzero] at hu
      exact False.elim (hu.ne_empty rfl)
  have hys : graphToken G y (some uv)={y none 1} := by
    rw [graph_edge_token G y 1 hy]
    split
    · rfl
    · rename_i hn
      have hzero : Y (some uv)=∅ := by
        rw [←hyt,graph_edge_token G y 1 hy]
        simp [hn]
      rw [hzero] at hu
      exact False.elim (hu.ne_empty rfl)
  have hb1 : x none 1=y none 1 := by
    have he := congrFun (hxt.trans hyt.symm) (some uv)
    rw [hxs,hys] at he
    simpa using he
  have hp0 := hx none
  have hp1 := hy none
  simp only [parity,Fin.sum_univ_two,hb0,hb1] at hp0
  simp only [parity,Fin.sum_univ_two] at hp1
  exact (by decide : (0:ZMod 2)≠1) (hp0.symm.trans hp1)

/-- Exact TV of the actual linked graph-anchor observation, expressed by
the independent-set integer. This is a finite graph counting identity. -/
theorem actual_graph_total_variation (G : Finset (V × V)) :
    (∑ Y : Token G, |graphLaw G 0 Y-graphLaw G 1 Y|)/2 =
      1-(independentCount G : ℝ)*((1:ℝ)/2)^Fintype.card V := by
  classical
  have he (Y : Token G) : |graphLaw G 0 Y-graphLaw G 1 Y|=
      graphLaw G 0 Y+graphLaw G 1 Y-
      (if failedToken G Y then graphLaw G 0 Y else 0)-
      (if failedToken G Y then graphLaw G 1 Y else 0) := by
    by_cases h : failedToken G Y
    · rw [graph_failed_token_joint_eq G Y h]
      simp [h]
    · rcases graph_success_exclusive G Y h with hz | hz
      · rw [hz,zero_sub,abs_neg,abs_of_nonneg (graphLaw_nonneg G 1 Y)]
        simp [h]
      · rw [hz,sub_zero,abs_of_nonneg (graphLaw_nonneg G 0 Y)]
        simp [h]
  simp_rw [he,Finset.sum_sub_distrib,Finset.sum_add_distrib,graphLaw_total]
  change (1+1-failureProbability G 0-failureProbability G 1)/2=_
  rw [actual_graph_failure_probability,actual_graph_failure_probability]
  ring

end
end D5.S3.Combinatorics.Probability.GraphParityReadout
