/- GID: D5/S3/Combinatorics/Probability/PairwiseParityErasure
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Probability/PairwiseParityErasure
   mirror-E: none(waiver:finite-pairwise-parity-fibre)
   anchors: []
   utility: none
   digest: Literal pairwise singleton readout fibres are affine, and actual opposite-parity joint token masses are equal or exclusive. -/
import D5.S3.Combinatorics.Probability.SynchronousParityErasure

open scoped BigOperators
namespace D5.S3.Combinatorics.Probability.PairwiseParityErasure
open ParityBlockObservation SynchronousParityErasure
noncomputable section
set_option autoImplicit false

variable {I J L : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype L] [DecidableEq L]

/-- Each channel uses one or two raw rows; equal endpoints are a singleton. -/
def pairSample (ends : J → L × L) (j : J) : Finset L :=
  {(ends j).1,(ends j).2}

/-- Each channel reads a single binary block. -/
def pairLabel (bit : J → I) (j : J) (x : Cube I) : ZMod 2 := x (bit j)

abbrev PairToken (J : Type*) := J → Finset (ZMod 2)

def pairReadout (ends : J → L × L) (bit : J → I) (x : Panel I L) : PairToken J :=
  readout (pairSample ends) (pairLabel bit) x

def pairLaw (ends : J → L × L) (bit : J → I) (w : Cube I → ℝ) (Y : PairToken J) : ℝ :=
  jointLaw (pairSample ends) (pairLabel bit) w Y

/-- The literal common-label/empty token of two binary values. -/
def pairValue (a b : ZMod 2) : Finset (ZMod 2) :=
  if a=b then {a} else ∅

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
/-- Actual protected readout agrees with the literal pair token even for
repeated endpoints. -/
theorem pair_readout_value (ends : J → L × L) (bit : J → I)
    (x : Panel I L) (j : J) :
    pairReadout ends bit x j =
      pairValue (x (ends j).1 (bit j)) (x (ends j).2 (bit j)) := by
  classical
  unfold pairReadout readout pairSample pairLabel pairValue
  ext a
  by_cases h : x (ends j).1 (bit j)=x (ends j).2 (bit j)
  · simp [h,eq_comm]
  · simp [h]
    intro h1 h2
    exact h (h1.trans h2.symm)

/-- A single binary bit-pair fibre is preserved by translating with the
difference of any two of its members. Addition is in the field of two
elements, so difference and sum coincide. -/
theorem pair_value_affine :
    ∀ a b c d u v : ZMod 2,
      pairValue a b=pairValue c d →
      pairValue a b=pairValue u v →
      pairValue (a+c+u) (b+d+v)=pairValue a b := by decide

/-- Literal pointwise sum of two raw panels. -/
def panelAdd (x y : Panel I L) : Panel I L :=
  fun r i => x r i+y r i

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
/-- All full actual pair-readout token fibres are affine under binary
translation by the difference of two witnesses of that same fibre. -/
theorem pair_fibre_affine (ends : J → L × L) (bit : J → I)
    (Y : PairToken J) (x y z : Panel I L)
    (hx : pairReadout ends bit x=Y)
    (hy : pairReadout ends bit y=Y)
    (hz : pairReadout ends bit z=Y) :
    pairReadout ends bit (panelAdd (panelAdd x y) z)=Y := by
  funext j
  rw [pair_readout_value,←hx,pair_readout_value]
  have hxy : pairValue (x (ends j).1 (bit j)) (x (ends j).2 (bit j))=
      pairValue (y (ends j).1 (bit j)) (y (ends j).2 (bit j)) := by
    rw [←pair_readout_value ends bit x j,←pair_readout_value ends bit y j,hx,hy]
  have hxz : pairValue (x (ends j).1 (bit j)) (x (ends j).2 (bit j))=
      pairValue (z (ends j).1 (bit j)) (z (ends j).2 (bit j)) := by
    rw [←pair_readout_value ends bit x j,←pair_readout_value ends bit z j,hx,hz]
  exact pair_value_affine _ _ _ _ _ _ hxy hxz

private theorem bit_cases (z : ZMod 2) : z=0 ∨ z=1 := by
  have hv : z.val<2 := ZMod.val_lt _
  have hh : z.val=0 ∨ z.val=1 := by omega
  rcases hh with hh | hh
  · left; rw [←ZMod.natCast_zmod_val z,hh]; simp
  · right; rw [←ZMod.natCast_zmod_val z,hh]; simp

private theorem bit_add_self (z : ZMod 2) : z+z=0 := by
  rcases bit_cases z with rfl | rfl
  · norm_num
  · decide

omit [Fintype I] [DecidableEq I] [Fintype L] [DecidableEq L] in
private theorem panelAdd_twice (d z : Panel I L) :
    panelAdd d (panelAdd d z)=z := by
  funext r i
  simp [panelAdd,←add_assoc,bit_add_self]

private def translation (d : Panel I L) : Equiv.Perm (Panel I L) where
  toFun := panelAdd d
  invFun := panelAdd d
  left_inv := panelAdd_twice d
  right_inv := panelAdd_twice d

/-- All rows have the specified hidden parity. -/
def homogeneous (e : ZMod 2) (x : Panel I L) : Prop := ∀ r, parity (x r)=e

omit [Fintype L] [DecidableEq L] [DecidableEq I] in
private theorem parity_panelAdd (d z : Panel I L) (r : L) :
    parity (panelAdd d z r)=parity (d r)+parity (z r) := by
  unfold parity panelAdd
  rw [Finset.sum_add_distrib]

omit [DecidableEq L] in
private theorem translation_weight (d z : Panel I L) (hd : homogeneous 1 d) :
    panelWeight evenLaw (panelAdd d z)=panelWeight oddLaw z := by
  unfold panelWeight
  apply Finset.prod_congr rfl
  intro r _
  unfold evenLaw oddLaw
  rw [parity_panelAdd,hd r]
  rcases bit_cases (parity (z r)) with h | h <;>
    simp [h,show (1:ZMod 2)+1=0 by decide]

omit [DecidableEq J] in
/-- If a complete actual pairwise token fibre has both an even and an odd
homogeneous witness, its two full finite joint masses are equal. The
permutation is addition by the sum of the two witnesses. -/
theorem pair_fibre_both_parities_equal
    (ends : J → L × L) (bit : J → I) (Y : PairToken J)
    (x y : Panel I L)
    (hx : pairReadout ends bit x=Y) (hy : pairReadout ends bit y=Y)
    (hxe : homogeneous 0 x) (hyo : homogeneous 1 y) :
    pairLaw ends bit evenLaw Y=pairLaw ends bit oddLaw Y := by
  classical
  let d := panelAdd x y
  have hd : homogeneous 1 d := by
    intro r
    change parity (panelAdd x y r)=1
    rw [parity_panelAdd,hxe r,hyo r,zero_add]
  have hf (z : Panel I L) : pairReadout ends bit (panelAdd d z)=Y ↔
      pairReadout ends bit z=Y := by
    constructor
    · intro h
      have h' := pair_fibre_affine ends bit Y x y (panelAdd d z) hx hy h
      change pairReadout ends bit (panelAdd d (panelAdd d z))=Y at h'
      rw [panelAdd_twice] at h'
      exact h'
    · intro h
      exact pair_fibre_affine ends bit Y x y z hx hy h
  unfold pairLaw jointLaw
  calc
    (∑ z : Panel I L, if readout (pairSample ends) (pairLabel bit) z=Y then
      panelWeight evenLaw z else 0) =
      ∑ z : Panel I L, if readout (pairSample ends) (pairLabel bit) (translation d z)=Y then
        panelWeight evenLaw (translation d z) else 0 :=
      (Equiv.sum_comp (translation d) (fun z => if readout (pairSample ends) (pairLabel bit) z=Y then
        panelWeight evenLaw z else 0)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro z _
      change (if pairReadout ends bit (panelAdd d z)=Y then panelWeight evenLaw (panelAdd d z) else 0)=
        if pairReadout ends bit z=Y then panelWeight oddLaw z else 0
      rw [translation_weight d z hd]
      by_cases h : pairReadout ends bit z=Y
      · simp [h,(hf z).2 h]
      · simp [h,show ¬pairReadout ends bit (panelAdd d z)=Y from fun hh => h ((hf z).1 hh)]

omit [DecidableEq J] in
private theorem even_nonzero_witness (ends : J → L × L) (bit : J → I) (Y : PairToken J)
    (h : pairLaw ends bit evenLaw Y≠0) :
    ∃ x : Panel I L, pairReadout ends bit x=Y ∧ homogeneous 0 x := by
  classical
  by_contra hn
  apply h
  unfold pairLaw jointLaw
  apply Finset.sum_eq_zero
  intro x _
  change (if pairReadout ends bit x=Y then panelWeight evenLaw x else 0)=0
  by_cases ht : pairReadout ends bit x=Y
  · have hpar : ¬homogeneous 0 x := fun hh => hn ⟨x,ht,hh⟩
    unfold homogeneous at hpar
    push Not at hpar
    obtain ⟨r,hr⟩:=hpar
    simp only [ht,ite_true,panelWeight]
    exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [evenLaw,hr])
  · simp [ht]

omit [DecidableEq J] in
private theorem odd_nonzero_witness (ends : J → L × L) (bit : J → I) (Y : PairToken J)
    (h : pairLaw ends bit oddLaw Y≠0) :
    ∃ x : Panel I L, pairReadout ends bit x=Y ∧ homogeneous 1 x := by
  classical
  by_contra hn
  apply h
  unfold pairLaw jointLaw
  apply Finset.sum_eq_zero
  intro x _
  change (if pairReadout ends bit x=Y then panelWeight oddLaw x else 0)=0
  by_cases ht : pairReadout ends bit x=Y
  · have hpar : ¬homogeneous 1 x := fun hh => hn ⟨x,ht,hh⟩
    unfold homogeneous at hpar
    push Not at hpar
    obtain ⟨r,hr⟩:=hpar
    have hz : parity (x r)=0 := (bit_cases _).resolve_right hr
    simp only [ht,ite_true,panelWeight]
    exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [oddLaw,hz])
  · simp [ht]

omit [DecidableEq J] in
/-- The full actual pairwise singleton experiment has no unequal common
positive-mass token: its two parity masses are equal, or one is zero.
This is the literal finite erasure-support criterion, not an equality
just of separate observation marginals. -/
theorem actual_pairwise_erasure_token
    (ends : J → L × L) (bit : J → I) (Y : PairToken J) :
    pairLaw ends bit evenLaw Y=pairLaw ends bit oddLaw Y ∨
      pairLaw ends bit evenLaw Y=0 ∨ pairLaw ends bit oddLaw Y=0 := by
  classical
  by_cases he : pairLaw ends bit evenLaw Y=0
  · exact Or.inr (Or.inl he)
  by_cases ho : pairLaw ends bit oddLaw Y=0
  · exact Or.inr (Or.inr ho)
  obtain ⟨x,hx,hxe⟩:=even_nonzero_witness ends bit Y he
  obtain ⟨y,hy,hyo⟩:=odd_nonzero_witness ends bit Y ho
  exact Or.inl (pair_fibre_both_parities_equal ends bit Y x y hx hy hxe hyo)

/-- The difference of two bit pairs in one literal fibre is constant
across the endpoints, and is zero if the token is a nonempty label. -/
theorem pair_value_difference :
    ∀ a b c d : ZMod 2,
      pairValue a b=pairValue c d →
      a+c=b+d ∧ ((pairValue a b).Nonempty → a+c=0) := by decide

/-- A constant pairwise direction preserving every displayed label leaves
the complete bit-pair token unchanged, including empty status. -/
theorem pair_value_direction :
    ∀ a b u v : ZMod 2,
      u=v → ((pairValue a b).Nonempty → u=0) →
      pairValue (u+a) (v+b)=pairValue a b := by decide

/-- An allowed direction is constant along every colored raw-row edge,
and vanishes wherever that edge supplies a nonempty label. -/
def freeDirection (ends : J → L × L) (bit : J → I) (Y : PairToken J)
    (d : Panel I L) : Prop :=
  ∀ j, d (ends j).1 (bit j)=d (ends j).2 (bit j) ∧
    ((Y j).Nonempty → d (ends j).1 (bit j)=0)

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem pair_same_token_free_direction (ends : J → L × L) (bit : J → I)
    (Y : PairToken J) (x y : Panel I L)
    (hx : pairReadout ends bit x=Y) (hy : pairReadout ends bit y=Y) :
    freeDirection ends bit Y (panelAdd x y) := by
  intro j
  have hxy : pairValue (x (ends j).1 (bit j)) (x (ends j).2 (bit j))=
      pairValue (y (ends j).1 (bit j)) (y (ends j).2 (bit j)) := by
    rw [←pair_readout_value ends bit x j,←pair_readout_value ends bit y j,hx,hy]
  obtain ⟨h1,h2⟩ := pair_value_difference _ _ _ _ hxy
  refine ⟨h1,?_⟩
  intro hY
  apply h2
  rw [←pair_readout_value ends bit x j,hx]
  exact hY

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] in
theorem pair_free_direction_preserves (ends : J → L × L) (bit : J → I)
    (Y : PairToken J) (x d : Panel I L)
    (hx : pairReadout ends bit x=Y) (hd : freeDirection ends bit Y d) :
    pairReadout ends bit (panelAdd d x)=Y := by
  funext j
  rw [pair_readout_value,←hx,pair_readout_value]
  obtain ⟨h1,h2⟩ := hd j
  apply pair_value_direction
  · exact h1
  · intro hY
    apply h2
    rw [←pair_readout_value ends bit x j,hx] at hY
    exact hY

omit [Fintype J] [DecidableEq J] [DecidableEq I] in
/-- From any feasible actual token witness of parity e, an opposite
parity witness exists exactly when there is a parity-one free direction.
This is the binary linear-direction criterion on the literal colored
raw-row edge system, including pinned successful labels. -/
theorem actual_pairwise_opposite_witness_iff (ends : J → L × L) (bit : J → I)
    (Y : PairToken J) (x : Panel I L) (e : ZMod 2)
    (hx : pairReadout ends bit x=Y) (he : homogeneous e x) :
    (∃ y : Panel I L, pairReadout ends bit y=Y ∧ homogeneous (e+1) y) ↔
      ∃ d : Panel I L, homogeneous 1 d ∧ freeDirection ends bit Y d := by
  constructor
  · rintro ⟨y,hy,hyp⟩
    refine ⟨panelAdd x y,?_,pair_same_token_free_direction ends bit Y x y hx hy⟩
    intro r
    rw [parity_panelAdd,he r,hyp r,←add_assoc,bit_add_self,zero_add]
  · rintro ⟨d,hd,hfree⟩
    refine ⟨panelAdd d x,pair_free_direction_preserves ends bit Y x d hx hfree,?_⟩
    intro r
    rw [parity_panelAdd,hd r,he r,add_comm]

omit [DecidableEq J] in
private theorem pairLaw_nonnegative (ends : J → L × L) (bit : J → I)
    (w : Cube I → ℝ) (hw : ∀ x, 0≤w x) (Y : PairToken J) :
    0≤pairLaw ends bit w Y := by
  classical
  unfold pairLaw jointLaw
  apply Finset.sum_nonneg
  intro x _
  split
  · exact Finset.prod_nonneg (fun _ _ => hw _)
  · exact le_rfl

private theorem pairLaw_normalized (ends : J → L × L) (bit : J → I)
    (w : Cube I → ℝ) (hw : (∑ x, w x)=1) :
    (∑ Y : PairToken J,pairLaw ends bit w Y)=1 := by
  classical
  unfold pairLaw jointLaw
  rw [Finset.sum_comm]
  have hs (x : Panel I L) :
      (∑ Y : PairToken J, if readout (pairSample ends) (pairLabel bit) x=Y then panelWeight w x else 0)=
        panelWeight w x := by
    rw [Finset.sum_eq_single (pairReadout ends bit x)]
    · simp [pairReadout]
    · intro Y _ hy
      have hn : readout (pairSample ends) (pairLabel bit) x≠Y := fun h => hy h.symm
      simp [hn]
    · simp
  simp_rw [hs]
  unfold panelWeight
  rw [← Fintype.prod_sum]
  simp [hw]

/-- Full actual joint total variation equals the mass of parity-exclusive
tokens in either parity law. This uses normalized protected parity weights
and the exact common-token affine fibre equality, not separate marginals. -/
theorem actual_pairwise_tv_exclusive
    (ends : J → L × L) (bit : J → I) (i0 : I) :
    (∑ Y : PairToken J, |pairLaw ends bit evenLaw Y-pairLaw ends bit oddLaw Y|)/2=
      ∑ Y : PairToken J, if pairLaw ends bit oddLaw Y=0 then pairLaw ends bit evenLaw Y else 0 := by
  classical
  let E := pairLaw ends bit evenLaw
  let O := pairLaw ends bit oddLaw
  let exE := fun Y : PairToken J => if O Y=0 then E Y else 0
  let exO := fun Y : PairToken J => if E Y=0 then O Y else 0
  have hn := parity_laws_disjoint i0
  have hE : (∑ Y, E Y)=1 := pairLaw_normalized ends bit evenLaw hn.2.2.1
  have hO : (∑ Y, O Y)=1 := pairLaw_normalized ends bit oddLaw hn.2.2.2.1
  have he (Y) : 0≤E Y := pairLaw_nonnegative ends bit evenLaw hn.1 Y
  have ho (Y) : 0≤O Y := pairLaw_nonnegative ends bit oddLaw hn.2.1 Y
  have h (Y) : E Y=O Y ∨ E Y=0 ∨ O Y=0 := actual_pairwise_erasure_token ends bit Y
  have hd (Y) : E Y-O Y=exE Y-exO Y := by
    rcases h Y with hh | hh | hh
    · by_cases h0 : O Y=0 <;> simp [exE,exO,hh,h0]
    · by_cases h0 : O Y=0 <;> simp [exE,exO,hh,h0]
    · by_cases h0 : E Y=0 <;> simp [exE,exO,hh,h0]
  have ha (Y) : |E Y-O Y|=exE Y+exO Y := by
    rcases h Y with hh | hh | hh
    · by_cases h0 : O Y=0 <;> simp [exE,exO,hh,h0]
    · rw [hh,zero_sub,abs_neg,abs_of_nonneg (ho Y)]
      by_cases h0 : O Y=0 <;> simp [exE,exO,hh,h0]
    · rw [hh,sub_zero,abs_of_nonneg (he Y)]
      by_cases h0 : E Y=0 <;> simp [exE,exO,hh,h0]
  have hs : (∑ Y, (E Y-O Y))=∑ Y, (exE Y-exO Y) :=
    Finset.sum_congr rfl (fun Y _ => hd Y)
  rw [Finset.sum_sub_distrib,Finset.sum_sub_distrib,hE,hO] at hs
  have hex : (∑ Y,exE Y)=∑ Y,exO Y := by linarith
  change (∑ Y,|E Y-O Y|)/2=∑ Y,exE Y
  simp_rw [ha,Finset.sum_add_distrib,←hex]
  ring

omit [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype L] in
private theorem arity_two_sample_representation (sample : J → Finset L)
    (hs : ∀ j, (sample j).Nonempty ∧ (sample j).card≤2) :
    ∃ ends : J → L × L, sample=pairSample ends := by
  classical
  have hh (j : J) : ∃ p : L × L, sample j={p.1,p.2} := by
    have hp := Finset.card_pos.mpr (hs j).1
    have hle := (hs j).2
    have hc : (sample j).card=1 ∨ (sample j).card=2 := by omega
    rcases hc with hc | hc
    · obtain ⟨r,hr⟩ := Finset.card_eq_one.mp hc
      exact ⟨(r,r),by simpa using hr⟩
    · obtain ⟨r,s,_,hrs⟩ := Finset.card_eq_two.mp hc
      exact ⟨(r,s),hrs⟩
  choose ends hend using hh
  exact ⟨ends,funext hend⟩

omit [DecidableEq J] in
/-- The literal arbitrary nonempty sample-set formulation of raw arity
at most two. A singleton sample is represented by a repeated endpoint. -/
theorem actual_nonempty_arity_two_erasure_token
    (sample : J → Finset L) (bit : J → I)
    (hs : ∀ j, (sample j).Nonempty ∧ (sample j).card≤2)
    (Y : PairToken J) :
    jointLaw sample (pairLabel bit) evenLaw Y=jointLaw sample (pairLabel bit) oddLaw Y ∨
      jointLaw sample (pairLabel bit) evenLaw Y=0 ∨
      jointLaw sample (pairLabel bit) oddLaw Y=0 := by
  obtain ⟨ends,h⟩ := arity_two_sample_representation sample hs
  rw [h]
  exact actual_pairwise_erasure_token ends bit Y

end
end D5.S3.Combinatorics.Probability.PairwiseParityErasure
