/- GID: D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPFullTurnFlatAlphabet
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/PhysicalCap/CFMPFullTurnFlatAlphabet
   mirror-E: none(waiver:literal-full-turn-flat-alphabet)
   anchors: []
   utility: none
   digest: Two literal raw lengths realize every flat edge role and exact full-turn owner-star extensions. -/
import D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPPhysicalCorner
import D5.S3.Geometry.Hyperideal.CFMPConnectedMixedCapObstruction
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Actual strict flat hyperideal angles and the finite owner-star extension rule. -/

open scoped BigOperators
namespace D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPFullTurnFlatAlphabet
open CFMPPhysicalCorner Real
noncomputable section

/-- Six actual selected-edge permutations in physical Gram order. -/
private def panel : Fin 6 → Fin 6 → Fin 6 :=
  ![![0,1,2,3,4,5],![1,0,2,4,3,5],![2,5,0,3,4,1],
    ![3,4,0,2,5,1],![4,3,0,5,2,1],![5,2,0,4,3,1]]

abbrev wideRole (w i : Fin 6) : Prop := i=w ∨ i=panel w 1

private def slotGram (v : Fin 6→ℝ) (i : Fin 6) : ℝ :=
  let z := v ∘ panel i
  gramMinus (z 0) (z 1) (z 2) (z 3) (z 4) (z 5)

/-- Literal generalized physical angle, with the total arccos
implementing the endpoint clamping of the actual Gram ratio. -/
def slotAngle (v : Fin 6→ℝ) (i : Fin 6) : ℝ :=
  let z := v ∘ panel i
  Real.arccos (linP (z 0) (z 1) (z 2) (z 3) (z 4) (z 5) /
    Real.sqrt (linkQ (z 0) (z 2) (z 3)*linkQ (z 0) (z 4) (z 5)))

/-- A literal flat length packet with both opposite wide slots,
all four other angles zero, and every slot's Gram strictly negative. -/
def FlatPacket (v : Fin 6→ℝ) (w : Fin 6) : Prop :=
  (∀ i, v i=2 ∨ v i=20) ∧
  ∀ i, slotGram v i<0 ∧ (wideRole w i → slotAngle v i=Real.pi) ∧
    (¬wideRole w i → slotAngle v i=0)

private def rawWord (H : List (Fin 6)) (i : Fin 6) : ℝ :=
  if i∈H then 20 else 2

/-- Each row gives a vertex relabeling of either the one-high flat
packet or the three-high flat packet, together with a wide-slot index.
The choices cover every distinguished slot, label and angle role. -/
private def rolePacket (p : Fin 6) (high wide : Bool) : List (Fin 6) × Fin 6 :=
  if high then
    if wide then
      ![([0],0),([1],0),([2],2),([3],3),([4],3),([5],2)] p
    else
      ![([0,3,4],3),([1,3,4],3),([0,1,2],0),([0,1,3],0),
        ([0,1,4],0),([0,1,5],0)] p
  else
    if wide then
      ![([1],0),([0],0),([5],2),([4],3),([3],3),([2],2)] p
    else
      ![([2],2),([2],2),([0],0),([0],0),([0],0),([0],0)] p

private theorem rawWord_range (H : List (Fin 6)) (i : Fin 6) :
    rawWord H i=2 ∨ rawWord H i=20 := by
  unfold rawWord
  split <;> simp

private theorem rawWord_gt (H : List (Fin 6)) (i : Fin 6) : 1<rawWord H i := by
  rcases rawWord_range H i with h|h <;> rw [h] <;> norm_num

private theorem angle_from_flat_sign (x o a b d e : ℝ)
    (hx : 1<x) (ha : 1≤a) (hb : 1≤b) (hd : 1≤d) (he : 1≤e)
    (hG : gramMinus x o a b d e<0) :
    (linP x o a b d e<0 →
      Real.arccos (linP x o a b d e /
        Real.sqrt (linkQ x a b*linkQ x d e))=Real.pi) ∧
    (0<linP x o a b d e →
      Real.arccos (linP x o a b d e /
        Real.sqrt (linkQ x a b*linkQ x d e))=0) := by
  let Q := linkQ x a b*linkQ x d e
  let N := linP x o a b d e
  have hQ : 0<Q := mul_pos (linkQ_pos x a b hx.le ha hb) (linkQ_pos x d e hx.le hd he)
  have hroot : 0<Real.sqrt Q := Real.sqrt_pos.mpr hQ
  have hsq : (Real.sqrt Q)^2=Q := Real.sq_sqrt hQ.le
  have hgap := cosine_gap_eq_scaled_gram x o a b d e
  unfold gap at hgap
  have hx2 : 0<x^2-1 := by nlinarith only [hx,sq_nonneg (x-1)]
  have hprod := mul_neg_of_pos_of_neg hx2 hG
  have hneg : Q-N^2<0 := by
    dsimp [Q,N]
    nlinarith only [hgap,hprod]
  change (N<0→Real.arccos (N/Real.sqrt Q)=Real.pi) ∧
    (0<N→Real.arccos (N/Real.sqrt Q)=0)
  constructor
  · intro hN
    apply Real.arccos_eq_pi.mpr
    apply (div_le_iff₀ hroot).mpr
    by_contra! hh
    have hp : 0≤(Real.sqrt Q+N)*(Real.sqrt Q-N) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith only [hp,hsq,hneg]
  · intro hN
    apply Real.arccos_eq_zero.mpr
    apply (le_div_iff₀ hroot).mpr
    by_contra! hh
    have hp : 0≤(Real.sqrt Q-N)*(Real.sqrt Q+N) :=
      mul_nonneg (by linarith) (by linarith)
    nlinarith only [hp,hsq,hneg]

private theorem selected_role_values (p : Fin 6) (high wide : Bool) :
    let W := rolePacket p high wide
    rawWord W.1 p=(if high then (20:ℝ) else 2) ∧
      (wideRole W.2 p ↔ wide=true) := by
  fin_cases p <;> cases high <;> cases wide <;>
    norm_num [rolePacket,rawWord,wideRole,panel]

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 10000 in
private theorem packet_signs (p i : Fin 6) (high wide : Bool) :
    let P := rolePacket p high wide
    let v := rawWord P.1
    let z := v ∘ panel i
    gramMinus (z 0) (z 1) (z 2) (z 3) (z 4) (z 5)<0 ∧
      (if wideRole P.2 i then linP (z 0) (z 1) (z 2) (z 3) (z 4) (z 5)<0
        else 0<linP (z 0) (z 1) (z 2) (z 3) (z 4) (z 5)) := by
  classical
  fin_cases p <;> fin_cases i <;> cases high <;> cases wide <;>
    norm_num [rolePacket,rawWord,panel,Function.comp_apply,wideRole,gramMinus,linP]

/-- Actual four-role literal flat alphabet. For any specified physical
slot and either raw length label or wide/narrow role, a strict flat
packet has exactly that value and angle there. Every slot uses one
of the two raw cosh lengths, and the entire packet has two opposite
wide angles and four zero angles. -/
theorem actual_flat_four_role_alphabet (p : Fin 6) (high wide : Bool) :
    ∃ (v : Fin 6→ℝ) (w : Fin 6), FlatPacket v w ∧
      v p=(if high then 20 else 2) ∧ (wideRole w p ↔ wide=true) ∧
      slotAngle v p=(if wide then Real.pi else 0) := by
  classical
  let P := rolePacket p high wide
  let v := rawWord P.1
  have hrole : v p=(if high then 20 else 2) ∧ (wideRole P.2 p ↔ wide=true) :=
    selected_role_values p high wide
  have hflat : FlatPacket v P.2 := by
    refine ⟨rawWord_range P.1,?_⟩
    intro i
    let z := v ∘ panel i
    have hs : gramMinus (z 0) (z 1) (z 2) (z 3) (z 4) (z 5)<0 ∧
        (if wideRole P.2 i then linP (z 0) (z 1) (z 2) (z 3) (z 4) (z 5)<0
          else 0<linP (z 0) (z 1) (z 2) (z 3) (z 4) (z 5)) :=
      packet_signs p i high wide
    have hz (j : Fin 6) : 1<z j := rawWord_gt P.1 (panel i j)
    have h := angle_from_flat_sign (z 0) (z 1) (z 2) (z 3) (z 4) (z 5)
      (hz 0) (hz 2).le (hz 3).le (hz 4).le (hz 5).le hs.1
    refine ⟨hs.1,?_,?_⟩
    · intro hw
      exact h.1 (by simpa [hw] using hs.2)
    · intro hw
      exact h.2 (by simpa [hw] using hs.2)
  refine ⟨v,P.2,hflat,hrole.1,hrole.2,?_⟩
  cases hb : wide
  · have hn : ¬wideRole P.2 p := fun h=>by
      have := hrole.2.mp h
      simp [hb] at this
    simpa [hb] using (hflat.2 p).2.2 hn
  · have hw : wideRole P.2 p := hrole.2.mpr (by simp [hb])
    simpa [hb] using (hflat.2 p).2.1 hw

/-- Exact finite incidence-star extension. The incoming cell contributes
one wide bit (or none); on the actual degree-minus-one child slots,
choose compatible literal flat packets preserving the prescribed
shared raw length and giving total angle exactly two pi. No topological
face-gluing or infinite recursion claim is made by this endpoint. -/
theorem actual_literal_flat_owner_extension (i j : ℕ) (r : List ℕ)
    (hm : (i,j,r)∈CFMPMixedSplice.orbitRows)
    (high parentWide : Bool) (slot : Fin (2*r.length-1)→Fin 6) :
    ∃ (V : Fin (2*r.length-1)→Fin 6→ℝ) (W : Fin (2*r.length-1)→Fin 6),
      (∀ t, FlatPacket (V t) (W t) ∧ V t (slot t)=(if high then 20 else 2)) ∧
      ((if parentWide then Real.pi else 0)+∑ t,slotAngle (V t) (slot t))=2*Real.pi := by
  classical
  let n := 2*r.length-1
  let k : ℕ := if parentWide then 1 else 2
  have hn : 5≤n := by
    have h : 6≤2*r.length := of_decide_eq_true (List.all_eq_true.mp
      CFMPMixedSplice.literalAllOwnersDegreeAtLeastSix (i,j,r) hm)
    dsimp [n]
    omega
  have hk : k≤n := by cases parentWide <;> simp [k] <;> omega
  have hk' : k≤(Finset.univ : Finset (Fin n)).card := by simpa using hk
  obtain ⟨A,_,hA⟩ := Finset.exists_subset_card_eq hk'
  have hex (t : Fin n) : ∃ (v : Fin 6→ℝ) (w : Fin 6), FlatPacket v w ∧
      v (slot t)=(if high then 20 else 2) ∧
      slotAngle v (slot t)=(if t∈A then Real.pi else 0) := by
    obtain ⟨v,w,hf,hv,_,ha⟩ :=
      actual_flat_four_role_alphabet (slot t) high (decide (t∈A))
    exact ⟨v,w,hf,hv,by simpa using ha⟩
  choose V W hf hv ha using hex
  refine ⟨V,W,fun t=>⟨hf t,hv t⟩,?_⟩
  change (if parentWide then Real.pi else 0)+∑ t : Fin n,slotAngle (V t) (slot t)=_
  simp_rw [ha]
  rw [←Finset.sum_filter]
  have hfilter : Finset.univ.filter (fun t : Fin n=>t∈A)=A := by ext t; simp
  rw [hfilter,Finset.sum_const,nsmul_eq_mul,hA]
  cases parentWide <;> simp [k] <;> ring

#print axioms actual_flat_four_role_alphabet
#print axioms actual_literal_flat_owner_extension
end
end D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPFullTurnFlatAlphabet
