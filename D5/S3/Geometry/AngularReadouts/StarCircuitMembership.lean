/- GID: D5/S3/Geometry/AngularReadouts/StarCircuitMembership
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/StarCircuitMembership
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The alternating-star rook family belongs to rational VNP and lies outside VP, using an explicit polynomial bound for its complete-word circuits. -/
import D5.S3.Geometry.AngularReadouts.StarWordRecognizer
import D5.S3.Geometry.AngularReadouts.StarCircuitLowerBound
import D5.S3.Geometry.AngularReadouts.SlotCircuitVNP

namespace D5.S3.Geometry.AngularReadouts.StarCircuitMembership
open Std.Sat StarCircuitLowerBound StarWordRecognizer SlotCircuitWitness
open DiagonalSlotRooks StarCutPermanent FixedSlotColoring PartialSlotFeasibility AlternatingStarColoring
set_option autoImplicit false

private def orient {V : Type} (es : List (V × V)) : List (MixedStarGaps.Spoke V) :=
  es.flatMap (fun e => [(false,e.1),(true,e.2)])

private theorem as_spokes {V : Type} (es : List (V × V)) :
    (orient es).map MixedStarGaps.ends = spokes es := by
  induction es with
  | nil => rfl
  | cons e es ih => simpa [orient,spokes,MixedStarGaps.ends] using ih

noncomputable abbrev frames (k : ℕ) := 3*(spokes (edges k)).length
private abbrev leaves (k : ℕ) := Fintype.card (Option (Vertex (boardEdges k)))
private abbrev coarse (k : ℕ) := 100*(k+1)^3

private theorem counts (k : ℕ) :
    frames k ≤ coarse k ∧ leaves k + 1 ≤ coarse k ∧ (orient (edges k)).length ≤ coarse k := by
  have len : (orient (edges k)).length = (spokes (edges k)).length := by
    simpa using congrArg List.length (as_spokes (edges k))
  have f := frame_bound k
  have g := board_edge_bound k
  simp only [frames,coarse,len,leaves,Fintype.card_option,Vertex,Fintype.card_sum,Fintype.card_fin,
    Fintype.card_coe,ThreeLiteralRookClauses.Area]
  constructor
  · nlinarith
  constructor <;> nlinarith

private theorem total_size (k : ℕ) :
    frames k + budget (orient (edges k)).length (leaves k) ≤ 10^15*(k+1)^9 := by
  obtain ⟨hf,hd,hs⟩ := counts k
  let t := (k+1)^3
  have big : 1 ≤ t := Nat.one_le_pow _ _ (by omega)
  have t3 : t ≤ t^3 := by nlinarith [Nat.mul_le_mul_left t big,Nat.mul_le_mul_left (t*t) big]
  calc
    _ ≤ coarse k + (4*(coarse k)^2*(2*coarse k*83886076)+48*(coarse k)^3+2) := by
      unfold budget
      gcongr; omega
    _ = 100*t + (4*(100*t)^2*(2*(100*t)*83886076)+48*(100*t)^3+2) := rfl
    _ ≤ 10^15*t^3 := by nlinarith
    _ = _ := by dsimp [t]; ring

private theorem absorb (k : ℕ) : 10^15*(k+1)^9 ≤ k^(10^18)+10^18 := by
  by_cases small : k ≤ 1
  · have h := Nat.pow_le_pow_left (show k+1 ≤ 2 by omega) 9
    omega
  · have h := Nat.pow_le_pow_left (show k+1 ≤ 2*k by omega) 9
    rw [mul_pow] at h
    have pow60 := Nat.pow_le_pow_left (show 2 ≤ k by omega) 60
    have factor : 10^15*2^9 ≤ k^60 := by omega
    have cover := Nat.mul_le_mul_right (k^9) factor
    rw [← pow_add] at cover
    have high := Nat.pow_le_pow_right (n:=k) (show 0<k by omega) (show 60+9 ≤ 10^18 by decide)
    exact (Nat.mul_le_mul_left _ h).trans (by
      rw [← Nat.mul_assoc]
      exact (cover.trans high).trans (Nat.le_add_right ..))

theorem bounded_recognizer (k : ℕ) :
    ∃ o : Recognizer (frames k), frames k+o.aig.decls.size ≤ 10^15*(k+1)^9 ∧
      ∀ s, AIG.denote (encode s) o = true ↔
        feasible (fun i => some (s i)) (compile threeSlot (spokes (edges k))) := by
  let V := Option (Vertex (boardEdges k))
  let q : Fin (leaves k+1) ≃ Option V :=
    (finCongr (Fintype.card_option (α:=V)).symm).trans (Fintype.equivFin _).symm
  have h := recognizer (orient (edges k)) q
  rw [as_spokes] at h
  obtain ⟨o,sz,ok⟩ := h
  exact ⟨o,(Nat.add_le_add_left sz _).trans (total_size k),ok⟩

theorem member : StarCircuitLowerBound.family ∈ Statement.VNP ℚ := by
  choose o h ok using bounded_recognizer
  exact SlotCircuitVNP.member frames (fun k => compile threeSlot (spokes (edges k))) o ok
    ⟨10^18,fun k => (h k).trans (absorb k)⟩

theorem separation_witness : StarCircuitLowerBound.family ∈ Statement.VNP ℚ \ Statement.VP ℚ :=
  ⟨member,StarCircuitLowerBound.not_vp⟩

end D5.S3.Geometry.AngularReadouts.StarCircuitMembership
