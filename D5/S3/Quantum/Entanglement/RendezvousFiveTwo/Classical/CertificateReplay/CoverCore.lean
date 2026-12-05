/- GID: D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/CoverCore
   generality: I
   mirror-B: D5/B/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/CoverCore
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Sound pruned enumeration of dense selection masks by additive bit weights. -/
import Batteries.Tactic.OpenPrivate
import D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.RendezvousClassicalCertificate

namespace D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.CoverCore

open D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.RendezvousClassicalFiber
open D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.RendezvousClassicalCertificate
open private Mask OrbitCover Certificate dense rows representatives swapMask normal key selected eligible countBetween countBetween_swap from D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.RendezvousClassicalCertificate
open scoped BigOperators

/-- Sum the ten contributions of a selection mask, with its lowest bit first. -/
def score : List (Nat × Nat) → Nat → Nat
  | [], _ => 0
  | (w0,w1)::ws, x => (if x % 2 = 0 then w0 else w1) + score ws (x / 2)

def maxScore (ws : List (Nat × Nat)) : Nat := (ws.map fun w => max w.1 w.2).sum

private theorem score_le_max (ws : List (Nat × Nat)) (x : Nat) : score ws x ≤ maxScore ws := by
  induction ws generalizing x with
  | nil => simp [score, maxScore]
  | cons w ws ih =>
    rcases w with ⟨w0,w1⟩
    have h : (if x % 2 = 0 then w0 else w1) ≤ max w0 w1 := by
      split_ifs <;> omega
    exact Nat.add_le_add h (ih _)

/-- Enumerate masks that can attain the threshold. Infeasible prefixes terminate by the
sum of the best remaining single-bit contributions. -/
def candidates (ws : List (Nat × Nat)) (target : Nat) : List Nat :=
  if maxScore ws < target then [] else
    match ws with
    | [] => [0]
    | (w0,w1)::rest =>
      ((candidates rest (target - w0)).map fun n => 2*n) ++
        ((candidates rest (target - w1)).map fun n => 2*n+1)

theorem candidates_complete (ws : List (Nat × Nat)) (target x : Nat)
    (hx : x < 2^ws.length) (hit : target ≤ score ws x) :
    x ∈ candidates ws target := by
  induction ws generalizing target x with
  | nil =>
    simp only [List.length_nil, pow_zero] at hx
    have h : x = 0 := by omega
    simp only [score, Nat.le_zero] at hit
    simp [candidates, maxScore, hit, h]
  | cons w ws ih =>
    rcases w with ⟨w0,w1⟩
    have hc : ¬ maxScore ((w0,w1)::ws) < target :=
      not_lt_of_ge (hit.trans (score_le_max _ _))
    rw [candidates, ite_eq_right hc, List.mem_append]
    have hd : x/2 < 2^ws.length := by
      simp only [List.length_cons, pow_succ] at hx
      omega
    by_cases he : x % 2 = 0
    · left
      apply List.mem_map.mpr
      refine ⟨x/2, ih (target-w0) _ hd ?_, by omega⟩
      simp only [score, he, ite_true] at hit
      omega
    · right
      apply List.mem_map.mpr
      refine ⟨x/2, ih (target-w1) _ hd ?_, by omega⟩
      simp only [score, he, ite_false] at hit
      omega

private theorem map_score {n : Nat} (w : Fin n → Nat × Nat) (x : Nat) :
    score ((List.finRange n).map w) x =
      ((List.finRange n).map fun i => if x.testBit i.val then (w i).2 else (w i).1).sum := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [List.finRange_succ, List.map_cons, List.map_cons, List.sum_cons, score,
      List.map_map, List.map_map, ih]
    congr 1
    simp [Nat.testBit_zero]
    split_ifs <;> omega
    congr 1
    apply List.map_congr_left
    intro i _
    simp only [Function.comp_apply, Fin.val_succ, Nat.testBit_succ]

private theorem sum_filter {α : Type} (xs : List α) (p : α → Bool) (w : α → Nat) :
    ((xs.filter p).map w).sum = (xs.map fun i => if p i then w i else 0).sum := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases h : p a <;> simp [h, ih]

private theorem sum_density {α : Type} (xs : List α) (p : α → Bool) (w : α → Nat) :
    (xs.map fun i => if p i then 32*w i else 37).sum + 37*(xs.filter p).length =
      32*((xs.filter p).map w).sum + 37*xs.length := by
  induction xs with
  | nil => simp
  | cons a xs ih =>
    cases h : p a <;> simp [h] at * <;> omega

def weights (a : Mask) : List (Nat × Nat) :=
  (List.finRange 10).map fun i => (37,32*(selected a).countP (adjacent (eligible i)))

def threshold (a : Mask) : Nat := 37*((selected a).length + 10)

theorem dense_candidates (a b : Mask) (hb : dense a b = true) :
    b.val ∈ candidates (weights a) (threshold a) := by
  have hd := of_decide_eq_true hb
  change 0 < (selected a).length + (selected b).length ∧
    37*((selected a).length + (selected b).length) ≤ 32*countBetween a b at hd
  apply candidates_complete _ _ _
  · simp [weights]
  · rw [weights, map_score]
    dsimp only
    let p := fun i : Fin 10 => b.val.testBit i.val
    let w := fun i : Fin 10 => (selected a).countP (adjacent (eligible i))
    have hh := sum_density (List.finRange 10) p w
    have hcount : countBetween a b = (((List.finRange 10).filter p).map w).sum := by
      rw [countBetween_swap a b]
      simp only [countBetween, selected, List.map_map, p, w]
      rfl
    have hlen : (selected b).length = ((List.finRange 10).filter p).length := by
      simp [selected, p]
    rw [← hcount, ← hlen, List.length_finRange] at hh
    dsimp only [threshold, p, w] at *
    omega

end D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.CertificateReplay.CoverCore
