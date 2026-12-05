/- GID: D5/S3/Combinatorics/Graph/CopsAndRobbers/CopExtension
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/CopsAndRobbers/CopExtension
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected, mathlib/module/Mathlib.Data.Fintype.Card]
   utility: none
   digest: Clique-class escape gives connectivity and excludes smaller winning cop teams. -/

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.Card

/-! # Cop–robber escape on clique partitions -/

namespace CopExtension

open SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-- A legal move either stays put or follows an edge. -/
def Step (u v : V) : Prop := u = v ∨ G.Adj u v

def Safe {m : ℕ} (cops : Fin m → V) (r : V) : Prop :=
  ∀ i, ¬ Step G (cops i) r

/-- Finite capture horizons for simultaneous cop moves followed by a robber move. -/
def CaptureWithin {m : ℕ} : ℕ → (Fin m → V) → V → Prop
  | 0, cops, r => ∃ i, cops i = r
  | rounds + 1, cops, r =>
      (∃ i, cops i = r) ∨
      ∃ next : Fin m → V, (∀ i, Step G (cops i) (next i)) ∧
        ((∃ i, next i = r) ∨ ∀ s, Step G r s → CaptureWithin rounds next s)

/-- One initial placement allows finite-horizon capture from every robber start. -/
def CanForceCapture (m : ℕ) : Prop :=
  ∃ cops : Fin m → V, ∀ r, ∃ rounds, CaptureWithin G rounds cops r

def CliqueClasses {k : ℕ} (part : V → Fin k) : Prop :=
  ∀ u v, part u = part v → Step G u v

def EscapeInUnoccupiedClass {k : ℕ} (part : V → Fin k) : Prop :=
  ∀ (m : ℕ), m < k → ∀ (cops : Fin m → V) (r : V) (target : Fin k),
    (∀ i, part (cops i) ≠ target) → (∀ i, cops i ≠ r) →
      ∃ s, part s = target ∧ Step G r s ∧ Safe G cops s

private theorem cannotCaptureFromSafe
    {m : ℕ} (h : ∀ (cops : Fin m → V) (r : V),
      (∀ i, cops i ≠ r) → ∃ s, Step G r s ∧ Safe G cops s)
    (rounds : ℕ) (cops : Fin m → V) (r : V) (hs : Safe G cops r) :
    ¬ CaptureWithin G rounds cops r := by
  induction rounds generalizing cops r with
  | zero =>
    rintro ⟨i, hi⟩
    exact hs i (Or.inl hi)
  | succ rounds ih =>
    rintro (⟨i, hi⟩ | ⟨next, moves, immediate | after⟩)
    · exact hs i (Or.inl hi)
    · obtain ⟨i, hi⟩ := immediate
      exact hs i (hi ▸ moves i)
    · have hne : ∀ i, next i ≠ r := fun i hi => hs i (hi ▸ moves i)
      obtain ⟨s, hrs, hs'⟩ := h next r hne
      exact ih next s hs' (after s hrs)

/-- A clique partition with the robber's extension property gives connectivity and
precludes capture by every team smaller than the number of parts. -/
theorem connected_and_no_small_capture {k : ℕ} {part : V → Fin k}
    (hk : 0 < k) (hpart : Function.Surjective part) (hclique : CliqueClasses G part)
    (hext : EscapeInUnoccupiedClass G part) :
    G.Connected ∧ ∀ m, m < k → ¬ CanForceCapture G m := by
  have emptyMoves (r : V) (j : Fin k) : ∃ s, part s = j ∧ Step G r s := by
    obtain ⟨s, hpart', hmove, _⟩ :=
      hext 0 hk Fin.elim0 r j (fun i => i.elim0) (fun i => i.elim0)
    exact ⟨s, hpart', hmove⟩
  have stepReachable {u v : V} (h : Step G u v) : G.Reachable u v := by
    rcases h with rfl | hadj
    · exact SimpleGraph.Reachable.rfl
    · exact hadj.reachable
  have connected : G.Connected := by
    obtain ⟨v, _⟩ := hpart ⟨0, hk⟩
    let : Nonempty V := ⟨v⟩
    refine ⟨?_⟩
    intro u w
    obtain ⟨s, hs, hus⟩ := emptyMoves u (part w)
    exact (stepReachable hus).trans (stepReachable (hclique s w hs))
  refine ⟨connected, ?_⟩
  intro m hm
  have unoccupied (cops : Fin m → V) : ∃ j, ∀ i, part (cops i) ≠ j := by
    have hnotsurj : ¬ Function.Surjective (part ∘ cops) := by
      intro hsurj
      have hcard := Fintype.card_le_of_surjective (part ∘ cops) hsurj
      simp only [Fintype.card_fin] at hcard
      exact (Nat.not_le_of_lt hm) hcard
    obtain ⟨j, hj⟩ := not_forall.mp hnotsurj
    exact ⟨j, fun i hi => hj ⟨i, hi⟩⟩
  have escape (cops : Fin m → V) (r : V) (hne : ∀ i, cops i ≠ r) :
      ∃ s, Step G r s ∧ Safe G cops s := by
    obtain ⟨j, hj⟩ := unoccupied cops
    obtain ⟨s, _, hstep, hsafe⟩ := hext m hm cops r j hj hne
    exact ⟨s, hstep, hsafe⟩
  rintro ⟨cops, hwins⟩
  obtain ⟨j, hj⟩ := unoccupied cops
  obtain ⟨r, hr⟩ := hpart j
  have hne : ∀ i, cops i ≠ r := fun i hi => hj i (hi ▸ hr)
  obtain ⟨s, _, hsafe⟩ := escape cops r hne
  obtain ⟨rounds, hs⟩ := hwins s
  exact cannotCaptureFromSafe G escape rounds cops s hsafe hs

end CopExtension
