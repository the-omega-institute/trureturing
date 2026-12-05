/- GID: D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/RendezvousClassicalSearch
   generality: G
   mirror-B: D5/B/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/RendezvousClassicalSearch
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ResidualCore.hintedCheck_sound; instance=D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/CertificateReplay/ChecksAnd63And960.check_63_960
   digest: Sound best-response upper bounds by replaying proposed finite search trees. -/
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Tactic

namespace D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.RendezvousClassicalSearch

/-- One Alice input has a list of candidate destinations. Each candidate lists the
Bob inputs that can win with that choice, paired with the required Bob destination. -/
abbrev Rows (V : Type) := List (List (List (V × V)))

private def rowMax (weights : List Nat) : Nat := weights.foldr max 0

private def upper {V : Type} (rows : Rows V) : Nat :=
  (rows.map fun row => rowMax (row.map List.length)).sum

/-- Exact choice of the best Alice destination in each row against a fixed Bob strategy. -/
def bestResponse {V : Type} [BEq V] (rows : Rows V) (g : V → V) : Nat :=
  (rows.map fun row => rowMax (row.map fun hits => hits.countP (fun h => g h.1 == h.2))).sum

private def restrict {V : Type} [BEq V] (rows : Rows V) (y z : V) : Rows V :=
  rows.map fun row => row.map fun hits => hits.filter fun h => h.1 != y || h.2 == z

private theorem rowMax_mono {α : Type} (weight weight' : α → Nat) (xs : List α)
    (hle : ∀ x ∈ xs, weight x ≤ weight' x) :
    rowMax (xs.map weight) ≤ rowMax (xs.map weight') := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, rowMax, List.foldr_cons]
    exact max_le_max (hle x (by simp)) (ih (fun y hy => hle y (by simp [hy])))

theorem le_rowMax {α : Type} (weight : α → Nat) {xs : List α} {x : α}
    (hx : x ∈ xs) : weight x ≤ rowMax (xs.map weight) := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    simp only [List.mem_cons] at hx
    simp only [List.map_cons, rowMax, List.foldr_cons]
    rcases hx with rfl | hx
    · exact le_max_left _ _
    · exact (ih hx).trans (le_max_right _ _)

theorem sum_le_of_mem {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h a (by simp)) (ih (fun x hx => h x (by simp [hx])))

private theorem bestResponse_le_upper {V : Type} [BEq V] (rows : Rows V) (g : V → V) :
    bestResponse rows g ≤ upper rows := by
  apply sum_le_of_mem
  intro row _
  exact rowMax_mono _ _ _ (fun hits _ => List.countP_le_length)

private theorem bestResponse_restrict {V : Type} [BEq V] [LawfulBEq V]
    (rows : Rows V) (g : V → V) (y : V) :
    bestResponse (restrict rows y (g y)) g = bestResponse rows g := by
  unfold bestResponse restrict
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro row _
  dsimp only [Function.comp_apply]
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro hits _
  dsimp only [Function.comp_apply]
  rw [List.countP_filter]
  congr 1
  funext a
  by_cases h : a.1 = y
  · subst y
    simp only [bne_self_eq_false, Bool.false_or]
    by_cases hh : g a.1 = a.2
    · simp [hh]
    · simp [hh]
  · simp [h]

/-- A branch proposal. An unlisted child must pass the same row bound as a leaf. -/
inductive Hint (V : Type)
  | leaf
  | split (input : V) (children : List (V × Hint V))

def replay {V : Type} [BEq V] (budget : Nat) (choices : V → List V) :
    Nat → Rows V → Hint V → Bool
  | 0, rows, _ => decide (upper rows ≤ budget)
  | _ + 1, rows, .leaf => decide (upper rows ≤ budget)
  | fuel + 1, rows, .split y children =>
    (choices y).all fun z =>
      replay budget choices fuel (restrict rows y z) ((children.lookup z).getD .leaf)

theorem replay_sound {V : Type} [BEq V] [LawfulBEq V] (budget : Nat)
    (choices : V → List V) (g : V → V) (hg : ∀ y, g y ∈ choices y)
    (fuel : Nat) (rows : Rows V) (hint : Hint V)
    (h : replay budget choices fuel rows hint = true) : bestResponse rows g ≤ budget := by
  induction fuel generalizing rows hint with
  | zero => exact (bestResponse_le_upper rows g).trans (of_decide_eq_true h)
  | succ fuel ih =>
    cases hint with
    | leaf => exact (bestResponse_le_upper rows g).trans (of_decide_eq_true h)
    | split y children =>
      simp only [replay, List.all_eq_true] at h
      have hc := h (g y) (hg y)
      simpa only [bestResponse_restrict] using
        ih (restrict rows y (g y)) ((children.lookup (g y)).getD .leaf) hc



end D5.S3.Quantum.Entanglement.RendezvousFiveTwo.Classical.RendezvousClassicalSearch
