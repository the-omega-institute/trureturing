/- GID: D5/S3/Quantum/Schatten/NikiforovS6/ExtensionCoverage
   generality: G
   mirror-B: D5/B/S3/Quantum/Schatten/NikiforovS6/ExtensionCoverage
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A Boolean clique search certifies complete coverage by a supplied list of extensions. -/

import Mathlib.Data.List.Basic

/-! Exhaustive coverage of a compatibility graph by extensions. -/

namespace D5.S3.Quantum.Schatten.NikiforovS6

/-- Each branch either omits the next type or retains it and removes its
incompatible neighbors. If a listed extension already contains every remaining
type, the whole branch is covered. -/
def coversExtensions {α : Type*} [BEq α] (compatible : α → α → Bool)
    (extensions : List (List α)) (fuel : ℕ) (chosen pending : List α) : Bool :=
  if extensions.any (fun e => (chosen ++ pending).all e.contains) then true
  else
    match fuel, pending with
    | n + 1, v :: rest =>
      coversExtensions compatible extensions n (v :: chosen) (rest.filter (compatible v)) &&
      coversExtensions compatible extensions n chosen rest
    | _, _ => false

/-- Every compatible list between the chosen and pending sets is contained in
a listed extension whenever the branch check succeeds. -/
theorem covers_extensions_sound {α : Type*} [BEq α] [LawfulBEq α]
    (compatible : α → α → Bool) (extensions : List (List α)) (fuel : ℕ)
    (chosen pending actual : List α) (hlen : pending.length ≤ fuel)
    (hcheck : coversExtensions compatible extensions fuel chosen pending = true)
    (hchosen : chosen ⊆ actual) (hactual : actual ⊆ chosen ++ pending)
    (hpair : ∀ v ∈ actual, ∀ w ∈ actual, compatible v w = true) :
    ∃ extension ∈ extensions, actual ⊆ extension := by
  rw [coversExtensions.eq_def] at hcheck
  split at hcheck
  · rename_i he
    obtain ⟨e, he, h⟩ := List.any_eq_true.mp he
    refine ⟨e, he, fun a ha => ?_⟩
    exact List.contains_iff_mem.mp (List.all_eq_true.mp h a (hactual ha))
  · cases fuel with
    | zero => simp at hcheck
    | succ n =>
      cases pending with
      | nil => simp at hcheck
      | cons v rest =>
        obtain ⟨hinclude, homit⟩ := Bool.and_eq_true_iff.mp hcheck
        by_cases hv : v ∈ actual
        · have hl : (rest.filter (compatible v)).length ≤ n :=
            Nat.le_trans (List.length_filter_le _ _) (by simpa using hlen)
          have hac : actual ⊆ (v :: chosen) ++ rest.filter (compatible v) := by
            intro a ha
            rcases List.mem_append.mp (hactual ha) with hc | hp
            · exact List.mem_append_left _ (List.mem_cons_of_mem _ hc)
            · rcases List.mem_cons.mp hp with rfl | hr
              · exact List.mem_append_left _ (List.mem_cons_self ..)
              · exact List.mem_append_right _ (List.mem_filter.mpr ⟨hr, hpair v hv a ha⟩)
          exact covers_extensions_sound compatible extensions n (v :: chosen)
            (rest.filter (compatible v)) actual hl hinclude
            (List.cons_subset_of_subset_of_mem hv hchosen) hac hpair
        · refine covers_extensions_sound compatible extensions n chosen rest actual ?_ homit hchosen ?_ hpair
          · simpa using hlen
          · intro a ha
            rcases List.mem_append.mp (hactual ha) with hc | hp
            · exact List.mem_append_left _ hc
            · rcases List.mem_cons.mp hp with rfl | hr
              · exact (hv ha).elim
              · exact List.mem_append_right _ hr
termination_by fuel

end D5.S3.Quantum.Schatten.NikiforovS6
