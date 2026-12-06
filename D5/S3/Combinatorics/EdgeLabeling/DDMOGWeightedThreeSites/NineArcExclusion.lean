/- GID: D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedThreeSites/NineArcExclusion
   generality: I
   mirror-B: D5/B/S3/Combinatorics/EdgeLabeling/DDMOGWeightedThreeSites/NineArcExclusion
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: kind=checker; basis=refutes=gid:D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedThreeSites/NineArcExclusion.claim; result=D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedThreeSites/NineArcExclusion.noNineArcSuccessor; claim=D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedThreeSites/NineArcExclusion.claim
   digest: Complete exclusion of the nine-arc successor permutation. -/

import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.List.FinRange
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases

/-! The nine-arc permutation certificate on the nine forced active labels. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedThreeSites.NineArcExclusion

abbrev Vertex := Fin 9

/-- The two isolated labels 10 and 11 are absent from the permutation carrier. -/
def label (v : Vertex) : ℤ := ![4, 5, 6, 7, 8, 9, 12, 13, 14] v

def permutationWeight (p : Equiv.Perm Vertex) (v : Vertex) : ℤ :=
  label (p.symm v) - label (p v)

def signedSum (w : Vertex → ℤ) (a : ℤ) : ℤ :=
  ∑ v : Vertex, if w v = a then label v else 0

private abbrev Arc := Vertex × Vertex
private def vertices : List Vertex := List.finRange 9
private def magnitudes : List ℤ := [1, 2, 3]

private theorem mem_vertices (v : Vertex) : v ∈ vertices := List.mem_finRange v

private theorem mem_magnitudes {a : ℤ} : a ∈ magnitudes ↔ 1 ≤ a ∧ a ≤ 3 := by
  simp only [magnitudes, List.mem_cons, List.not_mem_nil, or_false]
  omega

/-- If u → v → x, the incoming-minus-outgoing weight at v is label u − label x.
The lower bound also excludes digons when the second arc is added. -/
private def admissibleStep (u x : Vertex) : Bool :=
  decide (1 ≤ |label u - label x| ∧ |label u - label x| ≤ 3)

private def canExtend (arcs : List Arc) (u v : Vertex) : Bool :=
  (u != v) && arcs.all fun (x, y) =>
    (if x == v then admissibleStep u y else true) &&
    (if y == u then admissibleStep x v else true)

private def tableWeight (arcs : List Arc) (v : Vertex) : ℤ :=
  label (((arcs.map Prod.swap).lookup v).getD 0) -
    label ((arcs.lookup v).getD 0)

private def passes (arcs : List Arc) : Bool :=
  let w := tableWeight arcs
  magnitudes.all fun a =>
    (vertices.any fun v => decide (|w v| = a)) &&
    decide (signedSum w a = signedSum w (-a))

/-- Assign one successor at a time, removing its target from the available list. -/
private def search (remaining available : List Vertex) (arcs : List Arc) : Bool :=
  match remaining with
  | [] => passes arcs
  | u :: rest => available.any fun v =>
      canExtend arcs u v && search rest (available.erase v) ((u, v) :: arcs)

private theorem lookup_correct (f : Vertex → Vertex) (v : Vertex) (arcs : List Arc)
    (present : (v, f v) ∈ arcs)
    (correct : ∀ x y, (x, y) ∈ arcs → f x = y) :
    arcs.lookup v = some (f v) := by
  induction arcs with
  | nil => simp at present
  | cons arc rest ih =>
    obtain ⟨x, y⟩ := arc
    by_cases h : v = x
    · subst x
      simpa using (correct v y (by simp)).symm
    · have htail : (v, f v) ∈ rest := by
        simpa [h] using present
      have hbeq : (v == x) = false := by simpa using h
      rw [List.lookup_cons, hbeq]
      exact ih htail (fun a b hab => correct a b (List.mem_cons_of_mem _ hab))

private theorem tableWeight_correct {p : Equiv.Perm Vertex} {arcs : List Arc}
    (present : ∀ v, (v, p v) ∈ arcs)
    (correct : ∀ x y, (x, y) ∈ arcs → p x = y) :
    tableWeight arcs = permutationWeight p := by
  funext v
  have forward := lookup_correct p v arcs (present v) correct
  have backward := lookup_correct p.symm v (arcs.map Prod.swap) (by
    simpa using List.mem_map_of_mem (f := Prod.swap) (present (p.symm v))) (by
    intro a b hab
    obtain ⟨⟨x, y⟩, hmem, heq⟩ := List.mem_map.mp hab
    change (y, x) = (a, b) at heq
    cases heq
    rw [← correct b a hmem, Equiv.symm_apply_apply])
  simp [tableWeight, permutationWeight, forward, backward]

private theorem canExtend_correct {p : Equiv.Perm Vertex}
    (fixed : ∀ v, p v ≠ v)
    (bounded : ∀ v, 1 ≤ |permutationWeight p v| ∧ |permutationWeight p v| ≤ 3)
    {arcs : List Arc} (correct : ∀ x y, (x, y) ∈ arcs → p x = y)
    (u : Vertex) : canExtend arcs u (p u) = true := by
  have step (x : Vertex) : admissibleStep x (p (p x)) = true := by
    simpa [admissibleStep, permutationWeight] using bounded (p x)
  unfold canExtend
  simp only [Bool.and_eq_true, bne_iff_ne, List.all_eq_true]
  refine ⟨Ne.symm (fixed u), ?_⟩
  rintro ⟨x, y⟩ hxy
  have h := correct x y hxy
  simp only [beq_iff_eq]
  constructor
  · split
    next hx => simpa [← h, hx] using step u
    next => rfl
  · split
    next hy => simpa [← hy, ← h] using step x
    next => rfl

private theorem search_complete (p : Equiv.Perm Vertex)
    (fixed : ∀ v, p v ≠ v)
    (bounded : ∀ v, 1 ≤ |permutationWeight p v| ∧ |permutationWeight p v| ≤ 3)
    (occupied : ∀ a : ℤ, 1 ≤ a → a ≤ 3 → ∃ v, |permutationWeight p v| = a)
    (balanced : ∀ a : ℤ, 1 ≤ a → a ≤ 3 →
      signedSum (permutationWeight p) a = signedSum (permutationWeight p) (-a))
    (remaining available : List Vertex) (arcs : List Arc)
    (distinct : remaining.Nodup)
    (correct : ∀ x y, (x, y) ∈ arcs → p x = y)
    (present : ∀ x, x ∉ remaining → (x, p x) ∈ arcs)
    (ready : ∀ x ∈ remaining, p x ∈ available) :
    search remaining available arcs = true := by
  induction remaining generalizing available arcs with
  | nil =>
    have hw := tableWeight_correct (fun x => present x (by simp)) correct
    simp only [search, passes, hw, List.all_eq_true, Bool.and_eq_true,
      List.any_eq_true, decide_eq_true_eq]
    intro a ha
    obtain ⟨hlo, hhi⟩ := mem_magnitudes.mp ha
    obtain ⟨v, hv⟩ := occupied a hlo hhi
    exact ⟨⟨v, mem_vertices v, hv⟩, balanced a hlo hhi⟩
  | cons u rest ih =>
    unfold search
    apply List.any_eq_true.mpr
    refine ⟨p u, ready u (by simp), ?_⟩
    simp only [Bool.and_eq_true, canExtend_correct fixed bounded correct, true_and]
    have hd := List.nodup_cons.mp distinct
    apply ih
    · exact hd.2
    · intro x y hxy
      rcases List.mem_cons.mp hxy with h | h
      · cases h
        rfl
      · exact correct x y h
    · intro x hx
      by_cases h : x = u
      · subst x
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (present x (by simp [h, hx]))
    · intro x hx
      have h : x ≠ u := fun he => hd.1 (he ▸ hx)
      exact (List.mem_erase_of_ne (fun he => h (p.injective he))).mpr
        (ready x (List.mem_cons_of_mem _ hx))

-- Assign label 9 first, then the three largest labels.
private def laterSources : List Vertex := [6, 7, 8, 0, 1, 2, 3, 4]
private def sources : List Vertex := 5 :: laterSources

private theorem mem_sources (v : Vertex) : v ∈ sources := by
  fin_cases v <;> decide

private theorem first_choice_rejected (v : Vertex) :
    (canExtend [] 5 v && search laterSources (vertices.erase v) [(5, v)]) = false := by
  fin_cases v <;> decide +kernel

private theorem search_rejected : search sources vertices [] = false := by
  simp [sources, search, List.any_eq_false, first_choice_rejected]

/-- A fixed-point-free and digon-free successor permutation with all three
admissible magnitudes occupied and equal actual-label sums at each site. -/
def claim : Prop :=
  ∃ p : Equiv.Perm Vertex,
    (∀ v, p v ≠ v) ∧
    (∀ v, p (p v) ≠ v) ∧
    (∀ v, 1 ≤ |permutationWeight p v| ∧ |permutationWeight p v| ≤ 3) ∧
    (∀ a : ℤ, 1 ≤ a → a ≤ 3 → ∃ v, |permutationWeight p v| = a) ∧
    ∀ a : ℤ, 1 ≤ a → a ≤ 3 →
      signedSum (permutationWeight p) a = signedSum (permutationWeight p) (-a)

/-- The complete successor search excludes every permutation satisfying the site conditions. -/
theorem noNineArcSuccessor : ¬ claim := by
  rintro ⟨p, fixed, _noDigons, bounded, occupied, balanced⟩
  have accepted := search_complete p fixed bounded occupied balanced sources vertices []
    (by decide) (by simp) (fun x h => (h (mem_sources x)).elim) (fun x _ => mem_vertices (p x))
  rw [search_rejected] at accepted
  cases accepted

end D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedThreeSites.NineArcExclusion
