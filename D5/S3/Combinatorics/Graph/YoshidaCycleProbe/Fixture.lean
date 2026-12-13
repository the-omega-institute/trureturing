import D5.S3.Combinatorics.Graph.YoshidaCycleProbe.Cubes

/-! Kernel replay on the eight free edges of one tested face of the K8 coloring cube. -/

namespace YoshidaCycleProbe

private def testRows : List Row := [decode 68701883424 21804167822113391765900955386526 0, decode 68701883424 21804167822113391765900955386526 1]

private def pinClause (entry : Nat × Bool) : Sat.Clause :=
  [if entry.2 then .pos entry.1 else .neg entry.1]

private def pins : List (Nat × Bool) :=
  (rowCube (decode 68701883424 21804167822113391765900955386526 0)).drop 1

private theorem pins_satisfied (v : Nat → Bool) (hv : ∀ e ∈ pins, v e.1 = e.2) :
    (show Sat.Valuation from fun i => v i = true).satisfies_fmla (pins.map pinClause) := by
  constructor
  intro cl hcl
  obtain ⟨⟨i, b⟩, hm, rfl⟩ := List.mem_map.mp hcl
  have he : v i = b := hv _ hm
  cases b <;> simp [pinClause, Sat.Valuation.satisfies, Sat.Valuation.neg, he]

private theorem fixture_refutation :
    D5.S0.Certificates.LRATUnsatisfiable.Refutation
      (pins.map pinClause ++ testRows.map (cubeClause ∘ rowCube)) := by
  constructor
  run_tac
    let (_, _, _, proof) ← Mathlib.Tactic.Sat.fromLRATAux
      "p cnf 28 22\n-18 0\n-20 0\n-19 0\n-16 0\n-2 0\n-14 0\n-15 0\n-8 0\n-17 0\n-10 0\n-4 0\n-1 0\n-3 0\n-13 0\n-12 0\n-5 0\n-6 0\n-9 0\n-7 0\n-11 0\n21 18 20 19 16 2 14 15 8 17 10 4 1 3 13 12 5 6 9 7 11 0\n-21 18 20 19 16 2 14 15 8 17 10 4 1 3 13 12 5 6 9 7 11 0\n" "23 21 0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 0\n23 d 21 0\n24 0 23 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 22 0\n" `c6Fixture
    Lean.Elab.Tactic.closeMainGoal `run_tac proof

/-- The original chain and its two singleton colors cover every completion of
the twenty prescribed colors. -/
theorem k8_fixture (v : Nat → Bool) (hv : ∀ e ∈ pins, v e.1 = e.2) :
    HasChain (indexedColoring v) := by
  apply lrat_cover_sound_under testRows _ _ fixture_refutation v (pins_satisfied v hv)
  intro r hr
  simp only [testRows, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;> decide +kernel

example : pins.length = 20 ∧ (pins.map Prod.fst).Nodup := by
  decide +kernel

/--
info: 'YoshidaCycleProbe.k8_fixture' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms k8_fixture

end YoshidaCycleProbe
