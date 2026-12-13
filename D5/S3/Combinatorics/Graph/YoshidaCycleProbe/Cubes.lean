import D5.S3.Combinatorics.Graph.YoshidaCycleProbe.Readout
import D5.S0.Certificates.LRATUnsatisfiable

/-! Clause semantics for the packed six-cycle chain witnesses. -/

namespace YoshidaCycleProbe

/-- The clause excludes precisely the colors assigned by the cube. -/
def cubeClause (cube : List (Nat × Bool)) : Sat.Clause :=
  cube.map fun (i, b) => if b then .neg i else .pos i

theorem cubeClause_falsified (v : Nat → Bool) (cube : List (Nat × Bool)) :
    ¬ (show Sat.Valuation from fun i => v i = true).satisfies (cubeClause cube) ↔
    ∀ entry ∈ cube, v entry.1 = entry.2 := by
  induction cube with
  | nil => simp [cubeClause, Sat.Valuation.satisfies]
  | cons entry rest ih =>
    rcases entry with ⟨i, b⟩
    change ¬ ((show Sat.Valuation from fun j => v j = true).neg
      (if b then .neg i else .pos i) →
      (show Sat.Valuation from fun j => v j = true).satisfies (cubeClause rest)) ↔ _
    rw [not_imp, List.forall_mem_cons, ih]
    cases hb : v i <;> cases b <;> simp [Sat.Valuation.neg, hb]

/-- Graph6 column-major index. Diagonals are ignored by the cycle propositions. -/
def edgeIndex {n : ℕ} : Sym2 (Fin n) → Nat := Sym2.lift ⟨fun a b =>
  let hi := max a.val b.val
  hi * (hi - 1) / 2 + min a.val b.val, fun a b => by
    dsimp only
    rw [max_comm a.val b.val, min_comm a.val b.val]⟩

def indexedColoring (v : Nat → Bool) : Coloring 8 := v ∘ edgeIndex

def rowCube (r : Row) : List (Nat × Bool) :=
  (List.finRange 6).flatMap fun j =>
    ((List.finRange 6).filter fun i => i ∈ r.masks j).map fun i =>
      (edgeIndex (placedEdge (r.place j) i), r.color j)

theorem fits_of_cube {r : Row} {v : Nat → Bool}
    (h : ∀ entry ∈ rowCube r, v entry.1 = entry.2) :
    Fits (indexedColoring v) r := by
  intro j i hi
  apply h (edgeIndex (placedEdge (r.place j) i), r.color j)
  exact List.mem_flatMap.mpr ⟨j, List.mem_finRange _, List.mem_map.mpr
    ⟨i, List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true hi⟩, rfl⟩⟩

/-- Every coloring covered by a checked row cube has a literal Ramsey chain. -/
theorem row_cube_sound {r : Row} {v : Nat → Bool} (hr : Valid r)
    (h : ∀ entry ∈ rowCube r, v entry.1 = entry.2) :
    HasChain (indexedColoring v) :=
  row_sound hr (fits_of_cube h)

/-- An LRAT refutation of the complement of the row cubes proves coverage
of every coloring satisfying the extra clauses. -/
theorem lrat_cover_sound_under (rows : List Row) (hr : ∀ r ∈ rows, Valid r)
    (extra : Sat.Fmla)
    (proof : D5.S0.Certificates.LRATUnsatisfiable.Refutation
      (extra ++ rows.map (cubeClause ∘ rowCube))) (v : Nat → Bool)
    (hv : (show Sat.Valuation from fun i => v i = true).satisfies_fmla extra) :
    HasChain (indexedColoring v) := by
  by_contra hn
  let valuation : Sat.Valuation := fun i => v i = true
  apply proof.sound valuation
  constructor
  intro cl hcl
  rcases List.mem_append.mp hcl with he | hrow
  · exact hv.prop _ he
  · obtain ⟨r, hmem, rfl⟩ := List.mem_map.mp hrow
    by_contra hfalse
    exact hn (row_cube_sound (hr r hmem) ((cubeClause_falsified v _).mp hfalse))

/-- An LRAT refutation with no extra clauses gives every indexed coloring a chain. -/
theorem lrat_cover_sound (rows : List Row) (hr : ∀ r ∈ rows, Valid r)
    (proof : D5.S0.Certificates.LRATUnsatisfiable.Refutation
      (rows.map (cubeClause ∘ rowCube))) (v : Nat → Bool) :
    HasChain (indexedColoring v) :=
  lrat_cover_sound_under rows hr [] proof v ⟨fun _ h => (List.not_mem_nil h).elim⟩

/-- A left inverse for the graph6 index on actual host edges. -/
def edgeAt (i : Nat) : Sym2 (Fin 8) :=
  ((List.finRange 8).flatMap fun b =>
    ((List.finRange 8).filter (· < b)).map fun a => s(a,b))[i]?.getD s(0,0)

private theorem edgeAt_index_aux :
    ∀ a b : Fin 8, a ≠ b → edgeAt (edgeIndex s(a,b)) = s(a,b) := by decide

theorem edgeAt_index (e : Sym2 (Fin 8)) (h : ¬e.IsDiag) :
    edgeAt (edgeIndex e) = e := by
  induction e using Sym2.inductionOn with
  | hf a b => exact edgeAt_index_aux a b (fun he => h (Sym2.mk_isDiag_iff.mpr he))

/-- Transfer a universal indexed readout to all red-blue edge colorings, ignoring diagonal values. -/
theorem all_colorings_of_indexed
    (h : ∀ v : Nat → Bool, HasChain (indexedColoring v)) :
    ∀ c : Coloring 8, HasChain c := by
  intro c
  obtain ⟨L, hn, hm, hd, he, ht⟩ := h (c ∘ edgeAt)
  refine ⟨L, hn, ?_, hd, he, ht⟩
  intro i
  obtain ⟨b, hb⟩ := hm i
  refine ⟨b, fun e he' => ?_⟩
  have hfit := hb e he'
  have hediag : ¬ e.IsDiag := (L i).spanningCoe.not_isDiag_of_mem_edgeSet he'
  change c (edgeAt (edgeIndex e)) = b at hfit
  rw [edgeAt_index e hediag] at hfit
  exact hfit

/-- A checked refutation covering all graph6 assignments gives the literal K8 chain bound. -/
theorem k8_of_lrat_cover (rows : List Row) (hr : ∀ r ∈ rows, Valid r)
    (proof : D5.S0.Certificates.LRATUnsatisfiable.Refutation
      (rows.map (cubeClause ∘ rowCube))) :
    ∀ c : Coloring 8, HasChain c :=
  all_colorings_of_indexed (lrat_cover_sound rows hr proof)

/--
info: 'YoshidaCycleProbe.row_cube_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms row_cube_sound

/--
info: 'YoshidaCycleProbe.lrat_cover_sound_under' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms lrat_cover_sound_under

/--
info: 'YoshidaCycleProbe.k8_of_lrat_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms k8_of_lrat_cover

end YoshidaCycleProbe
