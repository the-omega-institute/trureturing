/- GID: D5/S3/Arith/Lattices/PadicTree/HurwitzMachine
   generality: G
   mirror-B: D5/B/S3/Arith/Lattices/PadicTree/HurwitzMachine
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Hurwitz programs run on pairs of a tree vertex and an integer content. -/

import D5.S3.Arith.Lattices.PadicTree.HurwitzSplitting

/-!
# First-match programs on the tree of lattice classes

Fix an integral splitting `φ` of the rational quaternions at `p`. A nonzero quaternion `x` has a
vertex `v(x) = [ℤ_p² φ(x)]` in the tree of lattice classes and a content `c(x)`, the largest `c` for
which `p ^ (-c) x` is a Hurwitz quaternion. Right multiplication by `q` moves the vertex by the
automorphism `g_q` of the tree.

* `dist_rootVertex_vertex`: the distance of `v(x)` from the root is `v_p(N(x)) - 2 c(x)`.
* `content_mul`: the content is additive up to the overlap of two root paths, which gives an
  explicit criterion for a rule to apply.
* `firedRule_congr`: the rule that fires is determined by finitely many edges of the root path and
  by the truncated content.
* `run_congr`: the whole run is determined by the vertex and the content of the start.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Arith.Lattices.PadicTree.HurwitzMachine

open Matrix
open scoped Quaternion
open D5.S0.Computability.SinglePrimeQuaternion.Machine
open D5.S3.Combinatorics.Graph.Distances.RootedTreeOverlap
open LatticeTree HurwitzSplitting

variable {p : ℕ} [hp : Fact p.Prime]

/-- The vertex `v(x) = [ℤ_p² φ(x)]` of the tree attached to the quaternion `x`. -/
noncomputable def vertex (φ : ℍ[ℚ] →+* Matrix (Fin 2) (Fin 2) ℚ_[p]) (x : ℍ[ℚ]) :
    LatticeVertex p := vertexOf (φ x)

/-- The automorphism `g_q : [Λ] ↦ [Λ φ(q)]` of the tree attached to an invertible quaternion `q`. -/
noncomputable def treeMul (φ : ℍ[ℚ] →+* Matrix (Fin 2) (Fin 2) ℚ_[p]) (q : ℍ[ℚ]ˣ) :
    latticeGraph p ≃g latticeGraph p :=
  translate (Units.map φ.toMonoidHom q)

/-- The index of the rule that fires at `Ψ`, or `none` if the machine halts at `Ψ`. -/
noncomputable def firedRule (Q : List ℍ[ℚ]) (Ψ : ℍ[ℚ]) : Option ℕ :=
  open Classical in Q.findIdx? fun q => decide (Ψ * q ∈ hurwitz)

variable {φ : ℍ[ℚ] →+* Matrix (Fin 2) (Fin 2) ℚ_[p]}

private theorem det_ne_zero {x : ℍ[ℚ]} (hx : x ≠ 0) : (φ x).det ≠ 0 := by
  rw [(trace_det φ x).2, Rat.cast_ne_zero]
  exact Quaternion.normSq_ne_zero.2 hx

private theorem ne_zero_of_ne_zero {x : ℍ[ℚ]} (hx : x ≠ 0) : φ x ≠ 0 := by
  intro h
  apply det_ne_zero (φ := φ) hx
  rw [h, Matrix.det_zero]

/-- The vertex of a nonzero `x` in `H[1/p]` is at distance `v_p(N(x)) - 2 c(x)` from the root. -/
theorem dist_rootVertex_vertex (hφ : IsIntegralSplitting φ) {x : ℍ[ℚ]} (hx : x ∈ hurwitzAway p)
    (hx0 : x ≠ 0) :
    ((latticeGraph p).dist (rootVertex p) (vertex φ x) : ℤ) = height p x - 2 * content p x := by
  have h1 := (isTree_latticeGraph p).2.2.1 1 (φ x) (by simp) (det_ne_zero hx0)
  have h2 : content p x = matContent (φ x) :=
    (isLeast_content hφ hx hx0).2.unique (isLeast_matContent (ne_zero_of_ne_zero hx0)).1
  rw [inv_one, mul_one, (trace_det φ x).2, Padic.valuation_ratCast, ← h2] at h1
  exact h1

private theorem vertex_mul {Ψ : ℍ[ℚ]} (hΨ : Ψ ≠ 0) (q : ℍ[ℚ]ˣ) :
    vertex φ (Ψ * q) = treeMul φ q (vertex φ Ψ) := by
  rw [vertex, vertex, map_mul, treeMul, ((isTree_latticeGraph p).2.2.2 _).1 _ (det_ne_zero hΨ)]
  rfl

private theorem treeMul_root (q : ℍ[ℚ]ˣ) : treeMul φ q (rootVertex p) = vertex φ q := by
  rw [treeMul, rootVertex, ((isTree_latticeGraph p).2.2.2 _).1 _ (by simp), one_mul]
  rfl

private theorem dist_treeMul (q : ℍ[ℚ]ˣ) (v w : LatticeVertex p) :
    (latticeGraph p).dist (treeMul φ q v) (treeMul φ q w) = (latticeGraph p).dist v w :=
  ((isTree_latticeGraph p).2.2.2 _).2.2 v w

private theorem dist_root_symm (q : ℍ[ℚ]ˣ) :
    (latticeGraph p).dist (rootVertex p) ((treeMul φ q).symm (rootVertex p)) =
      (latticeGraph p).dist (rootVertex p) (vertex φ q) := by
  rw [← dist_treeMul q, RelIso.apply_symm_apply, treeMul_root, SimpleGraph.dist_comm]

private theorem height_mul {x y : ℍ[ℚ]} (hx : x ≠ 0) (hy : y ≠ 0) :
    height p (x * y) = height p x + height p y := by
  rw [height, map_mul, padicValRat.mul (Quaternion.normSq_ne_zero.2 hx)
    (Quaternion.normSq_ne_zero.2 hy), height, height]

/-- **The content cocycle.** Let `Ψ` and `q` be nonzero elements of `H[1/p]`, and write `(v | a)_o`
for the number of edges shared by the paths from the root `o` to `v` and to `a`. Then
`v(Ψ q) = g_q v(Ψ)` and `c(Ψ q) = c(Ψ) + c(q) + (v(Ψ) | g_q⁻¹ o)_o`. Hence `Ψ q` is a Hurwitz
quaternion exactly when `c(Ψ) ≥ -c(q) - (v(Ψ) | g_q⁻¹ o)_o`, and a program whose first rule is `q`
applies this rule at `Ψ` as soon as `c(Ψ) ≥ -c(q)`. -/
theorem content_mul (hφ : IsIntegralSplitting φ) {Ψ : ℍ[ℚ]} (hΨ : Ψ ∈ hurwitzAway p)
    (hΨ0 : Ψ ≠ 0) (q : ℍ[ℚ]ˣ) (hq : (q : ℍ[ℚ]) ∈ hurwitzAway p) :
    vertex φ (Ψ * q) = treeMul φ q (vertex φ Ψ) ∧
      content p (Ψ * q) = content p Ψ + content p q +
        commonEdges (latticeGraph p) (rootVertex p) (vertex φ Ψ)
          ((treeMul φ q).symm (rootVertex p)) ∧
      (Ψ * q ∈ hurwitz ↔ -content p q - commonEdges (latticeGraph p) (rootVertex p) (vertex φ Ψ)
        ((treeMul φ q).symm (rootVertex p)) ≤ content p Ψ) ∧
      (-content p q ≤ content p Ψ → ∀ Q : List ℍ[ℚ], step (q :: Q) Ψ = some (Ψ * q)) := by
  have hq0 : (q : ℍ[ℚ]) ≠ 0 := q.ne_zero
  have hΨq := (hurwitzAway p).mul_mem hΨ hq
  have hΨq0 : Ψ * q ≠ 0 := mul_ne_zero hΨ0 hq0
  have hc : content p (Ψ * q) = content p Ψ + content p q +
      commonEdges (latticeGraph p) (rootVertex p) (vertex φ Ψ)
        ((treeMul φ q).symm (rootVertex p)) := by
    have hd := dist_add_two_mul_commonEdges (isTree_latticeGraph p).1 (rootVertex p) (vertex φ Ψ)
      ((treeMul φ q).symm (rootVertex p))
    have e1 : (latticeGraph p).dist (vertex φ Ψ) ((treeMul φ q).symm (rootVertex p)) =
        (latticeGraph p).dist (rootVertex p) (vertex φ (Ψ * q)) := by
      rw [← dist_treeMul q, RelIso.apply_symm_apply, vertex_mul hΨ0 q, SimpleGraph.dist_comm]
    rw [e1, dist_root_symm] at hd
    have h1 := dist_rootVertex_vertex hφ hΨ hΨ0
    have h2 := dist_rootVertex_vertex hφ hq hq0
    have h3 := dist_rootVertex_vertex hφ hΨq hΨq0
    rw [height_mul hΨ0 hq0] at h3
    have hd' : ((latticeGraph p).dist (rootVertex p) (vertex φ (Ψ * q)) : ℤ) + 2 * (commonEdges
        (latticeGraph p) (rootVertex p) (vertex φ Ψ) ((treeMul φ q).symm (rootVertex p)) : ℤ) =
        (latticeGraph p).dist (rootVertex p) (vertex φ Ψ) +
          (latticeGraph p).dist (rootVertex p) (vertex φ q) := by exact_mod_cast hd
    linarith
  have hmem : Ψ * q ∈ hurwitz ↔ -content p q - commonEdges (latticeGraph p) (rootVertex p)
      (vertex φ Ψ) ((treeMul φ q).symm (rootVertex p)) ≤ content p Ψ := by
    have h := (isLeast_content hφ hΨq hΨq0).1 0
    rw [neg_zero, zpow_zero, one_smul] at h
    rw [h, hc]
    omega
  refine ⟨vertex_mul hΨ0 q, hc, hmem, fun h Q => ?_⟩
  have h' : Ψ * q ∈ hurwitz := hmem.2 (by omega)
  simp [step, h']

/-! ### The run depends only on the vertex and the content -/

private theorem findIdx?_congr {α : Type*} {P P' : α → Bool} (l : List α)
    (h : ∀ a ∈ l, P a = P' a) : l.findIdx? P = l.findIdx? P' := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.findIdx?_cons, List.findIdx?_cons, h a (by simp), ih fun b hb => h b (by simp [hb])]

private theorem firedRule_congr_of_iff {Q : List ℍ[ℚ]} {Ψ Ψ' : ℍ[ℚ]}
    (h : ∀ q ∈ Q, (Ψ * q ∈ hurwitz ↔ Ψ' * q ∈ hurwitz)) : firedRule Q Ψ = firedRule Q Ψ' := by
  classical
  unfold firedRule
  exact findIdx?_congr Q fun q hq => decide_eq_decide.2 (h q hq)

/-- **The fired rule reads finitely many edges.** Let `M ≥ -c(q)` and `R ≥ v_p(N(q)) - 2 c(q)` for
every rule `q`. If the truncated contents `min(c, M)` of two states agree and the paths from the
root to their vertices share the first `R` edges, then the same rule fires at both, or the machine
halts at both. -/
theorem firedRule_congr (hφ : IsIntegralSplitting φ) {Q : List ℍ[ℚ]}
    (hQ : ∀ q ∈ Q, q ∈ hurwitzAway p ∧ q ≠ 0) {M : ℤ} {R : ℕ}
    (hM : ∀ q ∈ Q, -content p q ≤ M) (hR : ∀ q ∈ Q, height p q - 2 * content p q ≤ R)
    {Ψ Ψ' : ℍ[ℚ]} (hΨ : Ψ ∈ hurwitzAway p) (hΨ' : Ψ' ∈ hurwitzAway p) (h0 : Ψ ≠ 0) (h0' : Ψ' ≠ 0)
    (hc : min (content p Ψ) M = min (content p Ψ') M)
    {P : (latticeGraph p).Walk (rootVertex p) (vertex φ Ψ)}
    {P' : (latticeGraph p).Walk (rootVertex p) (vertex φ Ψ')} (hP : P.IsPath) (hP' : P'.IsPath)
    (hPP' : ∀ k ≤ R, P.getVert k = P'.getVert k) : firedRule Q Ψ = firedRule Q Ψ' := by
  apply firedRule_congr_of_iff
  intro q hq
  obtain ⟨hq1, hq0⟩ := hQ q hq
  have h1 := (content_mul hφ hΨ h0 (Units.mk0 q hq0) hq1).2.2.1
  have h2 := (content_mul hφ hΨ' h0' (Units.mk0 q hq0) hq1).2.2.1
  simp only [Units.val_mk0] at h1 h2
  have hdist : (latticeGraph p).dist (rootVertex p)
      ((treeMul φ (Units.mk0 q hq0)).symm (rootVertex p)) ≤ R := by
    rw [dist_root_symm]
    have := dist_rootVertex_vertex hφ hq1 hq0
    have := hR q hq
    simp only [Units.val_mk0]
    omega
  rw [h1, h2,
    commonEdges_congr (isTree_latticeGraph p).1 hP hP' fun k hk => hPP' k (hk.trans hdist)]
  have := hM q hq
  constructor <;> intro h' <;> omega

private theorem step_rel (hφ : IsIntegralSplitting φ) {Q : List ℍ[ℚ]}
    (hQ : ∀ q ∈ Q, q ∈ hurwitzAway p ∧ q ≠ 0) (Ψ Ψ' : ℍ[ℚ])
    (h : (Ψ ∈ hurwitzAway p ∧ Ψ ≠ 0) ∧ (Ψ' ∈ hurwitzAway p ∧ Ψ' ≠ 0) ∧
      vertex φ Ψ = vertex φ Ψ' ∧ content p Ψ = content p Ψ') :
    Option.Rel (fun Ψ Ψ' => (Ψ ∈ hurwitzAway p ∧ Ψ ≠ 0) ∧ (Ψ' ∈ hurwitzAway p ∧ Ψ' ≠ 0) ∧
      vertex φ Ψ = vertex φ Ψ' ∧ content p Ψ = content p Ψ') (step Q Ψ) (step Q Ψ') := by
  obtain ⟨⟨hΨ, h0⟩, ⟨hΨ', h0'⟩, hv, hc⟩ := h
  induction Q with
  | nil => simp [step]
  | cons q Q ih =>
    obtain ⟨hq1, hq0⟩ := hQ q (by simp)
    obtain ⟨v1, c1, m1, -⟩ := content_mul hφ hΨ h0 (Units.mk0 q hq0) hq1
    obtain ⟨v2, c2, m2, -⟩ := content_mul hφ hΨ' h0' (Units.mk0 q hq0) hq1
    simp only [Units.val_mk0] at v1 c1 m1 v2 c2 m2
    rw [hv, hc, ← m2] at m1
    by_cases hq : Ψ * q ∈ hurwitz
    · have s1 : step (q :: Q) Ψ = some (Ψ * q) := by simp [step, hq]
      have s2 : step (q :: Q) Ψ' = some (Ψ' * q) := by simp [step, m1.1 hq]
      rw [s1, s2]
      exact .some ⟨⟨(hurwitzAway p).mul_mem hΨ hq1, mul_ne_zero h0 hq0⟩,
        ⟨(hurwitzAway p).mul_mem hΨ' hq1, mul_ne_zero h0' hq0⟩, by rw [v1, v2, hv],
        by rw [c1, c2, hv, hc]⟩
    · have hq' : Ψ' * q ∉ hurwitz := fun h' => hq (m1.2 h')
      have s1 : step (q :: Q) Ψ = step Q Ψ := by simp [step, hq]
      have s2 : step (q :: Q) Ψ' = step Q Ψ' := by simp [step, hq']
      rw [s1, s2]
      exact ih fun r hr => hQ r (by simp [hr])

/-- **The run is a function of the vertex and the content.** Two starts with the same vertex and the
same content pass through states with the same vertices and contents, fire the same rules, and halt
after the same number of steps. -/
theorem run_congr (hφ : IsIntegralSplitting φ) {Q : List ℍ[ℚ]}
    (hQ : ∀ q ∈ Q, q ∈ hurwitzAway p ∧ q ≠ 0) {Ψ Ψ' : ℍ[ℚ]} (hΨ : Ψ ∈ hurwitzAway p)
    (hΨ' : Ψ' ∈ hurwitzAway p) (h0 : Ψ ≠ 0) (h0' : Ψ' ≠ 0) (hv : vertex φ Ψ = vertex φ Ψ')
    (hc : content p Ψ = content p Ψ') :
    (∀ n, (run (step Q) n Ψ).map (fun x => (vertex φ x, content p x, firedRule Q x)) =
      (run (step Q) n Ψ').map (fun x => (vertex φ x, content p x, firedRule Q x))) ∧
      haltingTime (step Q) Ψ = haltingTime (step Q) Ψ' := by
  obtain ⟨h1, h2⟩ := haltingTime_congr (step_rel hφ hQ)
    (a := Ψ) (b := Ψ') ⟨⟨hΨ, h0⟩, ⟨hΨ', h0'⟩, hv, hc⟩
  refine ⟨fun n => ?_, h2⟩
  have h3 := h1 n
  revert h3
  generalize run (step Q) n Ψ = x
  generalize run (step Q) n Ψ' = y
  intro h3
  cases h3 with
  | none => rfl
  | some h =>
    obtain ⟨⟨hΦ, hΦ0⟩, ⟨hΦ', hΦ0'⟩, hv, hc⟩ := h
    simp only [Option.map_some, hv, hc]
    rw [firedRule_congr_of_iff fun q hq => ?_]
    have m1 := (content_mul hφ hΦ hΦ0 (Units.mk0 q (hQ q hq).2) (hQ q hq).1).2.2.1
    have m2 := (content_mul hφ hΦ' hΦ0' (Units.mk0 q (hQ q hq).2) (hQ q hq).1).2.2.1
    simp only [Units.val_mk0] at m1 m2
    rw [m1, m2, hv, hc]

end D5.S3.Arith.Lattices.PadicTree.HurwitzMachine
