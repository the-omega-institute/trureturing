/- GID: D5/S3/Combinatorics/Graph/TernaryKernel/ExactCover
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/TernaryKernel/ExactCover
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [D5/S3/Combinatorics/Graph/TernaryKernel/Fibers, mathlib/module/Mathlib.Data.Matrix.Block]
   utility: none
   digest: A bipartite incidence graph has ternary kernel defect zero or one according to Exact Cover. -/

import D5.S3.Combinatorics.Graph.TernaryKernel.Fibers
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.Linarith

/-! The Exact Cover reduction through a zero-one rectangular system. -/

set_option autoImplicit false

open scoped BigOperators Matrix

namespace D5.S3.Combinatorics.Graph.TernaryKernel.ExactCover

open Fibers

/-- The five families of equations in the incidence block. -/
inductive Equation (R C : Type*)
  | balance
  | choice (i : C)
  | cover (j : R)
  | upper (j : R)
  | lower (j : R)
  deriving DecidableEq, Fintype

/-- The free variables and the five families of pivot variables. -/
inductive Variable (R C : Type*)
  | t | s
  | x (i : C)
  | y (i : C)
  | u (j : R)
  | v (j : R)
  | w (j : R)
  deriving DecidableEq, Fintype

variable {R C : Type*} [Fintype R] [Fintype C] [DecidableEq R] [DecidableEq C]

private def xEmbedding : C ↪ Variable R C :=
  ⟨Variable.x, fun _ _ => Variable.x.inj⟩

/-- The variables with coefficient one in each row of the reduction. -/
def support (M : R → C → Bool) : Equation R C → Finset (Variable R C)
  | .balance => {.t, .s}
  | .choice i => {.x i, .y i, .s}
  | .cover j => insert .s (insert (.u j)
      ((Finset.univ.filter fun i => M j i = true).map xEmbedding))
  | .upper j => {.u j, .v j, .s}
  | .lower j => {.u j, .w j, .t}

/-- The coefficient matrix of the Exact Cover equations. -/
def block (M : R → C → Bool) : Matrix (Equation R C) (Variable R C) ℝ :=
  fun e a => if a ∈ support M e then 1 else 0

/-- A Boolean incidence matrix has an exact cover when some subfamily covers every row once. -/
def HasExactCover (M : R → C → Bool) : Prop :=
  ∃ x : C → ℝ, (∀ i, x i = 0 ∨ x i = 1) ∧
    ∀ j, (∑ i, (if M j i then 1 else 0) * x i) = 1

private theorem block_apply (M : R → C → Bool) (z : Variable R C → ℝ) (e : Equation R C) :
    (block M *ᵥ z) e = ∑ a ∈ support M e, z a := by
  simp [block, Matrix.mulVec, dotProduct]

private theorem block_equations (M : R → C → Bool) (z : Variable R C → ℝ) (e : Equation R C) :
    (block M *ᵥ z) e = match e with
      | .balance => z .t + z .s
      | .choice i => z (.x i) + z (.y i) + z .s
      | .cover j => (∑ i, (if M j i then 1 else 0) * z (.x i)) + z (.u j) + z .s
      | .upper j => z (.u j) + z (.v j) + z .s
      | .lower j => z (.u j) + z (.w j) + z .t := by
  cases e <;> rw [block_apply] <;>
    simp [support, xEmbedding, Finset.sum_insert, add_comm, add_left_comm]
  rw [Finset.sum_filter]
  rfl

private def adjacency (M : R → C → Bool) :
    Matrix (Equation R C ⊕ Variable R C) (Equation R C ⊕ Variable R C) ℝ :=
  Matrix.fromBlocks 0 (block M) (block M)ᵀ 0

private def adjacent (M : R → C → Bool) :
    (Equation R C ⊕ Variable R C) → (Equation R C ⊕ Variable R C) → Prop
  | .inl e, .inr a | .inr a, .inl e => a ∈ support M e
  | _, _ => False

/-- The graph with equation and variable vertices joined at the nonzero coefficients. -/
def graph (M : R → C → Bool) : SimpleGraph (Equation R C ⊕ Variable R C) where
  Adj := adjacent M
  symm := ⟨by intro i j; cases i <;> cases j <;> exact id⟩
  loopless := ⟨by intro i; cases i <;> exact id⟩

instance (M : R → C → Bool) : DecidableRel (graph M).Adj :=
  fun i j => show Decidable (adjacent M i j) from by
    cases i <;> cases j <;> dsimp [adjacent] <;> infer_instance

omit [Fintype R] in
private theorem graph_adjMatrix (M : R → C → Bool) :
    (graph M).adjMatrix ℝ = adjacency M := by
  ext i j
  rw [SimpleGraph.adjMatrix_apply]
  cases i <;> cases j <;> simp [adjacency, block, graph, adjacent]

private theorem block_surjective (M : R → C → Bool) : Function.Surjective (block M).mulVec := by
  intro b
  let s := b .balance
  let u := fun j => b (.cover j) - s
  let z : Variable R C → ℝ
    | .t => 0
    | .s => s
    | .x _ => 0
    | .y i => b (.choice i) - s
    | .u j => u j
    | .v j => b (.upper j) - u j - s
    | .w j => b (.lower j) - u j
  refine ⟨z, ?_⟩
  funext e
  rw [block_equations]
  cases e <;> simp [z, u, s]
  ring

private theorem transpose_kernel (M : R → C → Bool) (p : Equation R C → ℝ)
    (hp : (block M)ᵀ *ᵥ p = 0) : p = 0 := by
  obtain ⟨z, hz⟩ := block_surjective M p
  have h : p ⬝ᵥ p = 0 := by
    calc
      p ⬝ᵥ p = p ⬝ᵥ (block M *ᵥ z) := by rw [hz]
      _ = ((block M)ᵀ *ᵥ p) ⬝ᵥ z := by rw [dotProduct_comm ((block M)ᵀ *ᵥ p), Matrix.dotProduct_transpose_mulVec]
      _ = 0 := by simp [hp]
  funext e
  have he := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j (_ : j ∈ Finset.univ) => mul_self_nonneg (p j))).mp h e (Finset.mem_univ e)
  exact mul_self_eq_zero.mp he

private abbrev Kernel (M : R → C → Bool) :=
  LinearMap.ker (graph M |>.adjMatrix ℝ).mulVecLin

private theorem mem_kernel (M : R → C → Bool) (z : Equation R C ⊕ Variable R C → ℝ) :
    z ∈ Kernel M ↔ (∀ e, z (.inl e) = 0) ∧ block M *ᵥ (z ∘ Sum.inr) = 0 := by
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, graph_adjMatrix, adjacency,
    Matrix.fromBlocks_mulVec]
  constructor
  · intro h
    have h₁ : block M *ᵥ (z ∘ Sum.inr) = 0 := by
      funext e
      simpa using congrFun h (.inl e)
    have h₂ : (block M)ᵀ *ᵥ (z ∘ Sum.inl) = 0 := by
      funext a
      simpa using congrFun h (.inr a)
    exact ⟨fun e => congrFun (transpose_kernel M _ h₂) e, h₁⟩
  · rintro ⟨hl, hr⟩
    have hz : z ∘ Sum.inl = 0 := funext hl
    funext a
    cases a <;> simp [hz, hr]

private def image (M : R → C → Bool) (p : Option C → ℝ) (j : R) : ℝ :=
  ∑ i, (if M j i then 1 else 0) * p (some i)

private def liftVars (M : R → C → Bool) (p : Option C → ℝ) : Variable R C → ℝ
  | .t => p none
  | .s => -p none
  | .x i => p (some i)
  | .y i => p none - p (some i)
  | .u j => p none - image M p j
  | .v j => image M p j
  | .w j => -p none - (p none - image M p j)

private def lift (M : R → C → Bool) (p : Option C → ℝ) : Kernel M :=
  ⟨Sum.elim 0 (liftVars M p), (mem_kernel M _).mpr ⟨fun _ => rfl, by
    funext e
    change (block M *ᵥ liftVars M p) e = 0
    rw [block_equations]
    cases e <;> simp [liftVars, image]⟩⟩

private theorem lift_eq (M : R → C → Bool) (z : Kernel M) :
    lift M (fun
      | none => z.1 (.inr .t)
      | some i => z.1 (.inr (.x i))) = z := by
  obtain ⟨hl, hr⟩ := (mem_kernel M z.1).mp z.2
  have eqn (e : Equation R C) := congrFun hr e
  simp only [block_equations, Function.comp_apply, Pi.zero_apply] at eqn
  have balance := eqn .balance
  apply Subtype.ext
  funext a
  rcases a with e | a
  · exact (hl e).symm
  · cases a with
    | t => rfl
    | s =>
      change -z.1 (.inr .t) = z.1 (.inr .s)
      linarith
    | x i => rfl
    | y i =>
      have hi := eqn (.choice i)
      change z.1 (.inr .t) - z.1 (.inr (.x i)) = z.1 (.inr (.y i))
      linarith
    | u j =>
      have hj := eqn (.cover j)
      change z.1 (.inr .t) - (∑ i, (if M j i then 1 else 0) * z.1 (.inr (.x i))) =
        z.1 (.inr (.u j))
      linarith
    | v j =>
      have hj := eqn (.cover j)
      have hv := eqn (.upper j)
      change (∑ i, (if M j i then 1 else 0) * z.1 (.inr (.x i))) = z.1 (.inr (.v j))
      linarith
    | w j =>
      have hj := eqn (.cover j)
      have hw := eqn (.lower j)
      change -z.1 (.inr .t) -
        (z.1 (.inr .t) - (∑ i, (if M j i then 1 else 0) * z.1 (.inr (.x i)))) =
          z.1 (.inr (.w j))
      linarith

private def parameterization (M : R → C → Bool) : (Option C → ℝ) ≃ₗ[ℝ] Kernel M where
  toFun := lift M
  invFun z
    | none => z.1 (.inr .t)
    | some i => z.1 (.inr (.x i))
  left_inv p := by funext i; cases i <;> rfl
  right_inv := lift_eq M
  map_add' p q := by
    apply Subtype.ext
    funext a
    rcases a with e | a
    · change (0 : ℝ) = 0 + 0
      simp
    · change liftVars M (p + q) a = liftVars M p a + liftVars M q a
      cases a <;> simp [liftVars, image, mul_add, Finset.sum_add_distrib] <;> ring
  map_smul' c p := by
    have himage (j : R) : image M (c • p) j = c * image M p j := by
      unfold image
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    apply Subtype.ext
    funext a
    rcases a with e | a
    · change (0 : ℝ) = c * 0
      simp
    · change liftVars M (c • p) a = c * liftVars M p a
      cases a <;> simp [liftVars, himage, smul_eq_mul] <;> ring

private def time (M : R → C → Bool) : Kernel M →ₗ[ℝ] ℝ :=
  (LinearMap.proj (R := ℝ) (.inr .t)).comp (Kernel M).subtype

@[simp] private theorem time_lift (M : R → C → Bool) (p : Option C → ℝ) :
    time M (parameterization M p) = p none := rfl

private theorem single_lift_ternary (M : R → C → Bool) (i : C) :
    IsTernary (parameterization M (Pi.single (some i) 1)).1 := by
  have hsum (j : R) :
      image M (Pi.single (some i) 1) j = (if M j i then 1 else 0) := by
    unfold image
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk
      simp [Pi.single_eq_of_ne, hk]
    · simp
  intro a
  rcases a with e | a
  · exact Or.inr (Or.inl rfl)
  · change liftVars M (Pi.single (some i) 1) a = -1 ∨
      liftVars M (Pi.single (some i) 1) a = 0 ∨ liftVars M (Pi.single (some i) 1) a = 1
    cases a with
    | t | s => simp [liftVars, Pi.single_eq_of_ne]
    | x k | y k =>
      by_cases hk : k = i
      · subst k
        norm_num [liftVars, Pi.single_eq_of_ne]
      · norm_num [liftVars, Pi.single_eq_of_ne, hk, Ne.symm hk]
    | u j | v j | w j =>
      cases h : M j i <;> norm_num [liftVars, hsum, h, Pi.single_eq_of_ne]

private theorem time_kernel_le_span (M : R → C → Bool) :
    LinearMap.ker (time M) ≤ ternarySpan (graph M |>.adjMatrix ℝ).mulVecLin := by
  intro z hz
  let p := (parameterization M).symm z
  have hp : p none = 0 := by
    rw [← time_lift M p, LinearEquiv.apply_symm_apply]
    exact LinearMap.mem_ker.mp hz
  rw [← (parameterization M).apply_symm_apply z]
  change parameterization M p ∈ _
  have hdecomp : (∑ i : Option C, parameterization M (Pi.single i (p i))) =
      parameterization M p := by
    rw [← map_sum, LinearMap.sum_single_apply]
  rw [← hdecomp]
  apply Submodule.sum_mem
  intro i _
  cases i with
  | none => simp [hp]
  | some i =>
    have hs : Pi.single (some i) (p (some i)) =
        p (some i) • (Pi.single (some i) 1 : Option C → ℝ) := by
      rw [← Pi.single_smul]
      simp
    rw [hs, map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (single_lift_ternary M i))

private theorem exactCover_iff_ternary_time (M : R → C → Bool) :
    HasExactCover M ↔ ∃ z : Kernel M, IsTernary z.1 ∧ time M z ≠ 0 := by
  constructor
  · rintro ⟨x, hx, hcover⟩
    let p : Option C → ℝ := fun i => i.elim 1 x
    have hi (j : R) : image M p j = 1 := hcover j
    refine ⟨parameterization M p, ?_, by simp [p]⟩
    intro a
    rcases a with e | a
    · exact Or.inr (Or.inl rfl)
    · change liftVars M p a = -1 ∨ liftVars M p a = 0 ∨ liftVars M p a = 1
      cases a with
      | t | s => norm_num [liftVars, p]
      | x i | y i =>
        rcases hx i with h | h <;> norm_num [liftVars, p, h]
      | u j | v j | w j => norm_num [liftVars, p, hi]
  · rintro ⟨z, hz, hne⟩
    have ht : time M z = -1 ∨ time M z = 1 := by
      rcases hz (.inr .t) with h | h | h
      · exact Or.inl h
      · exact (hne h).elim
      · exact Or.inr h
    have hnorm : ∃ w : Kernel M, IsTernary w.1 ∧ time M w = 1 := by
      rcases ht with ht | ht
      · refine ⟨-z, ?_, by rw [map_neg, ht]; norm_num⟩
        intro i
        change -z.1 i = -1 ∨ -z.1 i = 0 ∨ -z.1 i = 1
        rcases hz i with h | h | h <;> norm_num [h]
      · exact ⟨z, hz, ht⟩
    obtain ⟨w, hw, ht⟩ := hnorm
    let p := (parameterization M).symm w
    have hp : p none = 1 := by
      rw [← time_lift M p, LinearEquiv.apply_symm_apply]
      exact ht
    have hl : IsTernary (parameterization M p).1 := by simpa [p] using hw
    refine ⟨fun i => p (some i), ?_, ?_⟩
    · intro i
      have hx := hl (.inr (.x i))
      have hy := hl (.inr (.y i))
      change p (some i) = -1 ∨ p (some i) = 0 ∨ p (some i) = 1 at hx
      change p none - p (some i) = -1 ∨ p none - p (some i) = 0 ∨
        p none - p (some i) = 1 at hy
      rcases hx with hx | hx | hx
      · rw [hp, hx] at hy
        norm_num at hy
      · exact Or.inl hx
      · exact Or.inr hx
    · intro j
      have hv := hl (.inr (.v j))
      have hw' := hl (.inr (.w j))
      change image M p j = -1 ∨ image M p j = 0 ∨ image M p j = 1 at hv
      change -p none - (p none - image M p j) = -1 ∨
        -p none - (p none - image M p j) = 0 ∨ -p none - (p none - image M p j) = 1 at hw'
      change image M p j = 1
      rcases hv with hv | hv | hv
      · rw [hp, hv] at hw'
        norm_num at hw'
      · rw [hp, hv] at hw'
        norm_num at hw'
      · exact hv

private theorem span_eq_top_of_cover (M : R → C → Bool) (h : HasExactCover M) :
    ternarySpan (graph M |>.adjMatrix ℝ).mulVecLin = ⊤ := by
  obtain ⟨z, hz, hne⟩ := (exactCover_iff_ternary_time M).mp h
  apply top_unique
  intro w _
  let c := time M w / time M z
  have hk : w - c • z ∈ LinearMap.ker (time M) := by
    rw [LinearMap.mem_ker, map_sub, map_smul, smul_eq_mul, div_mul_cancel₀ _ hne, sub_self]
  have hsub := time_kernel_le_span M hk
  have hdir := Submodule.smul_mem (ternarySpan (graph M |>.adjMatrix ℝ).mulVecLin) c
    (Submodule.subset_span hz)
  simpa using Submodule.add_mem _ hsub hdir

private theorem span_eq_time_kernel_of_no_cover (M : R → C → Bool) (h : ¬ HasExactCover M) :
    ternarySpan (graph M |>.adjMatrix ℝ).mulVecLin = LinearMap.ker (time M) := by
  apply le_antisymm (Submodule.span_le.mpr ?_) (time_kernel_le_span M)
  intro z hz
  change z ∈ LinearMap.ker (time M)
  rw [LinearMap.mem_ker]
  by_contra hne
  exact h ((exactCover_iff_ternary_time M).mpr ⟨z, hz, hne⟩)

private theorem time_surjective (M : R → C → Bool) : Function.Surjective (time M) :=
  fun r => ⟨parameterization M (fun _ => r), rfl⟩

omit [Fintype R] in
/-- All equation and variable vertices lie in one component, with the two vertex
types giving the bipartition. -/
theorem graph_connected_bipartite (M : R → C → Bool) :
    (graph M).Connected ∧
      (graph M).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) := by
  constructor
  · rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨Sum.inl .balance, ?_⟩
    have link (e : Equation R C) (a : Variable R C) (ha : a ∈ support M e) :
        (graph M).Reachable (.inl e) (.inr a) :=
      (show (graph M).Adj (.inl e) (.inr a) from ha).reachable
    have hs := link .balance .s (by simp [support])
    have ht := link .balance .t (by simp [support])
    have he (e : Equation R C) : (graph M).Reachable (.inl .balance) (.inl e) := by
      cases e with
      | balance => exact SimpleGraph.Reachable.rfl
      | choice i => exact hs.trans (link (.choice i) .s (by simp [support])).symm
      | cover j => exact hs.trans (link (.cover j) .s (by simp [support])).symm
      | upper j => exact hs.trans (link (.upper j) .s (by simp [support])).symm
      | lower j => exact ht.trans (link (.lower j) .t (by simp [support])).symm
    rintro (e | a)
    · exact he e
    · cases a with
      | t => exact ht
      | s => exact hs
      | x i => exact (he (.choice i)).trans (link (.choice i) (.x i) (by simp [support]))
      | y i => exact (he (.choice i)).trans (link (.choice i) (.y i) (by simp [support]))
      | u j => exact (he (.cover j)).trans (link (.cover j) (.u j) (by simp [support]))
      | v j => exact (he (.upper j)).trans (link (.upper j) (.v j) (by simp [support]))
      | w j => exact (he (.lower j)).trans (link (.lower j) (.w j) (by simp [support]))
  · constructor
    · rw [Set.disjoint_left]
      rintro _ ⟨e, rfl⟩ ⟨a, ha⟩
      cases ha
    · rintro (e | a) (e' | a') h
      · exact False.elim h
      · exact Or.inl ⟨⟨e, rfl⟩, ⟨a', rfl⟩⟩
      · exact Or.inr ⟨⟨a, rfl⟩, ⟨e', rfl⟩⟩
      · exact False.elim h

/-- The incidence graph has a ternary adjacency-kernel basis exactly for Exact Cover YES inputs. -/
theorem hasTernaryBasis_iff_exactCover (M : R → C → Bool) :
    HasTernaryBasis (graph M |>.adjMatrix ℝ).mulVecLin ↔ HasExactCover M := by
  rw [hasTernaryBasis_iff_span_eq_top,
    and_iff_left (inferInstance : Module.Finite ℝ (Kernel M))]
  refine ⟨fun h => ?_, span_eq_top_of_cover M⟩
  by_contra hn
  have ht := (span_eq_time_kernel_of_no_cover M hn).symm.trans h
  obtain ⟨z, hz⟩ := time_surjective M 1
  have hk : z ∈ LinearMap.ker (time M) := by simp [ht]
  exact one_ne_zero (hz.symm.trans (LinearMap.mem_ker.mp hk))

/-- The defect of the incidence graph is zero in the YES case and one in the NO case. -/
theorem defect_eq (M : R → C → Bool) :
    (HasExactCover M → defect (graph M |>.adjMatrix ℝ).mulVecLin = 0) ∧
      (¬ HasExactCover M → defect (graph M |>.adjMatrix ℝ).mulVecLin = 1) := by
  constructor
  · intro h
    unfold defect
    rw [span_eq_top_of_cover M h, finrank_top, Nat.sub_self]
  · intro h
    have hr := (time M).finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr (time_surjective M), finrank_top, Module.finrank_self] at hr
    unfold defect
    rw [span_eq_time_kernel_of_no_cover M h]
    change Module.finrank ℝ (Kernel M) - Module.finrank ℝ (LinearMap.ker (time M)) = 1
    omega

end D5.S3.Combinatorics.Graph.TernaryKernel.ExactCover
