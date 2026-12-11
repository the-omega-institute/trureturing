/- GID: D5/S3/Combinatorics/Graph/CayleyGraphs/RazafimahatratraQuestion42
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/CayleyGraphs/RazafimahatratraQuestion42
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Zero is an eigenvalue of the Section 2 PSL₂ Cayley digraph in odd characteristic. -/

/-
result:
  proof_shape: content
  escape_witness: none
  admission_basis: open-problem-resolution (#43332; Proved)
  Direct frozen dependencies: none.
-/

import D5.S3.Combinatorics.Graph.CayleyGraphs.FixedPointKernel
import Mathlib.LinearAlgebra.Projectivization.Action
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.Tactic.Group
import Mathlib.Algebra.Field.ZMod

/-! Zero is an eigenvalue of the Cayley digraph defined in Section 2 of
Razafimahatratra, arXiv:2612.10138v1, answering the first clause of Question 4.2. -/

set_option autoImplicit false

open scoped BigOperators MatrixGroups LinearAlgebra.Projectivization

namespace D5.S3.Combinatorics.Graph.CayleyGraphs.RazafimahatratraQuestion42

open FixedPointKernel

section Families

variable {G : Type*} [Group G]

/-- The three families in the alternative expression of the paper's Section 2. -/
def connection (h : G) : Set (G × G) :=
  {c | ∃ x, IsConj h x ∧
    (c = (x, x⁻¹) ∨ c = (x, x ^ 2) ∨ c = ((x ^ 2)⁻¹, x⁻¹))}

private theorem connection_stable (h g : G) (c : G × G) :
    c ∈ connection h ↔ MulAut.conj (g, g) c ∈ connection h := by
  have move (k : G) (v : G × G) (hv : v ∈ connection h) :
      MulAut.conj (k, k) v ∈ connection h := by
    obtain ⟨x, hx, rfl | rfl | rfl⟩ := hv
    all_goals
      have hc : IsConj h (MulAut.conj k x) :=
        hx.trans (isConj_iff.mpr ⟨k, rfl⟩)
      refine ⟨_, hc, ?_⟩
    · exact Or.inl (Prod.ext rfl (map_inv (MulAut.conj k) x))
    · exact Or.inr (Or.inl (Prod.ext rfl (map_pow (MulAut.conj k) x 2)))
    · exact Or.inr (Or.inr (Prod.ext (by
        change MulAut.conj k ((x ^ 2)⁻¹) = ((MulAut.conj k x) ^ 2)⁻¹
        rw [map_inv, map_pow]) (map_inv (MulAut.conj k) x)))
  refine ⟨move g c, fun hc => ?_⟩
  have hm : MulAut.conj (g⁻¹, g⁻¹) (MulAut.conj (g, g) c) = c := by
    apply Prod.ext
    · change g⁻¹ * (g * c.1 * g⁻¹) * (g⁻¹)⁻¹ = c.1
      group
    · change g⁻¹ * (g * c.2 * g⁻¹) * (g⁻¹)⁻¹ = c.2
      group
  exact hm ▸ move g⁻¹ _ hc

private theorem conjugate_unique_fixed {X : Type*} [MulAction G X] {h x : G}
    (hc : IsConj h x) (hf : ∃! p : X, h • p = p) :
    ∃! p : X, x • p = p := by
  obtain ⟨g, rfl⟩ := isConj_iff.mp hc
  obtain ⟨p, hp, hu⟩ := hf
  refine ⟨g • p, ?_, fun q hq => ?_⟩
  · simp [mul_smul, hp]
  · have hfix : h • (g⁻¹ • q) = g⁻¹ • q := by
      simpa only [mul_smul, inv_smul_smul] using congrArg (g⁻¹ • ·) hq
    simpa using congrArg (g • ·) (hu _ hfix)

end Families

section Field

variable (F : Type*) [Field F]

private abbrev ProjectiveLine := ℙ F (Fin 2 → F)

def upperSL (t : F) : SL(2, F) :=
  Matrix.SpecialLinearGroup.transvection (zero_ne_one : (0 : Fin 2) ≠ 1) t

def upper (t : F) : PSL(2, F) :=
  (QuotientGroup.mk' (Subgroup.center (SL(2, F)))) (upperSL F t)

private theorem upper_add (s t : F) : upper F (s + t) = upper F s * upper F t := by
  unfold upper upperSL
  rw [Matrix.SpecialLinearGroup.transvection_add, map_mul]

private theorem upper_neg (t : F) : upper F (-t) = (upper F t)⁻¹ := by
  unfold upper upperSL
  rw [← Matrix.SpecialLinearGroup.transvection_inv, map_inv]

private noncomputable def axis (i : Fin 2) : ProjectiveLine F :=
  Projectivization.mk F (Pi.single i (1 : F)) (Pi.single_ne_zero_iff.mpr one_ne_zero)

private theorem axes_ne : axis F 0 ≠ axis F 1 := by
  intro h
  obtain ⟨t, ht⟩ := (Projectivization.mk_eq_mk_iff' F _ _ _ _).mp h
  have h0 := congrFun ht (0 : Fin 2)
  simp at h0

private theorem upper_unique_fixed (t : F) (ht : t ≠ 0) :
    ∃! p : ProjectiveLine F, upper F t • p = p := by
  refine ⟨axis F 0, ?_, ?_⟩
  · simp [axis, upper, upperSL, Matrix.ProjectiveSpecialLinearGroup.smul_proj_mk,
      Matrix.SpecialLinearGroup.transvection_smul_single_fst]
  · intro p hp
    induction p using Projectivization.ind with
    | h v hv =>
      rw [upper, QuotientGroup.mk'_apply, Matrix.ProjectiveSpecialLinearGroup.smul_proj_mk,
        Projectivization.smul_mk, Projectivization.mk_eq_mk_iff'] at hp
      obtain ⟨a, ha⟩ := hp
      have action : upperSL F t • v = v + (t * v 1) • Pi.single 0 (1 : F) := by
        simp [upperSL, Matrix.SpecialLinearGroup.smul_def, Matrix.smul_eq_mulVec,
          Matrix.SpecialLinearGroup.transvection_coe, Matrix.add_mulVec,
          Matrix.single_mulVec_eq]
      rw [action] at ha
      have hv1 : v 1 = 0 := by
        by_contra hv1
        have h1 := congrFun ha (1 : Fin 2)
        simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.single_eq_of_ne (one_ne_zero : (1 : Fin 2) ≠ 0),
          mul_zero, add_zero] at h1
        have ha1 : a = 1 := mul_right_cancel₀ hv1 (by simpa using h1)
        have h0 := congrFun ha (0 : Fin 2)
        simp [ha1, ht, hv1] at h0
      apply (Projectivization.mk_eq_mk_iff' F _ _ _ _).2
      refine ⟨v 0, ?_⟩
      funext i
      fin_cases i
      · simp
      · simp [hv1]

private theorem psl_two_pretransitive :
    MulAction.IsMultiplyPretransitive PSL(2, F) (ProjectiveLine F) 2 := by
  apply MulAction.is_two_pretransitive_iff.mpr
  intro a b c d hab hcd
  obtain ⟨g, hga, hgb⟩ :=
    (MulAction.is_two_pretransitive_iff.mp inferInstance :
      ∀ {a b c d : ProjectiveLine F}, a ≠ b → c ≠ d →
        ∃ g : SL(2, F), g • a = c ∧ g • b = d) hab hcd
  exact ⟨(g : PSL(2, F)), hga, hgb⟩

abbrev generators : Set (PSL(2, F) × PSL(2, F)) := connection (upper F 1)

private theorem generator_first_unique_fixed (h2 : (2 : F) ≠ 0) (c : generators F) :
    ∃! p : ProjectiveLine F, c.val.1 • p = p := by
  obtain ⟨x, hx, h | h | h⟩ := c.property
  · rw [h]
    exact conjugate_unique_fixed hx (upper_unique_fixed F 1 one_ne_zero)
  · rw [h]
    exact conjugate_unique_fixed hx (upper_unique_fixed F 1 one_ne_zero)
  · rw [h]
    obtain ⟨g, rfl⟩ := isConj_iff.mp hx
    have hm : ((MulAut.conj g (upper F 1)) ^ 2)⁻¹ =
        MulAut.conj g (upper F (-(2 : F))) := by
      rw [upper_neg, show (2 : F) = 1 + 1 by norm_num, upper_add, ← pow_two,
        map_inv, map_pow]
    change ∃! p : ProjectiveLine F, (((MulAut.conj g (upper F 1)) ^ 2)⁻¹) • p = p
    rw [hm]
    exact conjugate_unique_fixed (isConj_iff.mpr ⟨g, rfl⟩)
      (upper_unique_fixed F _ (neg_ne_zero.mpr h2))

private theorem source_neighbor_kernel [Finite F] (h2 : (2 : F) ≠ 0) :
    ∃ f : PSL(2, F) × PSL(2, F) → ℂ, f ≠ 0 ∧ ∀ u, adjacency (generators F) f u = 0 := by
  let : Fintype (ProjectiveLine F) := Fintype.ofFinite _
  let : Nontrivial (ProjectiveLine F) := ⟨⟨axis F 0, axis F 1, axes_ne F⟩⟩
  let : MulAction.IsMultiplyPretransitive PSL(2, F) (ProjectiveLine F) 2 :=
    psl_two_pretransitive F
  exact cayleyKernel_of_uniqueFixedPoint (generators F) (connection_stable _)
    (generator_first_unique_fixed F h2)


end Field

section MatrixAdjacency

variable {G : Type*} [Group G]

/-- Proposition 2.3 uses an arc u → v precisely when v * u⁻¹ belongs to C. -/
def arc (C : Set (G × G)) (u v : G × G) : Prop := v * u⁻¹ ∈ C

/-- The matrix has rows indexed by sources and columns indexed by targets. -/
noncomputable def adjacencyMatrix (C : Set (G × G)) : Matrix (G × G) (G × G) ℂ :=
  open Classical in fun u v => if arc C u v then 1 else 0

private theorem adjacencyMatrix_mulVec [Fintype (G × G)] (C : Set (G × G))
    (f : G × G → ℂ) (u : G × G) :
    (adjacencyMatrix C).mulVec f u = adjacency C f u := by
  classical
  unfold adjacency
  let := Fintype.ofFinite C
  let step : Equiv.Perm (G × G) := Equiv.mulRight u
  calc
    _ = ∑ v : G × G, if arc C u v then f v else 0 := by
      simp [Matrix.mulVec, dotProduct, adjacencyMatrix, ite_mul]
    _ = ∑ c : G × G, if c ∈ C then f (c * u) else 0 := by
      refine (Fintype.sum_equiv step _ _ ?_).symm
      intro c
      change (if c ∈ C then f (c * u) else 0) =
        (if (c * u) * u⁻¹ ∈ C then f (c * u) else 0)
      simp
    _ = ∑ c ∈ C.toFinset, f (c * u) := by
      have hC : C.toFinset = Finset.univ.filter (· ∈ C) := by
        ext c
        simp
      rw [hC, Finset.sum_filter]
    _ = _ := (Finset.sum_set_coe (f := fun c => f (c * u)) C).symm

end MatrixAdjacency

section Field

variable (F : Type*) [Field F]

/-- For every finite field of odd characteristic, the Section 2 adjacency operator
has a nonzero complex kernel vector. -/
theorem result [Finite F] (hodd : Odd (ringChar F)) :
    letI := Fintype.ofFinite (PSL(2, F) × PSL(2, F))
    ∃ f : PSL(2, F) × PSL(2, F) → ℂ,
      f ≠ 0 ∧ (adjacencyMatrix (generators F)).mulVec f = 0 := by
  let : Fintype (PSL(2, F) × PSL(2, F)) := Fintype.ofFinite _
  have h2 : (2 : F) ≠ 0 := by
    intro h
    have hd : ringChar F ∣ 2 := (ringChar.spec F 2).1 (by exact_mod_cast h)
    rcases (Nat.dvd_prime Nat.prime_two).1 hd with hc | hc
    · exact CharP.ringChar_ne_one hc
    · rw [hc] at hodd
      exact (Nat.not_even_iff_odd.mpr hodd) ⟨1, rfl⟩
  obtain ⟨f, hf, hk⟩ := source_neighbor_kernel F h2
  refine ⟨f, hf, funext fun u => ?_⟩
  exact (adjacencyMatrix_mulVec (generators F) f u).trans (hk u)


private theorem upper_zero : upper F 0 = 1 := by
  simp [upper, upperSL]

private theorem upper_natCast (n : ℕ) : upper F (n : F) = upper F 1 ^ n := by
  induction n with
  | zero => simp [upper_zero]
  | succ n ih => rw [Nat.cast_succ, upper_add, ih, pow_succ]

private example [CharP F 3] :
    generators F = {c | ∃ x, IsConj (upper F 1) x ∧ c = (x, x⁻¹)} := by
  have hh : upper F 1 ^ 3 = 1 := by
    rw [← upper_natCast F, CharP.cast_eq_zero F 3, upper_zero]
  have square_eq_inverse {x : PSL(2, F)} (hx : IsConj (upper F 1) x) :
      x ^ 2 = x⁻¹ := by
    have hx3 : x ^ 3 = 1 := by
      obtain ⟨g, rfl⟩ := isConj_iff.mp hx
      change MulAut.conj g (upper F 1) ^ 3 = 1
      rw [← map_pow, hh, map_one]
    exact (inv_eq_of_mul_eq_one_right
      (show x * x ^ 2 = 1 by rw [← pow_succ']; exact hx3)).symm
  ext c
  constructor
  · rintro ⟨x, hx, h | h | h⟩
    · exact ⟨x, hx, h⟩
    · exact ⟨x, hx, by simpa only [square_eq_inverse hx] using h⟩
    · exact ⟨x, hx, by simpa only [square_eq_inverse hx, inv_inv] using h⟩
  · rintro ⟨x, hx, h⟩
    exact ⟨x, hx, Or.inl h⟩

private example :
    letI := Fintype.ofFinite (PSL(2, ZMod 3) × PSL(2, ZMod 3))
    ∃ f : PSL(2, ZMod 3) × PSL(2, ZMod 3) → ℂ,
      f ≠ 0 ∧ (adjacencyMatrix (generators (ZMod 3))).mulVec f = 0 :=
  result (ZMod 3) (by
    rw [ringChar.eq (ZMod 3) 3]
    exact ⟨1, rfl⟩)


end Field

end D5.S3.Combinatorics.Graph.CayleyGraphs.RazafimahatratraQuestion42
