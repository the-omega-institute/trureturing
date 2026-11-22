/- GID: D5/S3/VertexAlgebra/Ising/IsingJointGradedGeneration
   generality: I
   mirror-B: D5/B/S3/VertexAlgebra/Ising/IsingJointGradedGeneration
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Finite joint highest-weight generation for commuting graded Ising actions. -/

import D5.S3.VertexAlgebra.Ising.IsingGradedSplitting
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! Finite joint highest-weight generation for commuting graded Ising modes. -/

set_option autoImplicit false

namespace D5.S3.VertexAlgebra.IsingGradedSplitting

open scoped BigOperators InnerProductSpace

/-- The three allowed Ising highest weights. -/
def IsIsingWeight (h : ℂ) : Prop := h = 0 ∨ h = 1 / 2 ∨ h = 1 / 16

theorem IsIsingWeight.of_cubic {h : ℂ} (hh : h * (2 * h - 1) * (16 * h - 1) = 0) :
    IsIsingWeight h := by
  rcases mul_eq_zero.mp hh with hz | hz
  · rcases mul_eq_zero.mp hz with hz | hz
    · exact Or.inl hz
    · exact Or.inr (Or.inl (by linear_combination hz / 2))
  · exact Or.inr (Or.inr (by linear_combination hz / 16))

variable {ι : Type*} {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- A common highest-weight vector for the whole family of axes. -/
def IsJointHighestWeight (L : ι → ℤ → Module.End ℂ V) (x : V) (h : ι → ℂ) : Prop :=
  x ≠ 0 ∧ ∀ p, L p 0 x = h p • x ∧ ∀ n : ℤ, 0 < n → L p n x = 0

/-- The span of all words in strictly negative modes applied to the generators. -/
def negativeModeSpan (L : ι → ℤ → Module.End ℂ V) (S : Set V) : Submodule ℂ V :=
  sInf {U | S ⊆ U ∧ ∀ p (n : ℤ), n < 0 → ∀ x ∈ U, L p n x ∈ U}

theorem subset_negativeModeSpan (L : ι → ℤ → Module.End ℂ V) (S : Set V) :
    S ⊆ negativeModeSpan L S :=
  fun _ hx => Submodule.mem_sInf.mpr fun _ hU => hU.1 hx

theorem negativeModeSpan_closed (L : ι → ℤ → Module.End ℂ V) (S : Set V)
    (p : ι) (n : ℤ) (hn : n < 0) {x : V} (hx : x ∈ negativeModeSpan L S) :
    L p n x ∈ negativeModeSpan L S :=
  Submodule.mem_sInf.mpr fun U hU => hU.2 p n hn x (Submodule.mem_sInf.mp hx U hU)

theorem negativeModeSpan_le (L : ι → ℤ → Module.End ℂ V) {S : Set V} {U : Submodule ℂ V}
    (hS : S ⊆ U) (hU : ∀ p (n : ℤ), n < 0 → ∀ x ∈ U, L p n x ∈ U) :
    negativeModeSpan L S ≤ U :=
  sInf_le ⟨hS, hU⟩

section Projection

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]

private theorem shifted_cubic_eq_zero (T : Module.End ℂ F) (symmetric : T.IsSymmetric)
    (weight : ∀ x h, x ≠ 0 → T x = h • x → IsIsingWeight h) :
    T * (T - (1 / 2 : ℂ) • 1) * (T - (1 / 16 : ℂ) • 1) = 0 := by
  let P : Module.End ℂ F := T * (T - (1 / 2 : ℂ) • 1) * (T - (1 / 16 : ℂ) • 1)
  let K := LinearMap.ker P
  have commuteShift (a : ℂ) : Commute T (T - a • 1) :=
    (Commute.refl T).sub_right ((Commute.one_right T).smul_right a)
  have comm : Commute T P :=
    ((Commute.refl T).mul_right (commuteShift _)).mul_right (commuteShift _)
  have hK (x : F) (hx : x ∈ K) : T x ∈ K := by
    change P (T x) = 0
    rw [show P (T x) = T (P x) from LinearMap.congr_fun comm.eq.symm x,
      show P x = 0 from hx, map_zero]
  have hKperp (x : F) (hx : x ∈ Kᗮ) : T x ∈ Kᗮ := by
    apply (K.mem_orthogonal _).mpr
    intro y hy
    rw [← symmetric]
    exact K.inner_right_of_mem_orthogonal (hK y hy) hx
  change P = 0
  by_contra hP
  have hperp : Kᗮ ≠ ⊥ := by
    intro eq
    have eqTop := K.isCompl_orthogonal.sup_eq_top
    rw [eq, sup_bot_eq] at eqTop
    exact hP (LinearMap.ker_eq_top.mp eqTop)
  let : Nontrivial Kᗮ := Submodule.nontrivial_iff_ne_bot.mpr hperp
  let R : Module.End ℂ Kᗮ := T.restrict hKperp
  obtain ⟨h, hh⟩ := R.exists_eigenvalue
  obtain ⟨x, hx⟩ := hh.exists_hasEigenvector
  have hne : (x : F) ≠ 0 := fun eq => hx.2 (Subtype.ext eq)
  have heig : T (x : F) = h • (x : F) :=
    congrArg (fun y : Kᗮ => (y : F)) hx.apply_eq_smul
  have he (a : ℂ) : (T - a • 1) (x : F) = (h - a) • (x : F) := by
    simp [heig, sub_smul]
  have hPx : P (x : F) = ((h - 1 / 16) * (h - 1 / 2) * h) • (x : F) := by
    simp only [P, Module.End.mul_apply, he, map_smul, heig, smul_smul]
    congr 1
    ring
  have hxK : (x : F) ∈ K := by
    change P (x : F) = 0
    rw [hPx]
    rcases weight _ _ hne heig with rfl | rfl | rfl <;> simp
  exact hne ((inner_self_eq_zero (𝕜 := ℂ)).mp
    (K.inner_right_of_mem_orthogonal hxK x.property))

/-- Polynomial projections onto the three eigenspaces on a finite primitive space. -/
private theorem split_Ising_eigenvectors (T : Module.End ℂ F) (symmetric : T.IsSymmetric)
    (weight : ∀ x h, x ≠ 0 → T x = h • x → IsIsingWeight h) (x : F) :
    ∃ x₀ x₂ x₁₆ : F, x = x₀ + x₂ + x₁₆ ∧
      T x₀ = 0 ∧ T x₂ = (1 / 2 : ℂ) • x₂ ∧ T x₁₆ = (1 / 16 : ℂ) • x₁₆ := by
  let A : Module.End ℂ F := T - (1 / 2 : ℂ) • 1
  let B : Module.End ℂ F := T - (1 / 16 : ℂ) • 1
  have hTA : Commute T A := (Commute.refl T).sub_right ((Commute.one_right T).smul_right (1 / 2 : ℂ))
  have hTB : Commute T B := (Commute.refl T).sub_right ((Commute.one_right T).smul_right (1 / 16 : ℂ))
  have hAB : Commute A B := hTB.sub_left ((Commute.one_left B).smul_left (1 / 2 : ℂ))
  have hzero := shifted_cubic_eq_zero T symmetric weight
  change T * A * B = 0 at hzero
  let x₀ := (32 : ℂ) • (A * B) x
  let x₂ := (32 / 7 : ℂ) • (T * B) x
  let x₁₆ := (-256 / 7 : ℂ) • (T * A) x
  refine ⟨x₀, x₂, x₁₆, ?_, ?_, ?_, ?_⟩
  · simp only [x₀, x₂, x₁₆, A, B, Module.End.mul_apply, LinearMap.sub_apply,
      LinearMap.smul_apply, Module.End.one_apply, map_sub, map_smul, smul_sub, smul_smul]
    module
  · have hz := LinearMap.congr_fun hzero x
    simp only [Module.End.mul_apply, LinearMap.zero_apply] at hz
    simp [x₀, Module.End.mul_apply, hz]
  · have eq : A * (T * B) = 0 := by rw [← mul_assoc, ← hTA.eq, hzero]
    have hz := LinearMap.congr_fun eq x
    change A ((T * B) x) = 0 at hz
    have hx : A x₂ = 0 := by dsimp only [x₂]; rw [map_smul, hz, smul_zero]
    exact sub_eq_zero.mp hx
  · have eq : B * (T * A) = 0 := by
      rw [← mul_assoc, ← hTB.eq, mul_assoc, ← hAB.eq, ← mul_assoc, hzero]
    have hz := LinearMap.congr_fun eq x
    change B ((T * A) x) = 0 at hz
    have hx : B x₁₆ = 0 := by dsimp only [x₁₆]; rw [map_smul, hz, smul_zero]
    exact sub_eq_zero.mp hx

/-- Successively split by each zero mode inside the previous common eigenspaces. -/
private theorem span_joint_eigenvectors [Fintype ι] (T : ι → Module.End ℂ F)
    (symmetric : ∀ p, (T p).IsSymmetric)
    (comm : ∀ p q, Commute (T p) (T q))
    (weight : ∀ p x h, x ≠ 0 → T p x = h • x → IsIsingWeight h) :
    Submodule.span ℂ {x | ∃ h : ι → ℂ, ∀ p, IsIsingWeight (h p) ∧ T p x = h p • x} = ⊤ := by
  classical
  let vectors (s : Finset ι) : Set F :=
    {x | ∃ h : ι → ℂ, ∀ p ∈ s, IsIsingWeight (h p) ∧ T p x = h p • x}
  have spans (s : Finset ι) : Submodule.span ℂ (vectors s) = ⊤ := by
    induction s using Finset.induction_on with
    | empty =>
      apply top_unique
      intro x _
      exact Submodule.subset_span ⟨fun _ => 0, by simp⟩
    | @insert p s hp ih =>
      apply top_unique
      rw [← ih]
      apply Submodule.span_le.mpr
      intro x hx
      obtain ⟨h, hh⟩ := hx
      let U : Submodule ℂ F := ⨅ q : s, (T q.val).eigenspace (h q.val)
      have memU (y : F) : y ∈ U ↔ ∀ q ∈ s, T q y = h q • y := by
        simp [U, Subtype.forall]
      have stable (y : F) (hy : y ∈ U) : T p y ∈ U := by
        apply (memU _).mpr
        intro q hq
        rw [show T q (T p y) = T p (T q y) from LinearMap.congr_fun (comm q p).eq y,
          (memU y).mp hy q hq, map_smul]
      let R := (T p).restrict stable
      have hR : R.IsSymmetric := fun y z => symmetric p (y : F) (z : F)
      have root (y : U) (a : ℂ) (hy : y ≠ 0) (he : R y = a • y) :
          IsIsingWeight a :=
        weight p y a (fun eq => hy (Subtype.ext eq)) (congrArg U.subtype he)
      let xU : U := ⟨x, (memU x).mpr fun q hq => (hh q hq).2⟩
      obtain ⟨z₀, z₂, z₁₆, hz, h₀, h₂, h₁₆⟩ := split_Ising_eigenvectors R hR root xU
      have member (z : U) (a : ℂ) (ha : IsIsingWeight a) (he : R z = a • z) :
          (z : F) ∈ Submodule.span ℂ (vectors (insert p s)) := by
        apply Submodule.subset_span
        refine ⟨Function.update h p a, ?_⟩
        intro q hq
        rcases Finset.mem_insert.mp hq with rfl | hqs
        · rw [Function.update_self]
          exact ⟨ha, congrArg U.subtype he⟩
        · have hne : q ≠ p := fun eq => hp (eq ▸ hqs)
          rw [Function.update_of_ne hne]
          exact ⟨(hh q hqs).1, (memU z).mp z.property q hqs⟩
      have hxsum : x = (z₀ : F) + z₂ + z₁₆ := congrArg U.subtype hz
      rw [hxsum]
      exact Submodule.add_mem _ (Submodule.add_mem _
        (member z₀ 0 (Or.inl rfl) (by simpa using h₀))
        (member z₂ (1 / 2) (Or.inr (Or.inl rfl)) h₂))
        (member z₁₆ (1 / 16) (Or.inr (Or.inr rfl)) h₁₆)
  simpa only [vectors, Finset.mem_univ, forall_const] using spans Finset.univ

end Projection

/-- The conformal sum bounds the total grade of any nonzero joint highest-weight vector. -/
theorem jointHighestWeight_degree_le [Fintype ι]
    (G : ℤ → Submodule ℂ V) (L : ι → ℤ → Module.End ℂ V)
    (conformal : ∀ d (x : V), x ∈ G d → (∑ p, L p 0 x) = (d : ℂ) • x)
    (cubic : ∀ p, HasIsingCubic (L p)) {d : ℤ} {x : V} {h : ι → ℂ}
    (hx : x ∈ G d) (highest : IsJointHighestWeight L x h) :
    2 * d ≤ (Fintype.card ι : ℤ) := by
  classical
  have he := conformal d x hx
  have heig (p : ι) := (highest.2 p).1
  simp only [heig, ← Finset.sum_smul] at he
  have hsum : (∑ p, h p) = (d : ℂ) := by
    apply sub_eq_zero.mp
    exact (smul_eq_zero.mp (by rw [sub_smul, he, sub_self] :
      ((∑ p, h p) - (d : ℂ)) • x = 0)).resolve_right highest.1
  have hreal : (∑ p, (h p).re) = (d : ℝ) := by
    have hr := congrArg Complex.reAddGroupHom hsum
    rw [map_sum] at hr
    change (∑ p, (h p).re) = ((d : ℂ)).re at hr
    simpa only [Complex.intCast_re] using hr
  have hle : (∑ p, (h p).re) ≤ ∑ _ : ι, (1 / 2 : ℝ) := by
    apply Finset.sum_le_sum
    intro p _
    rcases IsIsingWeight.of_cubic (cubic p x (h p) ⟨highest.1, highest.2 p⟩) with
      hz | hz | hz <;> rw [hz] <;> norm_num [Complex.div_re]
  rw [hreal, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hle
  exact_mod_cast (show 2 * (d : ℝ) ≤ (Fintype.card ι : ℝ) by linarith)

section Generation

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [Fintype ι]

/-- Each grade is the sum of its lower-grade descendants and the span of its
joint highest-weight vectors. -/
theorem jointHighestWeight_grade_split
    (G : ℤ → Submodule ℂ E) (L : ι → ℤ → Module.End ℂ E) (d : ℤ)
    [FiniteDimensional ℂ (G d)]
    (shift : ∀ p (n e : ℤ) (x : E), x ∈ G e → L p n x ∈ G (e - n))
    (adjoint : ∀ p (n : ℤ) (x y : E), ⟪L p n x, y⟫_ℂ = ⟪x, L p (-n) y⟫_ℂ)
    (zero_comm : ∀ p q, Commute (L p 0) (L q 0))
    (preserves_kernels : ∀ p (x : E), (∀ q (n : ℤ), 0 < n → L q n x = 0) →
      ∀ q (n : ℤ), 0 < n → L q n (L p 0 x) = 0)
    (cubic : ∀ p, HasIsingCubic (L p)) :
    G d ≤
      (⨆ p, ⨆ n : {n : ℤ // 0 < n}, (G (d - n.val)).map (L p (-n.val))) ⊔
        Submodule.span ℂ {x | x ∈ G d ∧ ∃ h, IsJointHighestWeight L x h ∧
          ∀ p, IsIsingWeight (h p)} := by
  classical
  let U := ⨆ p, ⨆ n : {n : ℤ // 0 < n}, (G (d - n.val)).map (L p (-n.val))
  let K := U.comap (G d).subtype
  let R := Kᗮ
  let S : Submodule ℂ (G d) :=
    ⨅ p, ⨅ n : ℤ, ⨅ _ : 0 < n, (LinearMap.ker (L p n)).comap (G d).subtype
  have memS (x : G d) : x ∈ S ↔ ∀ p (n : ℤ), 0 < n → L p n (x : E) = 0 := by
    simp [S]
  have hRS : R ≤ S := by
    intro x hx
    apply (memS x).mpr
    intro p n hn
    have hdown := shift p n d (x : E) x.property
    have hup : L p (-n) (L p n (x : E)) ∈ G d := by
      simpa only [sub_neg_eq_add, sub_add_cancel] using shift p (-n) (d - n) _ hdown
    let y : G d := ⟨L p (-n) (L p n (x : E)), hup⟩
    have hy : y ∈ K := by
      change (y : E) ∈ U
      have hle : (G (d - n)).map (L p (-n)) ≤ U :=
        le_iSup_of_le p (le_iSup (fun k : {k : ℤ // 0 < k} =>
          (G (d - k.val)).map (L p (-k.val))) ⟨n, hn⟩)
      exact hle ⟨_, hdown, rfl⟩
    apply (inner_self_eq_zero (𝕜 := ℂ)).mp
    rw [adjoint p n]
    exact (K.mem_orthogonal' x).mp hx y hy
  have hgrade (p : ι) (x : E) (hx : x ∈ G d) : L p 0 x ∈ G d := by
    simpa only [sub_zero] using shift p 0 d x hx
  let T₀ (p : ι) : Module.End ℂ (G d) := (L p 0).restrict (hgrade p)
  have hS (p : ι) (x : G d) (hx : x ∈ S) : T₀ p x ∈ S :=
    (memS _).mpr (preserves_kernels p x ((memS x).mp hx))
  let T (p : ι) : Module.End ℂ S := (T₀ p).restrict (hS p)
  have symmetric (p : ι) : LinearMap.IsSymmetric (𝕜 := ℂ) (E := ↥S) (T p) := by
    intro x y
    change ⟪L p 0 (x : E), (y : E)⟫_ℂ = ⟪(x : E), L p 0 (y : E)⟫_ℂ
    simpa only [neg_zero] using adjoint p 0 x y
  have comm (p q : ι) : Commute (T p) (T q) := by
    apply LinearMap.ext
    intro x
    exact Subtype.ext (Subtype.ext (LinearMap.congr_fun (zero_comm p q).eq (x : E)))
  have root (p : ι) (x : S) (h : ℂ) (hne : x ≠ 0) (he : T p x = h • x) :
      IsIsingWeight h :=
    IsIsingWeight.of_cubic (cubic p x h ⟨fun eq => hne (Subtype.ext (Subtype.ext eq)),
      congrArg (fun z : S => (z : E)) he, (memS x.val).mp x.property p⟩)
  let W := Submodule.span ℂ {x | x ∈ G d ∧ ∃ h, IsJointHighestWeight L x h ∧
    ∀ p, IsIsingWeight (h p)}
  let incl : S →ₗ[ℂ] E := (G d).subtype.comp S.subtype
  have hSW (x : S) : incl x ∈ W := by
    suffices ht : (⊤ : Submodule ℂ S) ≤ W.comap incl from ht (Submodule.mem_top)
    rw [← span_joint_eigenvectors (ι := ι) (F := ↥S) T symmetric comm root]
    apply Submodule.span_le.mpr
    rintro y ⟨h, hh⟩
    change incl y ∈ W
    by_cases hy : incl y = 0
    · rw [hy]
      exact W.zero_mem
    · apply Submodule.subset_span
      refine ⟨y.val.property, h, ⟨hy, fun p => ⟨?_, (memS y.val).mp y.property p⟩⟩,
        fun p => (hh p).1⟩
      exact congrArg incl (hh p).2
  intro x hx
  obtain ⟨u, hu, r, hr, hsum⟩ := Submodule.mem_sup.mp (show (⟨x, hx⟩ : G d) ∈ K ⊔ R by
    rw [K.isCompl_orthogonal.sup_eq_top]
    trivial)
  change x ∈ U ⊔ W
  exact Submodule.mem_sup.mpr ⟨(u : E), hu, (r : E), hSW ⟨r, hRS hr⟩,
    congrArg (G d).subtype hsum⟩

/-- Finitely many bounded-degree joint highest-weight vectors generate by
words in strictly negative modes, with no rationality hypothesis. -/
theorem exists_finite_jointHighestWeight_negativeModeSpan
    (G : ℤ → Submodule ℂ E) (L : ι → ℤ → Module.End ℂ E)
    (finite : ∀ d : ℕ, FiniteDimensional ℂ (G (d : ℤ)))
    (negative : ∀ d < 0, G d = ⊥)
    (exhaustive : (⨆ d : ℕ, G (d : ℤ)) = ⊤)
    (shift : ∀ p (n e : ℤ) (x : E), x ∈ G e → L p n x ∈ G (e - n))
    (adjoint : ∀ p (n : ℤ) (x y : E), ⟪L p n x, y⟫_ℂ = ⟪x, L p (-n) y⟫_ℂ)
    (zero_comm : ∀ p q, Commute (L p 0) (L q 0))
    (preserves_kernels : ∀ p (x : E), (∀ q (n : ℤ), 0 < n → L q n x = 0) →
      ∀ q (n : ℤ), 0 < n → L q n (L p 0 x) = 0)
    (cubic : ∀ p, HasIsingCubic (L p))
    (conformal : ∀ d (x : E), x ∈ G d → (∑ p, L p 0 x) = (d : ℂ) • x) :
    ∃ s : Finset E,
      (∀ x ∈ s, ∃ (d : ℕ) (h : ι → ℂ), 2 * d ≤ Fintype.card ι ∧
        x ∈ G (d : ℤ) ∧ IsJointHighestWeight L x h ∧ ∀ p, IsIsingWeight (h p)) ∧
      negativeModeSpan L (s : Set E) = ⊤ := by
  classical
  let S : Set E := {x | ∃ (d : ℕ) (h : ι → ℂ), 2 * d ≤ Fintype.card ι ∧
      x ∈ G (d : ℤ) ∧ IsJointHighestWeight L x h ∧ ∀ p, IsIsingWeight (h p)}
  let U := negativeModeSpan L S
  have cover (d : ℕ) : G (d : ℤ) ≤ U := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      let := finite d
      have below (e : ℤ) (he : e < (d : ℤ)) : G e ≤ U := by
        by_cases hn : e < 0
        · rw [negative e hn]
          exact bot_le
        · rw [← Int.toNat_of_nonneg (le_of_not_gt hn)]
          exact ih e.toNat (by omega)
      apply (jointHighestWeight_grade_split G L (d : ℤ) shift adjoint zero_comm
        preserves_kernels cubic).trans
      apply sup_le
      · refine iSup_le fun p => iSup_le fun n => ?_
        rintro _ ⟨x, hx, rfl⟩
        exact negativeModeSpan_closed L S p (-n.val) (neg_lt_zero.mpr n.property)
          (below _ (sub_lt_self _ n.property) hx)
      · apply Submodule.span_le.mpr
        rintro x ⟨hx, h, hh, hweights⟩
        apply subset_negativeModeSpan L S
        have hd := jointHighestWeight_degree_le G L conformal cubic hx hh
        exact ⟨d, h, by exact_mod_cast hd, hx, hh, hweights⟩
  have hU : U = ⊤ := top_unique (exhaustive ▸ iSup_le cover)
  let bounded (i : Fin (Fintype.card ι + 1)) : Submodule ℂ E := G (i.val : ℤ)
  let (i : Fin (Fintype.card ι + 1)) : FiniteDimensional ℂ (bounded i) := finite i.val
  let : FiniteDimensional ℂ ↥(⨆ i, bounded i) := Submodule.finiteDimensional_iSup _
  have hbounded : Submodule.span ℂ S ≤ ⨆ i, bounded i := by
    apply Submodule.span_le.mpr
    rintro x ⟨d, h, hd, hx, _, _⟩
    exact (le_iSup bounded ⟨d, by omega⟩) hx
  let : FiniteDimensional ℂ (Submodule.span ℂ S) :=
    FiniteDimensional.of_injective (Submodule.inclusion hbounded)
      (Submodule.inclusion_injective hbounded)
  obtain ⟨s, hs, hspan⟩ := (Submodule.fg_span_iff_fg_span_finset_subset (R := ℂ) S).mp
    (Submodule.FG.of_finite (N := Submodule.span ℂ S))
  refine ⟨s, fun x hx => hs hx, top_unique (hU ▸ ?_)⟩
  apply negativeModeSpan_le L
  · intro x hx
    have hle : Submodule.span ℂ (s : Set E) ≤ negativeModeSpan L (s : Set E) :=
      Submodule.span_le.mpr (subset_negativeModeSpan L (s : Set E))
    exact hle (hspan ▸ Submodule.subset_span hx)
  · exact fun p n hn _ hx => negativeModeSpan_closed L _ p n hn hx

end Generation
end D5.S3.VertexAlgebra.IsingGradedSplitting
