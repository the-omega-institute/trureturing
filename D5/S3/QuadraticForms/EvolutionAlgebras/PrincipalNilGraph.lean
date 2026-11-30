/- GID: D5/S3/QuadraticForms/EvolutionAlgebras/PrincipalNilGraph
   generality: I
   mirror-B: D5/B/S3/QuadraticForms/EvolutionAlgebras/PrincipalNilGraph
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Principal nilness and bounded principal nilness for arbitrary Hamel bases. -/

import D5.S3.QuadraticForms.EvolutionAlgebras.NilpotencySpectrumRefutation
import Mathlib.Combinatorics.Quiver.Path.Vertices
import Mathlib.Data.List.GetD
import Mathlib.Logic.Function.Iterate

/-! Principal powers and finite directed walks for Hamel evolution algebras. -/

set_option autoImplicit false

namespace D5.S3.QuadraticForms.EvolutionAlgebras.PrincipalNilGraph

open scoped BigOperators Function
open NilpotencySpectrumRefutation (ordinaryPower power_le_filtration)

variable {K V ι : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The natural-basis graph has an arrow precisely at a nonzero square coefficient. -/
def edge (μ : V →ₗ[K] V →ₗ[K] V) (b : Module.Basis ι K V) (i j : ι) : Prop :=
  b.repr (μ (b i) (b i)) j ≠ 0

private abbrev relationQuiver (E : ι → ι → Prop) : Quiver ι :=
  ⟨fun a z => PLift (E a z)⟩

/-- A Mathlib quiver path of length n in the directed graph with arrow relation E. -/
def Walk (E : ι → ι → Prop) (n : ℕ) (a z : ι) : Prop :=
  let := relationQuiver E
  ∃ p : Quiver.Path a z, p.length = n

/-- No finite nonempty directed closed walk (equivalently no directed cycle). -/
def Acyclic (E : ι → ι → Prop) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ a, ¬ Walk E n a a

/-- Principal power with exponent n+1. In particular the first power is x. -/
def principalIter (μ : V →ₗ[K] V →ₗ[K] V) (x : V) (n : ℕ) : V :=
  (fun y => μ y x)^[n] x

private theorem principalIter_succ (μ : V →ₗ[K] V →ₗ[K] V) (x : V) (n : ℕ) :
    principalIter μ x (n + 1) = μ (principalIter μ x n) x :=
  Function.iterate_succ_apply' (fun y => μ y x) n x

private theorem walk_of_sequence {E : ι → ι → Prop} {f : ℕ → ι} {n : ℕ}
    (hf : ∀ k < n, E (f k) (f (k + 1))) : Walk E n (f 0) (f n) := by
  let := relationQuiver E
  induction n with
  | zero => exact ⟨Quiver.Path.nil, rfl⟩
  | succ n ih =>
    obtain ⟨p, hp⟩ := ih (fun k hk => hf k (Nat.lt_succ_of_lt hk))
    exact ⟨p.cons (PLift.up (hf n (Nat.lt_succ_self n))), by simp [hp]⟩

private theorem path_last {E : ι → ι → Prop} {a z : ι} (d : ι) :
    let := relationQuiver E
    ∀ p : Quiver.Path a z, p.vertices.getD p.length d = z := by
  intro q p
  rw [List.getD_eq_getElem _ _ (by simp)]
  simpa only [Quiver.Path.vertices_length, Nat.add_sub_cancel] using
    (List.getLast_eq_getElem p.vertices_ne_nil).symm.trans p.vertices_getLast

private theorem path_edge {E : ι → ι → Prop} {a z : ι} (d : ι) :
    let := relationQuiver E
    ∀ (p : Quiver.Path a z) {k : ℕ}, k < p.length →
      E (p.vertices.getD k d) (p.vertices.getD (k + 1) d) := by
  intro q p k hk
  induction p with
  | nil => simp at hk
  | @cons b c p e ih =>
    simp only [Quiver.Path.length_cons] at hk
    simp only [Quiver.Path.vertices_cons, List.concat_eq_append]
    rw [List.getD_append _ _ _ _ (by simpa using hk)]
    by_cases h : k < p.length
    · rw [List.getD_append _ _ _ _ (by simpa using Nat.succ_lt_succ h)]
      exact ih h
    · have heq : k = p.length := by omega
      subst k
      rw [List.getD_append_right _ _ _ _ (by simp)]
      rw [path_last (E := E) d p]
      simpa using e.down

private theorem walk_sequence {E : ι → ι → Prop} {n : ℕ} {a z : ι} (h : Walk E n a z) :
    ∃ f : ℕ → ι, f 0 = a ∧ f n = z ∧ ∀ k < n, E (f k) (f (k + 1)) := by
  let := relationQuiver E
  obtain ⟨p, rfl⟩ := h
  refine ⟨fun k => p.vertices.getD k a, ?_, path_last (E := E) a p, fun k hk => path_edge a p hk⟩
  change p.vertices.getD 0 a = a
  rw [List.getD_eq_getElem _ _ (by simp)]
  exact p.getElem_vertices_zero

private theorem walk_slice {E : ι → ι → Prop} {f : ℕ → ι} {n : ℕ}
    (hf : ∀ k < n, E (f k) (f (k + 1))) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) :
    Walk E (j - i) (f i) (f j) := by
  have hw := walk_of_sequence (f := fun k => f (i + k)) (n := j - i)
    (fun k hk => by simpa [Nat.add_assoc] using hf (i + k) (by omega))
  simpa [Nat.add_sub_of_le hij] using hw

private theorem walk_join {E : ι → ι → Prop} {n m : ℕ} {a b c : ι}
    (h : Walk E n a b) (h' : Walk E m b c) : Walk E (n + m) a c := by
  let := relationQuiver E
  obtain ⟨p, hp⟩ := h
  obtain ⟨q, hq⟩ := h'
  exact ⟨p.comp q, by rw [Quiver.Path.length_comp, hp, hq]⟩

private theorem walk_one {E : ι → ι → Prop} {a c : ι} (h : E a c) : Walk E 1 a c := by
  let := relationQuiver E
  exact ⟨Quiver.Path.nil.cons (PLift.up h), rfl⟩

private theorem walk_injective {E : ι → ι → Prop} (hA : Acyclic E)
    {f : ℕ → ι} {n : ℕ} (hf : ∀ k < n, E (f k) (f (k + 1)))
    {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) (h : f i = f j) : i = j := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · have hw := walk_slice hf hlt.le hj
    rw [← h] at hw
    exact hA _ (by omega) _ hw
  · have hw := walk_slice hf hlt.le hi
    rw [h] at hw
    exact hA _ (by omega) _ hw

private theorem no_back_edge {E : ι → ι → Prop} (hA : Acyclic E)
    {f : ℕ → ι} {n : ℕ} (hf : ∀ k < n, E (f k) (f (k + 1)))
    {i j : ℕ} (hi : i ≤ n) (hji : j ≤ i) : ¬ E (f i) (f j) := by
  intro h
  exact hA _ (by omega) _ (walk_join (walk_slice hf hji hi) (walk_one h))

variable (μ : V →ₗ[K] V →ₗ[K] V) (b : Module.Basis ι K V)
    (offDiag : ∀ i j, i ≠ j → μ (b i) (b j) = 0)

include offDiag

private theorem mul_basis (y : V) (i : ι) :
    μ y (b i) = b.repr y i • μ (b i) (b i) := by
  classical
  have h : μ.flip (b i) = (b.coord i).smulRight (μ (b i) (b i)) := by
    apply b.ext
    intro j
    by_cases hj : j = i
    · subst j
      simp
    · simp [LinearMap.flip_apply, Module.Basis.coord_apply,
        hj, offDiag j i hj]
  exact DFunLike.congr_fun h y

private theorem coeff_mul (x y : V) (j : ι) :
    b.repr (μ y x) j =
      ∑ i ∈ (b.repr x).support, b.repr y i * b.repr x i *
        b.repr (μ (b i) (b i)) j := by
  classical
  conv_lhs => rw [← b.linearCombination_repr x]
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul,
    Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_basis μ b offDiag]
  simp [mul_comm, mul_assoc]

omit offDiag in
private theorem coeff_sum_basis (S : Finset ι) (j : ι) (hj : j ∈ S) :
    b.repr (∑ i ∈ S, b i) j = 1 := by
  classical
  simp [Finsupp.single_apply, hj, Finset.sum_ite_eq']

private theorem coeff_mul_sum (S : Finset ι) (y : V) (j : ι) :
    b.repr (μ y (∑ i ∈ S, b i)) j =
      ∑ i ∈ S, b.repr y i * b.repr (μ (b i) (b i)) j := by
  classical
  simp only [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_basis μ b offDiag]
  simp

private theorem nonzero_walk (x : V) (n : ℕ) (j : ι)
    (h : b.repr (principalIter μ x n) j ≠ 0) :
    ∃ f : ℕ → ι, f n = j ∧
      (∀ k < n, edge μ b (f k) (f (k + 1))) ∧
      (∀ k < n, f k ∈ (b.repr x).support) := by
  induction n generalizing j with
  | zero =>
    exact ⟨fun _ => j, rfl, by simp, by simp⟩
  | succ n ih =>
    classical
    rw [principalIter_succ, coeff_mul μ b offDiag] at h
    obtain ⟨i, hi, hh⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have hy : b.repr (principalIter μ x n) i ≠ 0 := by
      intro hz
      simp [hz] at hh
    have he : edge μ b i j := by
      intro hz
      simp [hz] at hh
    obtain ⟨f, hfn, hf, hs⟩ := ih i hy
    refine ⟨fun k => if k ≤ n then f k else j, by simp, ?_, ?_⟩
    · intro k hk
      by_cases hkn : k < n
      · simpa [hkn, show k ≤ n by omega] using hf k hkn
      · have : k = n := by omega
        subst k
        simpa [hfn] using he
    · intro k hk
      have hkn : k ≤ n := by omega
      by_cases hlt : k < n
      · simpa [hkn] using hs k hlt
      · have : k = n := by omega
        simpa [this, hfn] using hi

/-- The support of a fixed element is finite. A nonzero principal power gives
a walk with all its source vertices in that support. In an acyclic graph these
vertices are pairwise distinct. -/
private theorem nil_of_acyclic (hA : Acyclic (edge μ b)) (x : V) :
    ∃ n, principalIter μ x n = 0 := by
  classical
  let n := (b.repr x).support.card + 1
  refine ⟨n, ?_⟩
  apply b.repr.injective
  ext j
  by_contra h
  have hn : b.repr (principalIter μ x n) j ≠ 0 := by simpa using h
  obtain ⟨f, _, hf, hs⟩ := nonzero_walk μ b offDiag x n j hn
  let g : Fin n → (b.repr x).support := fun i => ⟨f i, hs i i.isLt⟩
  have hg : Function.Injective g := by
    intro i j hij
    apply Fin.ext
    exact walk_injective hA hf i.isLt.le j.isLt.le (congrArg Subtype.val hij)
  have hcard := Fintype.card_le_of_injective g hg
  simp [n] at hcard

omit offDiag in
private theorem shortest_cycle_chord {E : ι → ι → Prop}
    {n : ℕ} {f : ℕ → ι} (hclosed : f n = f 0)
    (hf : ∀ k < n, E (f k) (f (k + 1)))
    (hmin : ∀ m < n, 0 < m → ∀ a, ¬ Walk E m a a)
    {i j : ℕ} (hi : i < n) (hj : j < n) (he : E (f i) (f j)) :
    j = i + 1 ∨ (j = 0 ∧ i + 1 = n) := by
  by_cases hji : j ≤ i
  · have hw := walk_join (walk_slice hf hji hi.le) (walk_one he)
    have hle : i - j + 1 ≤ n := by omega
    have heq : i - j + 1 = n := by
      by_contra hne
      exact hmin _ (by omega) (by omega) _ hw
    right
    omega
  · have hij : i < j := by omega
    have hw := walk_slice hf hj.le (le_refl n)
    rw [hclosed] at hw
    have hw' := walk_join (walk_join hw (walk_slice hf (Nat.zero_le i) hi.le))
      (walk_one he)
    have heq : n - j + (i - 0) + 1 = n := by
      by_contra hne
      exact hmin _ (by omega) (by omega) _ hw'
    left
    omega

private theorem nonnil_of_cycle (hA : ¬ Acyclic (edge μ b)) :
    ∃ x, ∀ n, principalIter μ x n ≠ 0 := by
  classical
  unfold Acyclic at hA
  push Not at hA
  have hex : ∃ n, 0 < n ∧ ∃ a, Walk (edge μ b) n a a := hA
  let n := Nat.find hex
  obtain ⟨hn, a, hw⟩ := Nat.find_spec hex
  obtain ⟨f, hf0, hfn, hf⟩ := walk_sequence hw
  have hclosed : f n = f 0 := hfn.trans hf0.symm
  have hmin : ∀ m < n, 0 < m → ∀ a, ¬ Walk (edge μ b) m a a := by
    intro m hm hm0 a hw
    exact (Nat.not_lt_of_ge (Nat.find_min' hex ⟨hm0, a, hw⟩)) hm
  let S := (Finset.range n).image f
  let x := ∑ i ∈ S, b i
  have hmS : ∀ j < n, f j ∈ S := by
    intro j hj
    exact Finset.mem_image.mpr ⟨j, Finset.mem_range.mpr hj, rfl⟩
  have hall : ∀ r j, j < n → b.repr (principalIter μ x r) (f j) ≠ 0 := by
    intro r
    induction r with
    | zero =>
      intro j hj
      rw [principalIter, Function.iterate_zero_apply, show x = ∑ i ∈ S, b i by rfl,
        coeff_sum_basis b S _ (hmS j hj)]
      exact one_ne_zero
    | succ r ih =>
      intro j hj
      let p := if j = 0 then n - 1 else j - 1
      have hp : p < n := by
        dsimp [p]
        split <;> omega
      have he : edge μ b (f p) (f j) := by
        by_cases hj0 : j = 0
        · have he' := hf p hp
          have hpn : p + 1 = n := by simp [p, hj0]; omega
          simpa [hpn, hclosed, hj0] using he'
        · have hpn : p + 1 = j := by simp [p, hj0]; omega
          simpa [hpn] using hf p hp
      rw [principalIter_succ, coeff_mul_sum μ b offDiag]
      rw [Finset.sum_eq_single (f p)]
      · exact mul_ne_zero (ih p hp) he
      · intro v hv hvp
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
        have hi' := Finset.mem_range.mp hi
        have hzero : b.repr (μ (b (f i)) (b (f i))) (f j) = 0 := by
          by_contra hne
          have hh := shortest_cycle_chord hclosed hf hmin hi' hj hne
          have hip : i = p := by
            rcases hh with hh | ⟨hh, hh'⟩
            · simp [p, show j ≠ 0 by omega]
              omega
            · simp [p, hh]
              omega
          exact hvp (congrArg f hip)
        simp [hzero]
      · intro h
        exact (h (hmS p hp)).elim
  refine ⟨x, fun r hr => ?_⟩
  exact hall r 0 hn (by simp [hr])

/-- Principal nilness in arbitrary dimension is equivalent to absence of a
finite directed cycle in the natural-basis graph. -/
theorem principal_nil_iff_acyclic :
    (∀ x, ∃ n, principalIter μ x n = 0) ↔ Acyclic (edge μ b) := by
  constructor
  · intro h
    by_contra hA
    obtain ⟨x, hx⟩ := nonnil_of_cycle μ b offDiag hA
    obtain ⟨n, hn⟩ := h x
    exact hx n hn
  · intro hA x
    exact nil_of_acyclic μ b offDiag hA x

private theorem nonzero_of_path {n : ℕ} (hA : Acyclic (edge μ b)) (hn : 0 < n)
    {f : ℕ → ι} (hf : ∀ i < n, edge μ b (f i) (f (i + 1))) :
    ∃ x, b.repr (principalIter μ x n) (f n) ≠ 0 := by
  classical
  let S := (Finset.range n).image f
  let x := ∑ i ∈ S, b i
  have hmS : ∀ i < n, f i ∈ S := by
    intro i hi
    exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩
  have hall : ∀ r ≤ n,
      (∀ j < r, b.repr (principalIter μ x r) (f j) = 0) ∧
      b.repr (principalIter μ x r) (f r) ≠ 0 := by
    intro r
    induction r with
    | zero =>
      intro _
      refine ⟨by simp, ?_⟩
      rw [principalIter, Function.iterate_zero_apply, show x = ∑ i ∈ S, b i by rfl,
        coeff_sum_basis b S _ (hmS 0 hn)]
      exact one_ne_zero
    | succ r ih =>
      intro hr
      obtain ⟨hz, hne⟩ := ih (by omega)
      have hvanish : ∀ i < n, ∀ j ≤ r + 1, i ≠ r →
          b.repr (principalIter μ x r) (f i) *
            b.repr (μ (b (f i)) (b (f i))) (f j) = 0 := by
        intro i hi j hj hir
        by_cases hlt : i < r
        · simp [hz i hlt]
        · have hback := no_back_edge hA hf hi.le (show j ≤ i by omega)
          simp [edge] at hback
          simp [hback]
      constructor
      · intro j hj
        rw [principalIter_succ, coeff_mul_sum μ b offDiag]
        apply Finset.sum_eq_zero
        intro v hv
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
        have hi' := Finset.mem_range.mp hi
        by_cases hir : i = r
        · subst i
          have hback := no_back_edge hA hf (show r ≤ n by omega) (show j ≤ r by omega)
          simp [edge] at hback
          simp [hback]
        · exact hvanish i hi' j (by omega) hir
      · rw [principalIter_succ, coeff_mul_sum μ b offDiag]
        rw [Finset.sum_eq_single (f r)]
        · exact mul_ne_zero hne (hf r (by omega))
        · intro v hv hvp
          obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hv
          exact hvanish i (Finset.mem_range.mp hi) (r + 1) le_rfl
            (fun h => hvp (congrArg f h))
        · intro h
          exact (h (hmS r (by omega))).elim
  exact ⟨x, (hall n le_rfl).2⟩

/-- A common principal exponent n+1 is equivalent to the absence of walks of
length n. A walk of length zero exists exactly when the basis type is inhabited. -/
theorem bounded_principal_iff_no_walk (n : ℕ) :
    (∀ x, principalIter μ x n = 0) ↔ ∀ a z, ¬ Walk (edge μ b) n a z := by
  constructor
  · intro h a z hw
    cases n with
    | zero => exact b.ne_zero a (h (b a))
    | succ n =>
      have hA := (principal_nil_iff_acyclic μ b offDiag).mp (fun x => ⟨n + 1, h x⟩)
      obtain ⟨f, _, _, hf⟩ := walk_sequence hw
      obtain ⟨x, hne⟩ := nonzero_of_path μ b offDiag hA (Nat.succ_pos n) hf
      exact hne (by simp [h x])
  · intro h x
    apply b.repr.injective
    ext j
    by_contra hh
    have hne : b.repr (principalIter μ x n) j ≠ 0 := by simpa using hh
    obtain ⟨f, hfn, hf, _⟩ := nonzero_walk μ b offDiag x n j hne
    exact h (f 0) j (hfn ▸ walk_of_sequence hf)

/-- A common principal exponent N at least two implies vanishing of the
ordinary all-bracketing power of degree 2 ^ (N - 2) + 1, without a dimension bound. -/
theorem ordinaryPower_eq_bot_of_bounded_principal (N : ℕ) (hN : 2 ≤ N)
    (h : ∀ x, principalIter μ x (N - 1) = 0) :
    ordinaryPower μ (2 ^ (N - 2) + 1) = ⊥ := by
  classical
  let := relationQuiver (edge μ b)
  have hwalk := (bounded_principal_iff_no_walk μ b offDiag (N - 1)).mp h
  let T (m : ℕ) : Set ι := {i | ∃ l : ℕ, m ≤ 2^l ∧ ∃ a, Walk (edge μ b) l a i}
  let F (m : ℕ) := Submodule.span K (b '' T m)
  have hfirst : ⊤ ≤ F 1 := by
    intro y _
    have hs := b.mem_span_repr_support y
    apply Submodule.span_mono _ hs
    rintro _ ⟨i, _, rfl⟩
    exact ⟨i, ⟨0, by simp, i, Quiver.Path.nil, rfl⟩, rfl⟩
  have hmul : ∀ r s x y, x ∈ F r → y ∈ F s → μ x y ∈ F (r + s) := by
    intro r s x y hx hy
    apply Submodule.span_induction₂ (p := fun x y _ _ => μ x y ∈ F (r + s)) _ _ _ _ _ _ _ hx hy
    · rintro _ _ ⟨i, hi, rfl⟩ ⟨j, hj, rfl⟩
      by_cases hij : i = j
      · subst j
        obtain ⟨l, hl, a, ha⟩ := hi
        obtain ⟨k, hk, c, hc⟩ := hj
        have hlong : ∃ t, r+s ≤ 2^(t+1) ∧ ∃ u, Walk (edge μ b) t u i := by
          by_cases hlk : l ≤ k
          · refine ⟨k, ?_, c, hc⟩
            have hh := Nat.pow_le_pow_right (show 0 < 2 by decide) hlk
            rw [pow_succ]
            omega
          · refine ⟨l, ?_, a, ha⟩
            have hh := Nat.pow_le_pow_right (show 0 < 2 by decide) (show k ≤ l by omega)
            rw [pow_succ]
            omega
        obtain ⟨t, ht, u, hu⟩ := hlong
        apply (b.mem_span_image).mpr
        intro v hv
        have he : edge μ b i v := Finsupp.mem_support_iff.mp hv
        exact ⟨t+1, ht, u, walk_join hu (walk_one he)⟩
      · rw [offDiag i j hij]
        exact Submodule.zero_mem _
    · intro y _
      simp
    · intro x _
      simp
    · intro x y z _ _ _ hx hy
      simpa [LinearMap.add_apply] using (F (r + s)).add_mem hx hy
    · intro x y z _ _ _ hx hy
      simpa [map_add] using (F (r + s)).add_mem hx hy
    · intro c x y _ _ hx
      simpa [LinearMap.smul_apply] using (F (r + s)).smul_mem c hx
    · intro c x y _ _ hx
      simpa [map_smul] using (F (r + s)).smul_mem c hx
  have hempty : T (2 ^ (N - 2) + 1) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro i hi
    obtain ⟨l, hl, a, ha⟩ := hi
    have hle : l ≤ N-2 := by
      by_contra hh
      have hlarge : N-1 ≤ l := by omega
      obtain ⟨p, hp⟩ := ha
      obtain ⟨w, q, _, _, hq⟩ := p.exists_eq_comp_of_le_length (hp ▸ hlarge)
      exact hwalk a w ⟨q, hq⟩
    have hp := Nat.pow_le_pow_right (show 0 < 2 by decide) hle
    omega
  have hsub := power_le_filtration μ F hfirst hmul (2 ^ (N - 2) + 1)
  have hbot : F (2 ^ (N - 2) + 1) = ⊥ := by simp [F, hempty]
  rw [hbot] at hsub
  exact le_bot_iff.mp hsub

end D5.S3.QuadraticForms.EvolutionAlgebras.PrincipalNilGraph
