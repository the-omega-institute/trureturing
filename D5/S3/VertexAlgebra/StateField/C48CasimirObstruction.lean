/- GID: D5/S3/VertexAlgebra/StateField/C48CasimirObstruction
   generality: I
   mirror-B: none(waiver:no-B-plane-mirror-for-source-module)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The weight-twelve Casimir residual obstructs a conformal 12-design. -/

import D5.S3.VertexAlgebra.StateField.C48CasimirTrace
import D5.S3.VertexAlgebra.StateField.C48Character

/-! The grade-three trace obstruction and generation of its weight-twelve state. -/

set_option autoImplicit false

namespace D5.S3.VertexAlgebra.StateField.C48CasimirObstruction

open LatticeActualVertexAlgebra (StateFieldVertexAlgebra)
open GradeThreeTraceReduction (Grading)
open C48LowerPairTrace (LowerGrades)
open C48PrimaryGradeThree (VirasoroRelations primary)
open BorcherdsPermutations (modesOfStateField)
open C48VacuumWard (descendant descendantLevel vacuumWord wardFactor)
open C48CasimirTrace
open LinearMap (BilinForm)
open UpperHalfPlane ModularForm
open scoped BigOperators MatrixGroups

noncomputable section

variable {V P : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup P] [Module ℂ P]
variable {F : StateFieldVertexAlgebra V} {G : Grading F} {ω : V}
variable {form : BilinForm ℂ V} {s : BilinForm ℂ P}
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "μ" => modesOfStateField F.stateField

variable (vir : VirasoroRelations F ω) (grades : LowerGrades G ω form)
    (gradeOne : G.grade 1 = ⊥) (iP : P →ₗ[ℂ] V) (hi : Function.Injective iP)
    (primaryRange : LinearMap.range iP = (primary G ω form).map (G.grade 3).subtype)
    (b : Module.Basis ι ℂ P) (hs : s.Nondegenerate) (dim : Fintype.card ι = 42987519)
    (translate : F.translation = modesOfStateField F.stateField 0 ω)
    (weightThree : ∀ p : P, modesOfStateField F.stateField 1 ω (iP p) = (3 : ℂ) • iP p)
    (pairing : ∀ x y : P, form (iP x) (iP y) = s x y)
    (virAdj : ∀ (r : ℤ) (x y : V), form (modesOfStateField F.stateField (1 - r) ω x) y =
      form x (modesOfStateField F.stateField (r + 1) ω y))
    (adjP : ∀ (p : P) (j : ℤ) (x y : V),
      form (modesOfStateField F.stateField j (iP p) x) y =
      -form x (modesOfStateField F.stateField (2 * 3 - 2 - j) (iP p) y))

local notation "K₁₂" => casimirResidualTwelve F ω b hs iP

variable (finite : ∀ n, 4 ≤ n → n < 12 → FiniteDimensional ℂ (G.grade n))
    (nondegenerate : ∀ n, 4 ≤ n → n < 12 → (form.restrict (G.grade n)).Nondegenerate)

private theorem nondegenerate_orthogonal_sum {α : Type*} [Fintype α]
    (symm : form.IsSymm) (S : α → Submodule ℂ V)
    (nd : ∀ i, (form.restrict (S i)).Nondegenerate)
    (cross : ∀ i j, i ≠ j → S j ≤ form.orthogonal (S i)) :
    (form.restrict (⨆ i, S i)).Nondegenerate := by
  classical
  have trivial (x : ↥(⨆ i, S i)) (hx : ∀ y : ↥(⨆ i, S i), form (y : V) x = 0) :
      x = 0 := by
    obtain ⟨a, ha⟩ := (Submodule.mem_iSup_finset_iff_exists_sum
      (s := Finset.univ) S (x : V)).mp (by simpa using x.property)
    have each (i : α) : a i = 0 := by
      apply (nd i).2
      intro y
      have pair := hx ⟨(y : V), Submodule.mem_iSup_of_mem i y.property⟩
      change form (y : V) (x : V) = 0 at pair
      rw [← ha, map_sum, Finset.sum_eq_single i] at pair
      · exact pair
      · intro j _ hji
        exact (cross i j hji.symm (a j).property) y y.property
      · simp
    apply Subtype.ext
    simpa [each] using ha.symm
  exact ⟨fun x hx => trivial x fun y => (symm.eq (y : V) x).trans (hx y), trivial⟩

private theorem orthogonal_iSup_le {α : Type*}
    (A : α → Submodule ℂ V) (S : Submodule ℂ V)
    (orth : ∀ i, S ≤ form.orthogonal (A i)) :
    S ≤ form.orthogonal (⨆ i, A i) := by
  intro x hx y hy
  exact (iSup_le (fun i => show A i ≤ (form.flip x).ker from fun z hz => orth i hx z hz)) hy

private def highestWeightSpace (G : Grading F) (ω : V) (n : ℕ) : Submodule ℂ V :=
  G.grade n ⊓ ⨅ r : {m : ℤ // 0 < m}, (μ (r.val + 1) ω).ker

private theorem mem_highestWeightSpace {n : ℕ} {x : V} :
    x ∈ highestWeightSpace G ω n ↔
      x ∈ G.grade n ∧ ∀ m > (0 : ℤ), μ (m + 1) ω x = 0 := by
  simp [highestWeightSpace, Submodule.mem_iInf, LinearMap.mem_ker]

set_option maxHeartbeats 2000000 in
-- The grade induction uses the vacuum block and every earlier primary block.
include vir grades gradeOne in
/-- Through grade eleven the complement of the vacuum descendant space is
spanned by descendants of primaries of weights at least three. -/
theorem vacuum_complement_spanned_through_eleven
    (adj : ∀ (r : ℤ) (x y : V), form (μ (1 - r) ω x) y = form x (μ (r + 1) ω y))
    (energy : ∀ (n : ℕ) {x : V}, x ∈ G.grade n → μ 1 ω x = (n : ℂ) • x)
    [∀ n : ℕ, FiniteDimensional ℂ (G.grade n)]
    (gradeND : ∀ n : ℕ, n ≤ 11 → (form.restrict (G.grade n)).Nondegenerate)
    (h : ℕ) (hlo : 3 ≤ h) (hhi : h ≤ 11) {v : V} (hv : v ∈ G.grade h)
    (orthogonal : ∀ w ∈ descendantLevel F ω F.vacuum h, form w v = 0) :
    v ∈ Submodule.span ℂ {x | ∃ (k d : ℕ) (b : V), 3 ≤ k ∧ k + d = h ∧ b ∈ G.grade k ∧
      (∀ m > (0 : ℤ), μ (m + 1) ω b = 0) ∧ x ∈ descendantLevel F ω b d} := by
  classical
  let H (n : ℕ) := highestWeightSpace G ω n
  let W (n : ℕ) := descendantLevel F ω F.vacuum n
  let K (n : ℕ) := {k : Fin n // 3 ≤ k.val}
  let B (n : ℕ) : Option (K n) → Submodule ℂ V
    | none => W n
    | some k => primaryDescendantBlock F ω (H k.val.val) (n - k.val.val)
  let D (n : ℕ) := ⨆ i, B n i
  have hω : ω ∈ G.grade 2 := grades.conformal_span ▸ Submodule.mem_span_singleton_self ω
  have hVac : F.vacuum ∈ G.grade 0 :=
    grades.vacuum_span ▸ Submodule.mem_span_singleton_self F.vacuum
  have vacHighest (m : ℤ) (hm : 0 < m) : μ (m + 1) ω F.vacuum = 0 :=
    F.creativity ω _ (by omega)
  have vacWeight : μ 1 ω F.vacuum = ((0 : ℤ) : ℂ) • F.vacuum := by
    simpa using energy 0 hVac
  have primaryWeight (k : ℕ) (b : H k) : μ 1 ω b = ((k : ℤ) : ℂ) • (b : V) := by
    simpa using energy k (mem_highestWeightSpace.mp b.property).1
  have primaryHighest (k : ℕ) (b : H k) := (mem_highestWeightSpace.mp b.property).2
  have vacND (n : ℕ) (hn : n ≤ 11) : (form.restrict (W n)).Nondegenerate :=
    vacuumLevel_nondegenerate_below_twelve vir grades adj n (by omega) (by omega)
  have blockGrade (n : ℕ) : ∀ i, B n i ≤ G.grade n := by
    intro i
    cases i with
    | none => simpa [B, W] using C48VacuumWard.descendantLevel_le_grade hω hVac n
    | some k =>
      change primaryDescendantBlock F ω (H k.val.val) (n - k.val.val) ≤ _
      apply iSup_le
      intro b
      have hmem := C48VacuumWard.descendantLevel_le_grade hω
        (mem_highestWeightSpace.mp b.property).1 ((n - k.val.val : ℕ) : ℤ)
      rwa [show (k.val.val : ℤ) + ((n - k.val.val : ℕ) : ℤ) = n by
        have := k.val.isLt
        omega] at hmem
  have cross (n : ℕ) (i j : Option (K n)) (hne : i ≠ j) :
      B n j ≤ form.orthogonal (B n i) := by
    cases i with
    | none =>
      cases j with
      | none => exact (hne rfl).elim
      | some j =>
        apply iSup_le
        intro b
        exact descendantLevels_orthogonal vir adj vacHighest (primaryHighest _ b)
          vacWeight (primaryWeight _ b) (by have := j.property; omega) _ _
    | some i =>
      change B n j ≤ form.orthogonal (⨆ a : H i.val.val,
        descendantLevel F ω (a : V) (n - i.val.val : ℕ))
      refine orthogonal_iSup_le (fun (a : H i.val.val) =>
        descendantLevel F ω (a : V) (n - i.val.val : ℕ)) (B n j) ?_
      intro a
      cases j with
      | none =>
        exact descendantLevels_orthogonal vir adj (primaryHighest _ a) vacHighest
          (primaryWeight _ a) vacWeight (by have := i.property; omega) _ _
      | some j =>
        apply iSup_le
        intro b
        have weights : (i.val.val : ℤ) ≠ j.val.val := by
          intro eq
          apply hne
          exact congrArg some (Subtype.ext (Fin.ext (by omega)))
        exact descendantLevels_orthogonal vir adj (primaryHighest _ a) (primaryHighest _ b)
          (primaryWeight _ a) (primaryWeight _ b) weights _ _
  have earlierMode (n k : ℕ) (hk : k < n) :
      D k ⊔ H k ≤ (D n).comap (μ ((k : ℤ) - n + 1) ω) := by
    have neg : (k : ℤ) - n < 0 := by omega
    refine sup_le (iSup_le fun i => ?_) ?_
    · intro u hu
      cases i with
      | none =>
        change u ∈ W k at hu
        have z := C48VacuumWard.negative_mode_mem_descendantLevel neg hu
        rw [show (k : ℤ) - ((k : ℤ) - n) = n by omega] at z
        exact Submodule.mem_iSup_of_mem none z
      | some j =>
        have hj := j.val.isLt
        let j' : K n := ⟨⟨j.val.val, by omega⟩, j.property⟩
        change u ∈ ⨆ b : H j.val.val, descendantLevel F ω (b : V) (k - j.val.val : ℕ) at hu
        refine (iSup_le (fun b => ?_) : (⨆ b : H j.val.val,
          descendantLevel F ω (b : V) (k - j.val.val : ℕ)) ≤
            (D n).comap (μ ((k : ℤ) - n + 1) ω)) hu
        intro y hy
        have z := C48VacuumWard.negative_mode_mem_descendantLevel neg hy
        rw [show ((k - j.val.val : ℕ) : ℤ) - ((k : ℤ) - n) =
          ((n - j.val.val : ℕ) : ℤ) by omega] at z
        exact Submodule.mem_iSup_of_mem (some j') (Submodule.mem_iSup_of_mem b z)
    · intro u hu
      let b : H k := ⟨u, hu⟩
      have hbase : u ∈ descendantLevel F ω u 0 :=
        Submodule.subset_span ⟨[], by simp, by simp, rfl⟩
      have z := C48VacuumWard.negative_mode_mem_descendantLevel neg hbase
      by_cases h3 : 3 ≤ k
      · let k' : K n := ⟨⟨k, hk⟩, h3⟩
        rw [show (0 : ℤ) - ((k : ℤ) - n) = ((n - k : ℕ) : ℤ) by omega] at z
        exact Submodule.mem_iSup_of_mem (some k') (Submodule.mem_iSup_of_mem b z)
      · have low : u ∈ W k := by
          have hgrade := (mem_highestWeightSpace.mp hu).1
          interval_cases k
          · rw [Nat.cast_zero, grades.vacuum_span, Submodule.mem_span_singleton] at hgrade
            obtain ⟨c, rfl⟩ := hgrade
            exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨[], by simp, by simp, rfl⟩)
          · rw [Nat.cast_one, gradeOne, Submodule.mem_bot] at hgrade
            rw [hgrade]
            exact Submodule.zero_mem _
          · rw [show ((2 : ℕ) : ℤ) = 2 by decide, grades.conformal_span,
              Submodule.mem_span_singleton] at hgrade
            obtain ⟨c, rfl⟩ := hgrade
            apply Submodule.smul_mem
            refine Submodule.subset_span ⟨[2], by simp, by simp, ?_⟩
            exact F.creation ω
        have lift := C48VacuumWard.negative_mode_mem_descendantLevel neg low
        rw [show (k : ℤ) - ((k : ℤ) - n) = n by omega] at lift
        exact Submodule.mem_iSup_of_mem none lift
  have split (n : ℕ) (hn : n ≤ 11) :
      G.grade n ≤ D n ⊔ H n ∧ (3 ≤ n → (form.restrict (H n)).Nondegenerate) := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have Dgrade : D n ≤ G.grade n := iSup_le (blockGrade n)
      have fallingOrth : G.grade n ⊓ form.orthogonal (D n) ≤ H n := by
        rintro x ⟨hx, ho⟩
        refine mem_highestWeightSpace.mpr ⟨hx, fun m hm => ?_⟩
        have target := G.virasoroMode_mem hω hx m
        by_cases neg : (n : ℤ) - m < 0
        · rwa [G.negative _ neg, Submodule.mem_bot] at target
        · let k := ((n : ℤ) - m).toNat
          have kCast : (k : ℤ) = (n : ℤ) - m := by dsimp [k]; omega
          have hk : k < n := by omega
          let y : G.grade k := ⟨_, kCast.symm ▸ target⟩
          have hy : y = 0 := (gradeND k (by omega)).2 _ (fun z => by
            change form (z : V) (μ (m + 1) ω x) = 0
            rw [← adj]
            apply ho
            rw [show (1 : ℤ) - m = (k : ℤ) - n + 1 by omega]
            exact earlierMode n k hk ((ih k hk (by omega)).1 z.property))
          exact congrArg Subtype.val hy
      have ndD : (form.restrict (D n)).Nondegenerate := by
        apply nondegenerate_orthogonal_sum grades.symmetric (B n) _ (cross n)
        intro i
        cases i with
        | none => exact vacND n hn
        | some k =>
          have hk := k.val.isLt
          have h3 := k.property
          exact primaryDescendantBlock_nondegenerate vir _ _ h3 (by omega) grades.symmetric
            ((ih k.val.val hk (by omega)).2 h3)
            (fun x hx => primaryHighest _ ⟨x, hx⟩)
            (fun x hx => energy _ (mem_highestWeightSpace.mp hx).1) adj
      have Horth (h3 : 3 ≤ n) : H n ≤ form.orthogonal (D n) := by
        intro x hx
        let b : H n := ⟨x, hx⟩
        have root : x ∈ descendantLevel F ω x 0 :=
          Submodule.subset_span ⟨[], by simp, by simp, rfl⟩
        intro y hy
        refine (iSup_le (fun i => ?_) : D n ≤ (form.flip x).ker) hy
        · intro y hy
          cases i with
          | none =>
            exact descendantLevels_orthogonal vir adj vacHighest (primaryHighest _ b)
              vacWeight (primaryWeight _ b) (by omega) _ _ root y hy
          | some k =>
            exact (iSup_le (fun a : H k.val.val => show descendantLevel F ω (a : V)
                (n - k.val.val : ℕ) ≤ (form.flip x).ker from fun u hu =>
              descendantLevels_orthogonal vir adj (primaryHighest _ a) (primaryHighest _ b)
                (primaryWeight _ a) (primaryWeight _ b) (by have := k.val.isLt; omega)
                _ _ root u hu)) hy
      letI : FiniteDimensional ℂ (D n) :=
        FiniteDimensional.of_injective (Submodule.inclusion Dgrade)
          (Submodule.inclusion_injective Dgrade)
      have decomposes : G.grade n ≤ D n ⊔ H n := by
        intro x hx
        let dual := (form.flip x).comp (D n).subtype
        let a := ((form.restrict (D n)).toDual ndD).symm dual
        have ha (y : D n) : form (a : V) (y : V) = form (y : V) x :=
          DFunLike.congr_fun (((form.restrict (D n)).toDual ndD).apply_symm_apply dual) y
        refine Submodule.mem_sup.mpr ⟨a, a.property, x - a, fallingOrth ⟨?_, ?_⟩, by abel⟩
        · exact (G.grade n).sub_mem hx (Dgrade a.property)
        · intro y hy
          rw [map_sub, grades.symmetric.eq y a, ha ⟨y, hy⟩, sub_self]
      refine ⟨decomposes, fun h3 => ?_⟩
      have trivial (b : H n) (zero : ∀ a : H n, form (a : V) b = 0) : b = 0 := by
        have bG : (b : V) ∈ G.grade n := (mem_highestWeightSpace.mp b.property).1
        have bz : (⟨(b : V), bG⟩ : G.grade n) = 0 := (gradeND n hn).2 _ (fun y => by
          obtain ⟨z, hz, w, hw, hzw⟩ := Submodule.mem_sup.mp (decomposes y.property)
          change form (y : V) (b : V) = 0
          rw [← hzw, map_add, LinearMap.add_apply, Horth h3 b.property z hz,
            zero ⟨w, hw⟩, add_zero])
        exact Subtype.ext (congrArg (fun y : G.grade n => (y : V)) bz)
      exact ⟨fun b hb => trivial b (fun a => (grades.symmetric.eq (a : V) b).trans (hb a)),
        trivial⟩
  let Q := Submodule.span ℂ {x | ∃ (k d : ℕ) (b : V), 3 ≤ k ∧ k + d = h ∧ b ∈ G.grade k ∧
      (∀ m > (0 : ℤ), μ (m + 1) ω b = 0) ∧ x ∈ descendantLevel F ω b d}
  have contain : D h ⊔ H h ≤ W h ⊔ Q := by
    refine sup_le (iSup_le fun i => ?_) ?_
    · cases i with
      | none => exact le_sup_left
      | some k =>
        refine le_trans (iSup_le fun b => ?_) le_sup_right
        intro x hx
        obtain ⟨hb, highest⟩ := mem_highestWeightSpace.mp b.property
        exact Submodule.subset_span ⟨k.val.val, h - k.val.val, b, k.property,
          by have := k.val.isLt; omega, hb, highest, hx⟩
    · intro x hx
      obtain ⟨hgrade, highest⟩ := mem_highestWeightSpace.mp hx
      exact (show Q ≤ W h ⊔ Q from le_sup_right) (Submodule.subset_span
        ⟨h, 0, x, hlo, by simp, hgrade, highest, Submodule.subset_span ⟨[], by simp, by simp, rfl⟩⟩)
  have complement : Q ≤ form.orthogonal (W h) := by
    refine Submodule.span_le.mpr ?_
    rintro x ⟨k, d, b, hk, _, hb, highest, hx⟩
    let a : H k := ⟨b, mem_highestWeightSpace.mpr ⟨hb, highest⟩⟩
    exact descendantLevels_orthogonal vir adj vacHighest highest vacWeight (primaryWeight _ a)
      (by omega) _ _ hx
  obtain ⟨u, hu, w, hw, hsum⟩ := Submodule.mem_sup.mp (contain ((split h hhi).1 hv))
  have hzero : (⟨u, hu⟩ : W h) = 0 := (vacND h hhi).2 _ (fun y => by
    have pair := orthogonal y y.property
    rw [← hsum, map_add, complement hw y y.property, add_zero] at pair
    exact pair)
  rwa [← hsum, show u = 0 from congrArg Subtype.val hzero, zero_add]

#print axioms vacuum_complement_spanned_through_eleven

include vir grades gradeOne translate virAdj in
/-- The ordinary-trace vanishing theorem with finite grade nondegeneracy in
place of a separate spanning hypothesis. -/
theorem vacuum_complement_ordinary_trace_zero_of_nondegenerate_grades
    (energy : ∀ (n : ℕ) {x : V}, x ∈ G.grade n → μ 1 ω x = (n : ℂ) • x)
    [∀ n : ℕ, FiniteDimensional ℂ (G.grade n)]
    (gradeND : ∀ n : ℕ, n ≤ 11 → (form.restrict (G.grade n)).Nondegenerate)
    (modular : ∀ (k : ℕ), 3 ≤ k → k ≤ 11 → ∀ {b : V}, b ∈ G.grade k →
      (∀ m > (0 : ℤ), modesOfStateField F.stateField (m + 1) ω b = 0) →
      ∃ f : ModularForm 𝒮ℒ ((k : ℤ) + 24), qExpansion 1 f = (qExpansion 1 ModularForm.discriminant).divXPowOrder ^ 2 *
        PowerSeries.mk (fun n : ℕ => G.zeroModeTraceAt (n : ℤ) (k : ℤ) b))
    {h : ℕ} (hh : h ≤ 11) {v : V} (hv : v ∈ G.grade h)
    (orthogonal : ∀ w ∈ descendantLevel F ω F.vacuum h, form w v = 0) (n : ℕ) :
    LinearMap.trace ℂ (G.grade n) (G.modeBlock hv n n) = 0 := by
  refine C48Character.vacuum_complement_ordinary_trace_zero grades gradeOne vir
    translate energy modular ?_ hh hv orthogonal n
  intro k klo khi x hx orth
  exact vacuum_complement_spanned_through_eleven vir grades gradeOne virAdj energy gradeND
    k klo khi hx orth

#print axioms vacuum_complement_ordinary_trace_zero_of_nondegenerate_grades

include grades gradeOne in
private theorem casimirResidualTwelve_series_of_primary
    (grade : K₁₂ ∈ G.grade 12)
    (highest : ∀ m > (0 : ℤ), μ (m + 1) ω K₁₂ = 0)
    (coefficient : G.zeroModeTrace 12 K₁₂ = -46764556031250 / 230351)
    (f : ModularForm 𝒮ℒ 36)
    (regularized : qExpansion 1 f = (qExpansion 1 ModularForm.discriminant).divXPowOrder ^ 2 *
      PowerSeries.mk (fun n : ℕ => G.zeroModeTraceAt (n : ℤ) 12 K₁₂)) :
    PowerSeries.mk (fun n : ℕ => G.zeroModeTraceAt (n : ℤ) 12 K₁₂) =
      (-46764556031250 / 230351 : ℂ) •
        (PowerSeries.X ^ 2 * qExpansion 1 ModularForm.discriminant) := by
  have lower := C48Character.primary_ordinary_trace_zero_below_three grade (by decide)
    grades.vacuum_span gradeOne grades.conformal_span highest
  rw [C48Character.ordinary_trace_series_twelve_of_modular f regularized lower, coefficient]

include vir grades gradeOne hi primaryRange dim translate pairing virAdj adjP in
/-- Level-one modularity of the regularized true primary traces through weight
eleven makes the actual weight-twelve Casimir residual a nonzero Virasoro
primary. The full ordinary trace series follows if the residual's own
regularized trace is modular of weight thirty-six. -/
theorem casimirResidualTwelve_primary_of_modularity
    (energy : ∀ (n : ℕ) {x : V}, x ∈ G.grade n → μ 1 ω x = (n : ℂ) • x)
    [∀ n : ℕ, FiniteDimensional ℂ (G.grade n)]
    (gradeND : ∀ n : ℕ, n ≤ 11 → (form.restrict (G.grade n)).Nondegenerate)
    (modular : ∀ (k : ℕ), 3 ≤ k → k ≤ 11 → ∀ {v : V}, v ∈ G.grade k →
      (∀ m > (0 : ℤ), μ (m + 1) ω v = 0) →
      ∃ f : ModularForm 𝒮ℒ ((k : ℤ) + 24),
        qExpansion 1 f = (qExpansion 1 ModularForm.discriminant).divXPowOrder ^ 2 *
          PowerSeries.mk (fun n : ℕ => G.zeroModeTraceAt (n : ℤ) (k : ℤ) v)) :
    K₁₂ ∈ G.grade 12 ∧
    μ 1 ω K₁₂ = (12 : ℂ) • K₁₂ ∧
    (∀ m > (0 : ℤ), μ (m + 1) ω K₁₂ = 0) ∧
    form K₁₂ K₁₂ = 46764556031250 / 230351 ∧
    K₁₂ ≠ 0 ∧
    G.zeroModeTrace 12 K₁₂ = -46764556031250 / 230351 ∧
    (∀ f : ModularForm 𝒮ℒ 36,
      qExpansion 1 f = (qExpansion 1 ModularForm.discriminant).divXPowOrder ^ 2 *
        PowerSeries.mk (fun n : ℕ => G.zeroModeTraceAt (n : ℤ) 12 K₁₂) →
      PowerSeries.mk (fun n : ℕ => G.zeroModeTraceAt (n : ℤ) 12 K₁₂) =
        (-46764556031250 / 230351 : ℂ) •
          (PowerSeries.X ^ 2 * qExpansion 1 ModularForm.discriminant)) := by
  have high (h : ℤ) (h4 : 4 ≤ h) (h12 : h < 12) :
      casimir F h iP b hs ∈ descendantLevel F ω F.vacuum h := by
    let k := h.toNat
    have hk : (k : ℤ) = h := Int.toNat_of_nonneg (by omega)
    have hk11 : k ≤ 11 := by omega
    rw [← hk]
    refine casimir_mem_vacuum_of_trace_vanishing vir grades gradeOne iP hi primaryRange
      (by omega) b hs pairing translate virAdj adjP (gradeND k hk11) ?_
    intro v hv orthogonal
    exact vacuum_complement_ordinary_trace_zero_of_nondegenerate_grades vir grades gradeOne
      translate virAdj energy gradeND modular hk11 hv orthogonal 3
  have weightP (p : P) : μ 1 ω (iP p) = (3 : ℂ) • iP p := by
    obtain ⟨x, _, hx⟩ := Submodule.mem_map.mp (primaryRange ▸ LinearMap.mem_range_self iP p)
    exact energy 3 (hx ▸ x.property)
  obtain ⟨grade, weight, highest, square, nonzero⟩ :=
    casimirResidualTwelve_primary_of_vacuum_casimirs vir grades gradeOne iP hi primaryRange b hs
      dim translate weightP pairing virAdj adjP high
  have coefficient : G.zeroModeTrace 12 K₁₂ = -46764556031250 / 230351 := by
    rw [casimirResidualTwelve_square_eq_neg_trace vir grades gradeOne iP hi primaryRange b hs
      dim translate weightP pairing virAdj adjP highest] at square
    linear_combination -square
  exact ⟨grade, weight, highest, square, nonzero, coefficient,
    casimirResidualTwelve_series_of_primary grades gradeOne iP b hs grade highest coefficient⟩

include vir grades gradeOne hi primaryRange dim translate weightThree pairing virAdj adjP finite
  nondegenerate in
/-- The explicit primary residual has the stated full grade-three zero-mode trace. -/
theorem casimirResidualTwelve_trace_of_trace_design
    (design : GradeThreeConformalTraceDesign G ω 11) :
    G.zeroModeTrace 12 K₁₂ = -46764556031250 / 230351 := by
  obtain ⟨_, _, highest, square, _⟩ := casimirResidualTwelve_primary_of_trace_design vir grades
    gradeOne iP hi primaryRange b hs dim translate weightThree pairing virAdj adjP finite
    nondegenerate design
  rw [casimirResidualTwelve_square_eq_neg_trace vir grades gradeOne iP hi primaryRange b hs dim
    translate weightThree pairing virAdj adjP highest] at square
  linear_combination -square

include vir grades gradeOne hi primaryRange dim translate weightThree pairing virAdj adjP finite
  nondegenerate in
/-- The ordinary one-point series of the weight-twelve Casimir residual, indexed by the
actual grade. The modular form is the regularization by the square of the discriminant. -/
theorem casimirResidualTwelve_ordinary_trace_series
    (design : GradeThreeConformalTraceDesign G ω 11)
    (f : ModularForm 𝒮ℒ 36)
    (regularized : qExpansion 1 f = (qExpansion 1 ModularForm.discriminant).divXPowOrder ^ 2 *
      PowerSeries.mk (fun n : ℕ => G.zeroModeTraceAt (n : ℤ) 12 K₁₂)) :
    ∃ grade : K₁₂ ∈ G.grade 12,
      PowerSeries.mk (fun n : ℕ =>
        LinearMap.trace ℂ (G.grade (n : ℤ)) (G.modeBlock grade (n : ℤ) (n : ℤ))) =
      (-46764556031250 / 230351 : ℂ) •
        (PowerSeries.X ^ 2 * qExpansion 1 ModularForm.discriminant) := by
  obtain ⟨grade, _, highest, _, _⟩ := casimirResidualTwelve_primary_of_trace_design vir grades
    gradeOne iP hi primaryRange b hs dim translate weightThree pairing virAdj adjP finite
    nondegenerate design
  have coefficient := casimirResidualTwelve_trace_of_trace_design vir grades gradeOne iP hi
    primaryRange b hs dim translate weightThree pairing virAdj adjP finite nondegenerate design
  refine ⟨grade, ?_⟩
  simpa only [G.zeroModeTraceAt_eq _ grade] using
    casimirResidualTwelve_series_of_primary grades gradeOne iP b hs grade highest
      coefficient f regularized

include virAdj in
private theorem vacuumLevel_pair_primary {h : ℤ} (hh : 0 < h) {v : V}
    (highest : ∀ m > (0 : ℤ), μ (m + 1) ω v = 0) :
    ∀ w ∈ descendantLevel F ω F.vacuum h, form w v = 0 := by
  change descendantLevel F ω F.vacuum h ≤ LinearMap.ker (form.flip v)
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨rs, hp, hw, rfl⟩
  change form (descendant F ω F.vacuum rs) v = 0
  cases rs with
  | nil => simp at hw; omega
  | cons r rs => rw [descendant, virAdj, highest r (hp r (by simp)), map_zero]

include vir grades gradeOne hi primaryRange dim translate weightThree pairing virAdj adjP finite
  nondegenerate b hs in
/-- A compatible conformal 12-design is impossible. Even without a grade-twelve
nondegeneracy assumption, its projected residual is primary and has zero trace
by the Casimir pairing and vacuum orthogonality. -/
theorem no_gradeThree_conformalTraceDesign_twelve :
    ¬ Nonempty (GradeThreeConformalTraceDesign G ω 12) := by
  rintro ⟨design⟩
  let lower : GradeThreeConformalTraceDesign G ω 11 := {
    projection := design.projection
    map_grade := design.map_grade
    vacuum_image := design.vacuum_image
    fix_vacuum := design.fix_vacuum
    idempotent := design.idempotent
    commute_positive := design.commute_positive
    trace_eq := fun hv h0 ht => design.trace_eq hv h0 (by omega) }
  obtain ⟨grade, _, highest, _, _⟩ := casimirResidualTwelve_primary_of_trace_design vir grades
    gradeOne iP hi primaryRange b hs dim translate weightThree pairing virAdj adjP finite
    nondegenerate lower
  let projected := design.projection K₁₂
  have projectedGrade : projected ∈ G.grade 12 := design.map_grade grade
  have projectedHighest (m : ℤ) (hm : 0 < m) : μ (m + 1) ω projected = 0 := by
    dsimp only [projected]
    rw [design.commute_positive m hm, highest m hm, map_zero]
  have projection := casimirTwelve_vacuumProjection vir grades gradeOne iP primaryRange b hs
    dim translate weightThree pairing virAdj adjP
  rw [← descendantLevel_twelve_eq_word_span vir] at projection
  have residualPair : form K₁₂ projected = 0 := by
    rw [grades.symmetric.eq]
    exact projection.2 _ (design.vacuum_image grade)
  have vacuumPair : form (vacuumProjectionTwelve F ω) projected = 0 :=
    vacuumLevel_pair_primary virAdj (by decide) projectedHighest _ projection.1
  have casimirPair : form (casimir F 12 iP b hs) projected = 0 := by
    rw [show casimir F 12 iP b hs = K₁₂ + vacuumProjectionTwelve F ω by
      rw [casimirResidualTwelve, sub_add_cancel], map_add, LinearMap.add_apply,
      residualPair, vacuumPair, add_zero]
  have tracePair := casimirTwelve_pair_eq_neg_trace vir grades gradeOne iP hi primaryRange b hs
    pairing translate virAdj adjP projectedGrade projectedHighest
  rw [casimirPair, eq_comm, neg_eq_zero, ← G.zeroModeTrace_eq projectedGrade] at tracePair
  have traceIdentity := design.trace_eq grade (by decide) (by decide)
  rw [← G.zeroModeTrace_eq grade, ← G.zeroModeTrace_eq projectedGrade, tracePair,
    casimirResidualTwelve_trace_of_trace_design vir grades gradeOne iP hi primaryRange b hs dim
      translate weightThree pairing virAdj adjP finite nondegenerate lower] at traceIdentity
  norm_num at traceIdentity

include vir grades gradeOne primaryRange dim translate weightThree pairing virAdj adjP in
/-- At weight two the Casimir recovers the conformal vector with a nonzero coefficient. -/
theorem casimirTwo_eq_conformal : casimir F 2 iP b hs = (-42987519 / 8 : ℂ) • ω := by
  have mem := casimir_mem_grade iP primaryRange b hs 2
  rw [grades.conformal_span, Submodule.mem_span_singleton] at mem
  obtain ⟨c, hc⟩ := mem
  have ward := vacuumWord_pair_casimir vir grades gradeOne iP primaryRange b hs translate
    weightThree pairing virAdj adjP [2] (by simp)
  change form (μ (-1) ω F.vacuum) (casimir F 2 iP b hs) = -(Fintype.card ι : ℂ) * 3 at ward
  rw [show μ (-1) ω F.vacuum = ω from F.creation ω, ← hc, map_smul, smul_eq_mul,
    grades.conformal_norm, dim] at ward
  rw [← hc, show c = (-42987519 / 8 : ℂ) by linear_combination ward / 24]

include vir grades gradeOne primaryRange dim translate weightThree pairing virAdj adjP in
/-- Every mode-closed complex subspace containing the grade-three primaries
contains the explicit residual. Both the vacuum and the conformal vector are
recovered from primary Casimirs inside the subspace. -/
theorem casimirResidualTwelve_mem_modeClosed (U : Submodule ℂ V)
    (containsPrimaries : ∀ p : P, iP p ∈ U)
    (closed : ∀ (j : ℤ) {x y : V}, x ∈ U → y ∈ U → μ j x y ∈ U) :
    K₁₂ ∈ U := by
  have casimirMem (n : ℤ) : casimir F n iP b hs ∈ U := by
    unfold casimir
    exact Submodule.sum_mem U fun i _ => closed _ (containsPrimaries _) (containsPrimaries _)
  have vacuumMem : F.vacuum ∈ U := by
    have h := casimirMem 0
    rw [casimir_zero grades iP primaryRange b hs pairing adjP, dim] at h
    norm_num only [Nat.cast_ofNat] at h
    have scaled := U.smul_mem (-(42987519 : ℂ))⁻¹ h
    simpa only [smul_smul, inv_mul_cancel₀ (by norm_num : -(42987519 : ℂ) ≠ 0), one_smul]
      using scaled
  have conformalMem : ω ∈ U := by
    have h := casimirMem 2
    rw [casimirTwo_eq_conformal vir grades gradeOne iP primaryRange b hs dim translate weightThree
      pairing virAdj adjP] at h
    have scaled := U.smul_mem (-42987519 / 8 : ℂ)⁻¹ h
    simpa only [smul_smul, inv_mul_cancel₀ (by norm_num : (-42987519 / 8 : ℂ) ≠ 0), one_smul]
      using scaled
  have wordMem (rs : List ℤ) : vacuumWord F ω rs ∈ U := by
    induction rs with
    | nil => exact vacuumMem
    | cons r rs ih => exact closed (1 - r) conformalMem ih
  unfold casimirResidualTwelve vacuumProjectionTwelve
  exact U.sub_mem (casimirMem 12) (Submodule.sum_mem U fun i _ => U.smul_mem _ (wordMem _))

#print axioms casimirResidualTwelve_primary_of_modularity
#print axioms casimirResidualTwelve_trace_of_trace_design
#print axioms casimirResidualTwelve_ordinary_trace_series
#print axioms no_gradeThree_conformalTraceDesign_twelve
#print axioms casimirTwo_eq_conformal
#print axioms casimirResidualTwelve_mem_modeClosed

run_cmd do
  for name in [``casimirResidualTwelve_primary_of_modularity,
      ``casimirResidualTwelve_trace_of_trace_design, ``casimirResidualTwelve_ordinary_trace_series,
      ``no_gradeThree_conformalTraceDesign_twelve,
      ``casimirTwo_eq_conformal, ``casimirResidualTwelve_mem_modeClosed] do
    let axioms ← Lean.collectAxioms name
    unless axioms.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError "Unexpected axiom closure for {name}: {axioms}"

end

end D5.S3.VertexAlgebra.StateField.C48CasimirObstruction
