/- GID: D5/S3/QuadraticForms/EvolutionAlgebras/CountableEvolutionEnvelope
   generality: G
   mirror-B: D5/B/S3/QuadraticForms/EvolutionAlgebras/CountableEvolutionEnvelope
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Finite-rank left multiplications characterize countably based evolution embeddings. -/

import D5.S3.QuadraticForms.EvolutionAlgebras.DerivationAnnihilatorObstruction
import Mathlib.Basic.Denumerable
import Mathlib.Data.Finsupp.Pointwise
import Mathlib.LinearAlgebra.Basis.Bilinear
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Finsupp.SumProd
import Mathlib.Order.CompactlyGenerated.Basic
import OmegaBuild.Commands

/-! For the algebraic natural-basis interpretation of Costoya, Fernández Ouaridi and
Viruel, Question 2.3, finite rank is necessary in any dimension and sufficient with a
countable Hamel basis. The construction refines common kernels and extends the pair
construction of their Theorem 2.1 to finitely supported coordinates. -/

compile_only_with_mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators
open D5.S3.QuadraticForms.EvolutionAlgebras.DerivationAnnihilatorObstruction
open Annihilator (square)

namespace D5.S3.QuadraticForms.EvolutionAlgebras.CountableEvolutionEnvelope

universe u v w z

variable {K : Type u} [Field K]
variable {A : Type v} [AddCommGroup A] [Module K A]

/-- Left multiplication by x lands in the span of the basis squares at the support of x. -/
private theorem range_le_span_support_squares {V : Type w} [AddCommGroup V] [Module K V]
    {ι : Type z} (b : Module.Basis ι K V)
    (ν : V →ₗ[K] V →ₗ[K] V) (offDiag : ∀ i j, i ≠ j → ν (b i) (b j) = 0)
    (x : V) :
    LinearMap.range (ν x) ≤
      Submodule.span K ((fun i => ν (b i) (b i)) '' ↑(b.repr x).support) := by
  classical
  let S := Submodule.span K ((fun i => ν (b i) (b i)) '' ↑(b.repr x).support)
  rintro _ ⟨y, rfl⟩
  change ν x y ∈ S
  rw [← LinearMap.sum_repr_mul_repr_mul b b (B := ν) x y]
  simp only [Finsupp.sum]
  apply S.sum_mem
  intro i hi
  apply S.sum_mem
  intro j _
  by_cases h : i = j
  · subst j
    exact S.smul_mem _ (S.smul_mem _ (Submodule.subset_span ⟨i, hi, rfl⟩))
  · simp [offDiag i j h]

/-- Multiplication preservation restricts an embedding to an injection between the two
left-multiplication ranges. -/
private theorem finiteDimensional_range_of_injective_mul
    {V : Type w} [AddCommGroup V] [Module K V]
    {μ : A →ₗ[K] A →ₗ[K] A} {ν : V →ₗ[K] V →ₗ[K] V}
    (f : A →ₗ[K] V) (hf : Function.Injective f)
    (hmul : ∀ x y, f (μ x y) = ν (f x) (f y)) (x : A)
    (hfinite : FiniteDimensional K (LinearMap.range (ν (f x)))) :
    FiniteDimensional K (LinearMap.range (μ x)) := by
  let _ := hfinite
  have hmap : ∀ z ∈ LinearMap.range (μ x), f z ∈ LinearMap.range (ν (f x)) := by
    rintro _ ⟨y, rfl⟩
    exact ⟨f y, (hmul x y).symm⟩
  exact Module.Finite.of_injective (f.restrict hmap)
    (fun u v h => Subtype.ext (hf (congrArg Subtype.val h)))

/-- Remark 2.2 for a multiplicative injection into any natural-basis target.
The target and its natural-basis index can lie in arbitrary universes. -/
theorem finiteRank_of_natural_basis_embedding {V : Type w} [AddCommGroup V] [Module K V]
    {J : Type z} (b : Module.Basis J K V)
    {μ : A →ₗ[K] A →ₗ[K] A} {ν : V →ₗ[K] V →ₗ[K] V}
    (hoff : ∀ i j, i ≠ j → ν (b i) (b j) = 0)
    (f : A →ₗ[K] V) (hf : Function.Injective f)
    (hmul : ∀ x y, f (μ x y) = ν (f x) (f y)) (x : A) :
    FiniteDimensional K (μ x).range := by
  let supportedSquares :=
    Submodule.span K ((fun i => ν (b i) (b i)) '' ↑(b.repr (f x)).support)
  have : FiniteDimensional K supportedSquares :=
    Module.Finite.span_of_finite K ((b.repr (f x)).support.finite_toSet.image _)
  have hle := range_le_span_support_squares b ν hoff (f x)
  exact finiteDimensional_range_of_injective_mul f hf hmul x
    (Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle))


/-- A finite-rank map on H has a finite-dimensional complement to its kernel inside H. -/
private theorem finite_kernel_supplement (H : Submodule K A) (L : A →ₗ[K] A)
    (hL : FiniteDimensional K (LinearMap.range L)) :
    ∃ C : Submodule K A, FiniteDimensional K C ∧ C ≤ H ∧
      C ⊔ (H ⊓ LinearMap.ker L) = H := by
  let M := L.domRestrict H
  let := hL
  let : FiniteDimensional K (LinearMap.range M) :=
    Module.Finite.of_injective (Submodule.inclusion (L.range_domRestrict_le_range H))
      (Submodule.inclusion_injective _)
  obtain ⟨Q, hQ⟩ := (LinearMap.ker M).exists_isCompl
  have hQR : Function.Injective (M.domRestrict Q) :=
    LinearMap.injective_domRestrict_iff.mpr hQ.disjoint.symm
  let : FiniteDimensional K Q :=
    Module.Finite.of_injective
      (M.restrict (fun x _ => LinearMap.mem_range_self M x))
      (fun x y h => hQR (congrArg Subtype.val h))
  refine ⟨Q.map H.subtype, inferInstance, ?_, ?_⟩
  · exact Submodule.map_subtype_le _ _
  · have h := congrArg (Submodule.map H.subtype) hQ.symm.sup_eq_top
    simpa [Submodule.map_sup, LinearMap.ker_domRestrict, Submodule.map_comap_subtype, M] using h

/-- Insert one prescribed vector and refine the kernel while adding a disjoint finite block. -/
private theorem finite_extension (U H : Submodule K A)
    (hUH : U ⊔ H = ⊤) (L : A →ₗ[K] A) (hL : FiniteDimensional K (LinearMap.range L))
    (b : A) :
    ∃ D : Submodule K A, FiniteDimensional K D ∧ D ≤ H ∧ Disjoint U D ∧
      b ∈ U ⊔ D ∧ (U ⊔ D) ⊔ (H ⊓ LinearMap.ker L) = ⊤ := by
  obtain ⟨C, hCf, hCH, hC⟩ := finite_kernel_supplement H L hL
  have hb : b ∈ U ⊔ H := hUH ▸ Submodule.mem_top
  obtain ⟨a, ha, r, hr, rfl⟩ := Submodule.mem_sup.mp hb
  let R := C ⊔ K ∙ r
  have hRH : R ≤ H := sup_le hCH ((Submodule.span_singleton_le_iff_mem r H).mpr hr)
  let := hCf
  have : FiniteDimensional K R := by
    dsimp [R]
    infer_instance
  obtain ⟨Q, hQ⟩ := (U.comap R.subtype).exists_isCompl
  let D := Q.map R.subtype
  have hDR : D ≤ R := Submodule.map_subtype_le _ _
  have hd : Disjoint (R ⊓ U) D := by
    rw [← Submodule.map_comap_subtype]
    exact Submodule.disjoint_map R.subtype_injective hQ.disjoint
  have hsum : (R ⊓ U) ⊔ D = R := by
    have h := congrArg (Submodule.map R.subtype) hQ.sup_eq_top
    simpa [D, Submodule.map_sup, Submodule.map_comap_subtype] using h
  have heq : U ⊔ D = U ⊔ R := by
    apply le_antisymm (sup_le_sup_left hDR _)
    apply sup_le le_sup_left
    rw [← hsum]
    exact sup_le (inf_le_right.trans le_sup_left) le_sup_right
  refine ⟨D, inferInstance, hDR.trans hRH, ?_, ?_, ?_⟩
  · rw [disjoint_iff] at hd ⊢
    calc
      U ⊓ D = (R ⊓ U) ⊓ D := by
        rw [inf_comm R U, inf_assoc, inf_of_le_right hDR]
      _ = ⊥ := hd
  · rw [heq]
    exact Submodule.mem_sup.mpr
      ⟨a, ha, r, (show K ∙ r ≤ R from le_sup_right) (Submodule.mem_span_singleton_self r), rfl⟩
  · rw [heq, sup_assoc]
    apply top_unique
    calc
      ⊤ = U ⊔ H := hUH.symm
      _ = U ⊔ (C ⊔ (H ⊓ L.ker)) := congrArg (U ⊔ ·) hC.symm
      _ ≤ U ⊔ (R ⊔ (H ⊓ L.ker)) :=
        sup_le_sup_left (sup_le_sup_right (show C ≤ R from le_sup_left) _) _

/-- The successive common kernels of the first left multiplications. -/
private def commonKernel (μ : A →ₗ[K] A →ₗ[K] A) (b : ℕ → A) : ℕ → Submodule K A
  | 0 => ⊤
  | n + 1 => commonKernel μ b n ⊓ (μ (b n)).ker

private theorem commonKernel_le_ker (μ : A →ₗ[K] A →ₗ[K] A) (b : ℕ → A)
    {i n : ℕ} (h : i < n) : commonKernel μ b n ≤ (μ (b i)).ker := by
  induction n with
  | zero => omega
  | succ n ih =>
    change commonKernel μ b n ⊓ (μ (b n)).ker ≤ _
    rcases Nat.lt_succ_iff_lt_or_eq.mp h with hlt | rfl
    · exact inf_le_left.trans (ih hlt)
    · exact inf_le_right

private theorem exists_blocks
    (μ : A →ₗ[K] A →ₗ[K] A) (b : ℕ → A)
    (hrank : ∀ x, FiniteDimensional K (μ x).range) :
    ∃ U D : ℕ → Submodule K A,
      U 0 = ⊥ ∧ (∀ n, U (n + 1) = U n ⊔ D n) ∧
      (∀ n, FiniteDimensional K (U n)) ∧ (∀ n, FiniteDimensional K (D n)) ∧
      (∀ n, Disjoint (U n) (D n)) ∧ (∀ n, b n ∈ U (n + 1)) ∧
      (∀ n, D n ≤ commonKernel μ b n) ∧
      (∀ n, U n ⊔ commonKernel μ b n = ⊤) := by
  classical
  have extend (n : ℕ) (S : Submodule K A) (hS : S ⊔ commonKernel μ b n = ⊤) :=
    finite_extension S (commonKernel μ b n) hS (μ (b n)) (hrank _) (b n)
  choose next hfinite hle hdisj hmem hcover using extend
  let stage : (n : ℕ) → {S : Submodule K A // S ⊔ commonKernel μ b n = ⊤} :=
    Nat.rec ⟨⊥, by simp [commonKernel]⟩
      (fun n S => ⟨S.val ⊔ next n S.val S.property, hcover n S.val S.property⟩)
  let U := fun n => (stage n).val
  let D := fun n => next n (U n) (stage n).property
  refine ⟨U, D, rfl, fun _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    induction n with
    | zero =>
      change FiniteDimensional K (⊥ : Submodule K A)
      infer_instance
    | succ n ih =>
      change FiniteDimensional K (U n ⊔ D n : Submodule K A)
      have : FiniteDimensional K (D n) := hfinite n (U n) (stage n).property
      infer_instance
  · exact fun n => hfinite n (U n) (stage n).property
  · exact fun n => hdisj n (U n) (stage n).property
  · exact fun n => hmem n (U n) (stage n).property
  · exact fun n => hle n (U n) (stage n).property
  · exact fun n => (stage n).property

private theorem blocks_independent {U D : ℕ → Submodule K A}
    (hzero : U 0 = ⊥) (hsucc : ∀ n, U (n + 1) = U n ⊔ D n)
    (hdisj : ∀ n, Disjoint (U n) (D n)) : iSupIndep D := by
  have h (n : ℕ) : (Finset.range n).sup D = U n ∧ (Finset.range n).SupIndep D := by
    induction n with
    | zero => simp [hzero]
    | succ n ih =>
      rw [Finset.range_add_one, Finset.sup_insert, ih.1, hsucc, sup_comm (D n)]
      exact ⟨rfl, ih.2.insert (ih.1 ▸ (hdisj n).symm : Disjoint (D n) ((Finset.range n).sup D))⟩
  rw [iSupIndep_iff_supIndep]
  intro s
  exact (h (s.sup id + 1)).2.subset
    (fun i hi => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)))

/-- A countable spanning sequence and finite-rank left multiplications give
a countable basis with finite support in every left multiplication row. -/
private theorem row_finite_basis_of_spanning_sequence (μ : A →ₗ[K] A →ₗ[K] A)
    (b : ℕ → A) (hb : Submodule.span K (Set.range b) = ⊤)
    (hrank : ∀ x, FiniteDimensional K (μ x).range) :
    ∃ (ι : Type) (_ : Countable ι) (e : Module.Basis ι K A),
      ∀ x : A, {j | μ x (e j) ≠ 0}.Finite := by
  classical
  obtain ⟨U, D, hzero, hsucc, _, hfin, hdisj, hmem, hker, _⟩ := exists_blocks μ b hrank
  let c (n : ℕ) : Module.Basis (Fin (Module.finrank K (D n))) K (D n) :=
    letI := hfin n
    Module.finBasis K (D n)
  let ι := Σ n : ℕ, Fin (Module.finrank K (D n))
  let v : ι → A := fun j => (D j.1).subtype (c j.1 j.2)
  have hspan (n : ℕ) :
      Submodule.span K (Set.range (fun j => (D n).subtype (c n j))) = D n := by
    change Submodule.span K (Set.range ((D n).subtype ∘ c n)) = D n
    rw [Set.range_comp, ← Submodule.map_span, (c n).span_eq, Submodule.map_top,
      Submodule.range_subtype]
  have hi : LinearIndependent K v := by
    apply linearIndependent_iUnion_finite
      (fun n => (c n).linearIndependent.map' _ (Submodule.ker_subtype (D n)))
    intro i t _ hit
    change Disjoint (Submodule.span K (Set.range (fun j => (D i).subtype (c i j))))
      (⨆ n ∈ t, Submodule.span K (Set.range (fun j => (D n).subtype (c n j))))
    simp only [hspan]
    exact (blocks_independent hzero hsucc hdisj).disjoint_biSup hit
  have hu (n : ℕ) : U n ≤ ⨆ i, D i := by
    induction n with
    | zero => simp [hzero]
    | succ n ih =>
      rw [hsucc]
      exact sup_le ih (le_iSup D n)
  have hs : Submodule.span K (Set.range v) = ⊤ := by
    change Submodule.span K (Set.range (fun j : ι => (D j.1).subtype (c j.1 j.2))) = ⊤
    rw [Set.range_sigma_eq_iUnion_range, Submodule.span_iUnion]
    simp only [hspan]
    apply top_unique
    rw [← hb, Submodule.span_le]
    rintro _ ⟨n, rfl⟩
    exact hu (n + 1) (hmem n)
  let e := Module.Basis.mk hi (ge_of_eq hs)
  refine ⟨ι, inferInstance, e, ?_⟩
  have he : (e : ι → A) = v := Module.Basis.coe_mk _ _
  have hbrow (i : ℕ) : {j : ι | μ (b i) (e j) ≠ 0}.Finite := by
    have hbound : {j : ι | j.1 < i + 1}.Finite := by
      let liftIndex : (Σ n : Fin (i + 1), Fin (Module.finrank K (D n))) → ι :=
        fun j => ⟨j.1, j.2⟩
      apply (Set.finite_range liftIndex).subset
      rintro ⟨n, j⟩ hn
      exact ⟨⟨⟨n, hn⟩, j⟩, rfl⟩
    apply hbound.subset
    intro j hj
    change j.1 < i + 1
    by_contra! h
    exact hj (show μ (b i) (e j) = 0 from
      (commonKernel_le_ker μ b (Nat.lt_of_succ_le h))
        (hker j.1 (by rw [he]; exact (c j.1 j.2).property)))
  intro x
  have hx : x ∈ Submodule.span K (Set.range b) := hb ▸ Submodule.mem_top
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨n, rfl⟩ := hy
    exact hbrow n
  | zero => simp
  | add x y _ _ hx hy =>
    apply (hx.union hy).subset
    intro j hj
    change μ x (e j) ≠ 0 ∨ μ y (e j) ≠ 0
    by_contra! h
    exact hj (by simp [h.1, h.2])
  | smul a x _ hx =>
    apply hx.subset
    intro j hj
    change μ x (e j) ≠ 0
    change μ (a • x) (e j) ≠ 0 at hj
    contrapose! hj
    simp [hj]

/-- Enumerate a countable basis with zero padding, including the empty basis. -/
private theorem spanning_sequence_of_countable_basis {ι : Type w} [Countable ι]
    (b : Module.Basis ι K A) :
    ∃ a : ℕ → A, Submodule.span K (Set.range a) = ⊤ := by
  obtain ⟨s, hs⟩ := exists_surjective_nat (Option ι)
  let a : ℕ → A := fun n => (s n).elim 0 b
  refine ⟨a, top_unique ?_⟩
  rw [← b.span_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  obtain ⟨n, hn⟩ := hs (some i)
  exact Submodule.subset_span ⟨n, by simp [a, hn]⟩

section Coordinates

variable {ι : Type} [LinearOrder ι]

/-- Each nonzero mixed product has one coordinate, with the smaller index first. -/
private def MixedPair (e : Module.Basis ι K A) (μ : A →ₗ[K] A →ₗ[K] A) :=
  {p : ι × ι // p.1 < p.2 ∧ μ (e p.1) (e p.2) ≠ 0}

private theorem finite_incident {e : Module.Basis ι K A} {μ : A →ₗ[K] A →ₗ[K] A}
    (comm : ∀ x y, μ x y = μ y x)
    (hrow : ∀ i, {j | μ (e i) (e j) ≠ 0}.Finite) (i : ι) :
    {p : MixedPair e μ | i = p.val.1 ∨ i = p.val.2}.Finite := by
  have h₁ : {p : MixedPair e μ | i = p.val.1}.Finite := by
    refine (hrow i).of_injOn (f := fun p : MixedPair e μ => p.val.2) ?_ ?_
    · intro p hp
      change i = p.val.1 at hp
      change μ (e i) (e p.val.2) ≠ 0
      simpa only [hp] using p.property.2
    · intro p hp q hq h
      exact Subtype.ext (Prod.ext (hp.symm.trans hq) h)
  have h₂ : {p : MixedPair e μ | i = p.val.2}.Finite := by
    refine (hrow i).of_injOn (f := fun p : MixedPair e μ => p.val.1) ?_ ?_
    · intro p hp
      change i = p.val.2 at hp
      change μ (e i) (e p.val.1) ≠ 0
      simpa only [hp, comm (e p.val.2) (e p.val.1)] using p.property.2
    · intro p hp q hq h
      exact Subtype.ext (Prod.ext h (hp.symm.trans hq))
  exact h₁.union h₂

private theorem shared_pair {e : Module.Basis ι K A} {μ : A →ₗ[K] A →ₗ[K] A}
    {i j : ι} (hij : i < j) (p : MixedPair e μ) :
    (i = p.val.1 ∨ i = p.val.2) ∧ (j = p.val.1 ∨ j = p.val.2) ↔ p.val = (i, j) := by
  constructor
  · rintro ⟨hi | hi, hj | hj⟩
    · exact (hij.ne (hi.trans hj.symm)).elim
    · exact Prod.ext hi.symm hj.symm
    · exact (hij.not_gt (hj.trans_lt (p.property.1.trans_eq hi.symm))).elim
    · exact (hij.ne (hi.trans hj.symm)).elim
  · rintro h
    rw [h]
    simp

set_option maxHeartbeats 600000 in
/-- A row-finite ordered basis yields a full envelope on its diagonal and mixed pair slots. -/
private theorem full_envelope_of_row_finite_basis
    (e : Module.Basis ι K A) (μ : A →ₗ[K] A →ₗ[K] A)
    (comm : ∀ x y, μ x y = μ y x)
    (hrow : ∀ i, {j | μ (e i) (e j) ≠ 0}.Finite) :
    ∃ ν : (ι ⊕ MixedPair e μ →₀ K) →ₗ[K] (ι ⊕ MixedPair e μ →₀ K) →ₗ[K]
        (ι ⊕ MixedPair e μ →₀ K),
      ∃ f : A →ₗ[K] (ι ⊕ MixedPair e μ →₀ K),
      IsEvolutionAlgebra ν ∧ Function.Injective f ∧
        (∀ x y, f (μ x y) = ν (f x) (f y)) ∧ square ν = (square μ).map f ∧
        ∀ i j : ι ⊕ MixedPair e μ, i ≠ j →
          ν (Finsupp.single i 1) (Finsupp.single j 1) = 0 := by
  classical
  let P := MixedPair e μ
  let S := ι ⊕ P
  let E := S →₀ K
  let incidence (i : ι) : P →₀ K :=
    Finsupp.ofSupportFinite (fun p => if i = p.val.1 ∨ i = p.val.2 then 1 else 0) (by
      apply (finite_incident comm hrow i).subset
      intro p hp
      change (if i = p.val.1 ∨ i = p.val.2 then (1 : K) else 0) ≠ 0 at hp
      by_contra h
      exact hp (ite_eq_right h))
  have incidence_apply (i : ι) (p : P) :
      incidence i p = if i = p.val.1 ∨ i = p.val.2 then 1 else 0 := rfl
  let slots : E ≃ₗ[K] (ι →₀ K) × (P →₀ K) := Finsupp.sumFinsuppLEquivProdFinsupp K
  let z (i : ι) : E := slots.symm (Finsupp.single i 1, incidence i)
  have z_diag (i j : ι) : z i (Sum.inl j) = Finsupp.single i (1 : K) j := rfl
  have z_pair (i : ι) (p : P) :
      z i (Sum.inr p) = if i = p.val.1 ∨ i = p.val.2 then 1 else 0 := incidence_apply i p
  let f : A →ₗ[K] E := e.constr K z
  have hf_basis (i : ι) : f (e i) = z i := e.constr_basis K z i
  let diag : E →ₗ[K] (ι →₀ K) := (LinearMap.fst K _ _).comp slots.toLinearMap
  have hf_left : diag.comp f = e.repr.toLinearMap := by
    apply e.ext
    intro i
    change diag (f (e i)) = e.repr (e i)
    rw [hf_basis, e.repr_self]
    change (slots (slots.symm (Finsupp.single i 1, incidence i))).1 = _
    rw [slots.apply_symm_apply]
  have hf : Function.Injective f := by
    intro x y h
    apply e.repr.injective
    change e.repr.toLinearMap x = e.repr.toLinearMap y
    rw [← hf_left]
    exact congrArg diag h
  let value (x y : A) : square μ := ⟨μ x y, Submodule.subset_span ⟨x, y, rfl⟩⟩
  let pairDecode : (P →₀ K) →ₗ[K] square μ :=
    Finsupp.linearCombination K (fun p => value (e p.val.1) (e p.val.2))
  let diagDecode : (ι →₀ K) →ₗ[K] square μ :=
    Finsupp.linearCombination K (fun i => value (e i) (e i) - pairDecode (incidence i))
  let decode : E →ₗ[K] square μ :=
    (diagDecode.coprod pairDecode).comp slots.toLinearMap
  let pointwise : E →ₗ[K] E →ₗ[K] E := by
    refine LinearMap.mk₂ K (· * ·) add_mul ?_ mul_add ?_
    · intro a x y
      ext k
      change (a * x k) * y k = a * (x k * y k)
      exact mul_assoc _ _ _
    · intro a x y
      ext k
      change x k * (a * y k) = a * (x k * y k)
      exact mul_left_comm _ _ _
  let ν : E →ₗ[K] E →ₗ[K] E :=
    pointwise.compr₂ (f.comp ((square μ).subtype.comp decode))
  have ν_apply (x y : E) : ν x y = f (decode (x * y)).val := rfl
  have ν_comm (x y : E) : ν x y = ν y x := by simp only [ν_apply, mul_comm x y]
  have hoff (i j : S) (hij : i ≠ j) :
      ν (Finsupp.single i 1) (Finsupp.single j 1) = 0 := by
    rw [ν_apply]
    have hzero : (Finsupp.single i 1 : E) * Finsupp.single j 1 = 0 := by
      ext k
      by_cases hki : k = i
      · subst k
        simp [hij]
      · simp [Finsupp.single_apply, hki]
    rw [hzero]
    simp
  have mul_diag (i : ι) : z i * z i = z i := by
    ext (j | p)
    · change z i (.inl j) * z i (.inl j) = z i (.inl j)
      rw [z_diag]
      by_cases h : i = j <;> simp [h]
    · change z i (.inr p) * z i (.inr p) = z i (.inr p)
      rw [z_pair]
      split_ifs <;> simp
  have decode_diag (i : ι) : decode (z i) = value (e i) (e i) := by
    change (diagDecode.coprod pairDecode) (slots (slots.symm _)) = _
    rw [slots.apply_symm_apply, LinearMap.coprod_apply]
    change diagDecode (Finsupp.single i 1) + pairDecode (incidence i) = _
    simp [diagDecode, Finsupp.linearCombination_single]
  have decode_pair (p : P) :
      decode (Finsupp.single (Sum.inr p) 1) = value (e p.val.1) (e p.val.2) := by
    have hz : Finsupp.single (Sum.inr p) (1 : K) = slots.symm (0, Finsupp.single p 1) :=
      (Finsupp.sumElim_zero_single p 1).symm
    rw [hz]
    change (diagDecode.coprod pairDecode) (slots (slots.symm _)) = _
    rw [slots.apply_symm_apply, LinearMap.coprod_apply]
    simp [pairDecode, Finsupp.linearCombination_single]
  have mul_lt (i j : ι) (hij : i < j) :
      decode (z i * z j) = value (e i) (e j) := by
    have hdiag (k : ι) : (z i * z j) (Sum.inl k) = 0 := by
      change z i (.inl k) * z j (.inl k) = 0
      rw [z_diag, z_diag]
      by_cases h : k = i
      · subst k
        simp [hij.ne.symm]
      · simp [Finsupp.single_apply, Ne.symm h]
    have hpair (p : P) : (z i * z j) (Sum.inr p) = if p.val = (i, j) then 1 else 0 := by
      change z i (.inr p) * z j (.inr p) = _
      rw [z_pair, z_pair]
      by_cases hp : p.val = (i, j)
      · simp [hp]
      · rw [ite_eq_right hp]
        by_cases hi : i = p.val.1 ∨ i = p.val.2
        · have hj : ¬(j = p.val.1 ∨ j = p.val.2) :=
            fun hj => hp ((shared_pair hij p).mp ⟨hi, hj⟩)
          simp [hi, hj]
        · simp [hi]
    by_cases h : μ (e i) (e j) = 0
    · have hz : z i * z j = 0 := by
        ext (k | p)
        · exact hdiag k
        · have hpne : p.val ≠ (i, j) := fun hp =>
            p.property.2 ((congrArg (fun q : ι × ι => μ (e q.1) (e q.2)) hp).trans h)
          rw [hpair, ite_eq_right hpne]
          rfl
      rw [hz, map_zero]
      exact Subtype.ext h.symm
    · let p : P := ⟨(i, j), hij, h⟩
      have hz : z i * z j = Finsupp.single (Sum.inr p) 1 := by
        ext (k | q)
        · simp [hdiag]
        · have heq : q.val = (i, j) ↔ p = q :=
            ⟨fun hq => (Subtype.ext hq).symm, fun hq => hq ▸ rfl⟩
          simp only [hpair, Finsupp.single_apply, heq]
          by_cases hpq : p = q
          · simp only [ite_eq_left hpq, ite_eq_left (congrArg (Sum.inr : P → S) hpq)]
          · have hinr : (Sum.inr p : S) ≠ Sum.inr q := fun h => hpq (Sum.inr.inj h)
            simp only [ite_eq_right hpq, ite_eq_right hinr]
      rw [hz, decode_pair]
  have hmul_basis (i j : ι) : f (μ (e i) (e j)) = ν (f (e i)) (f (e j)) := by
    rw [hf_basis, hf_basis, ν_apply]
    rcases lt_trichotomy i j with hij | rfl | hji
    · rw [mul_lt i j hij]
    · rw [mul_diag, decode_diag]
    · rw [mul_comm (z i) (z j), mul_lt j i hji, comm (e i) (e j)]
  have hmul_map : μ.compr₂ f = ν.compl₁₂ f f :=
    LinearMap.ext_basis e e hmul_basis
  have hmul (x y : A) : f (μ x y) = ν (f x) (f y) :=
    LinearMap.congr_fun (LinearMap.congr_fun hmul_map x) y
  refine ⟨ν, f, ⟨ν_comm, S, Finsupp.basisSingleOne, hoff⟩, hf, hmul, le_antisymm ?_ ?_, hoff⟩
  · rw [square, Submodule.span_le]
    rintro _ ⟨x, y, rfl⟩
    exact ⟨(decode (x*y)).val, (decode (x*y)).property, (ν_apply x y).symm⟩
  · rw [Submodule.map_le_iff_le_comap, square, Submodule.span_le]
    rintro _ ⟨x, y, rfl⟩
    change f (μ x y) ∈ square ν
    rw [hmul]
    exact Submodule.subset_span ⟨f x, f y, rfl⟩

end Coordinates

/-- Construct a full finitely supported envelope with countable coordinates.
If the source is infinite-dimensional, the constructed target has a natural basis indexed by ℕ. -/
theorem exists_countable_full_envelope {I : Type w} [Countable I]
    (b : Module.Basis I K A) (μ : A →ₗ[K] A →ₗ[K] A)
    (comm : ∀ x y, μ x y = μ y x)
    (hrank : ∀ x, FiniteDimensional K (μ x).range) :
    ∃ (J : Type) (_ : Countable J)
      (ν : (J →₀ K) →ₗ[K] (J →₀ K) →ₗ[K] (J →₀ K)) (f : A →ₗ[K] (J →₀ K)),
      IsEvolutionAlgebra ν ∧ Function.Injective f ∧
        (∀ x y, f (μ x y) = ν (f x) (f y)) ∧
        square ν = (square μ).map f ∧ square ν ≤ LinearMap.range f ∧
        (¬FiniteDimensional K A → ∃ e : Module.Basis ℕ K (J →₀ K),
          ∀ i j, i ≠ j → ν (e i) (e j) = 0) := by
  obtain ⟨a, ha⟩ := spanning_sequence_of_countable_basis b
  obtain ⟨ι, hι, e, he⟩ := row_finite_basis_of_spanning_sequence μ a ha hrank
  obtain ⟨index, hindex⟩ := exists_injective_nat ι
  let _ := LinearOrder.lift' index hindex
  let J := ι ⊕ MixedPair e μ
  have hJ : Countable J := by
    change Countable (ι ⊕ {p : ι × ι // p.1 < p.2 ∧ μ (e p.1) (e p.2) ≠ 0})
    infer_instance
  obtain ⟨ν, f, hevol, hf, hmul, hsquare, hoff⟩ :=
    full_envelope_of_row_finite_basis e μ comm (fun i => he (e i))
  have hideal : square ν ≤ LinearMap.range f := by
    rw [hsquare, ← Submodule.map_top]
    exact Submodule.map_mono le_top
  refine ⟨J, hJ, ν, f, hevol, hf, hmul, hsquare, hideal, ?_⟩
  intro hinfinite
  have : Infinite J := not_finite_iff_infinite.mp (fun _ => hinfinite
    (Module.Finite.of_injective f hf))
  let basis : Module.Basis J K (J →₀ K) := Finsupp.basisSingleOne
  have heq : Nonempty (J ≃ ℕ) := inferInstance
  obtain ⟨eqv⟩ := heq
  refine ⟨basis.reindex eqv, ?_⟩
  intro i j hij
  rw [Module.Basis.reindex_apply, Module.Basis.reindex_apply]
  exact hoff (eqv.symm i) (eqv.symm j) (fun h => hij (eqv.symm.injective h))

/-- A commutative bilinear product with a countable Hamel basis embeds in an
evolution algebra exactly when every left multiplication has finite rank.
A target in the field's universe suffices. -/
theorem evolution_embedding_iff_finiteRank {I : Type w} [Countable I]
    (b : Module.Basis I K A) (μ : A →ₗ[K] A →ₗ[K] A)
    (comm : ∀ x y, μ x y = μ y x) :
    (∃ (V : Type u) (_ : AddCommGroup V) (_ : Module K V)
      (ν : V →ₗ[K] V →ₗ[K] V) (f : A →ₗ[K] V),
      IsEvolutionAlgebra ν ∧ Function.Injective f ∧
        (∀ x y, f (μ x y) = ν (f x) (f y)))
      ↔ ∀ x, FiniteDimensional K (μ x).range := by
  constructor
  · rintro ⟨V, _, _, ν, f, ⟨_, J, e, hoff⟩, hf, hmul⟩
    exact finiteRank_of_natural_basis_embedding e hoff f hf hmul
  · intro hrank
    obtain ⟨J, _, ν, f, hevol, hf, hmul, _, _, _⟩ := exists_countable_full_envelope b μ comm hrank
    exact ⟨J →₀ K, inferInstance, inferInstance, ν, f, hevol, hf, hmul⟩

end D5.S3.QuadraticForms.EvolutionAlgebras.CountableEvolutionEnvelope
