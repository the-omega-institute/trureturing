/- GID: D5/S3/Geometry/Projective/CentralProjectionWords
   generality: G
   mirror-B: D5/B/S3/Geometry/Projective/CentralProjectionWords
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.Projectivization.Action]
   utility: none
   digest: Finite central projection groups of skew complex even-dimensional planes are cyclic. -/

import D5.S3.Geometry.Projective.NormalizedProjectionWords
import D5.S3.Geometry.Projective.SkewPlaneCoordinates

/-! Graph coordinates transport central projection words on the original planes bijectively. -/

open Matrix
open scoped LinearAlgebra.Projectivization MatrixGroups

namespace SkewPlaneProjections

section Native

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

/-- The induced equivalence on ordinary projectivizations. -/
noncomputable def projectivize (f : V ≃ₗ[ℂ] W) : (ℙ ℂ V) ≃ (ℙ ℂ W) where
  toFun := Projectivization.map f.toLinearMap f.injective
  invFun := Projectivization.map f.symm.toLinearMap f.symm.injective
  left_inv := by
    intro p
    induction p using Projectivization.ind with
    | h v hv => simp only [Projectivization.map_mk, LinearEquiv.coe_coe, f.symm_apply_apply]
  right_inv := by
    intro p
    induction p using Projectivization.ind with
    | h v hv => simp only [Projectivization.map_mk, LinearEquiv.coe_coe, f.apply_symm_apply]

private theorem projectivize_mk (f : V ≃ₗ[ℂ] W) (v : V) (hv : v ≠ 0) :
    projectivize f (Projectivization.mk ℂ v hv) =
      Projectivization.mk ℂ (f v) (f.map_ne_zero_iff.mpr hv) := rfl

private theorem projectivize_symm (f : V ≃ₗ[ℂ] W) :
    (projectivize f).symm = projectivize f.symm := rfl

variable {E : Type*} [AddCommGroup E] [Module ℂ E]
variable {ι : Type*}

/-- Restrict to the source the linear projection onto the target along the center. -/
noncomputable def centralProjection (p q r : Submodule ℂ E)
    (hpr : IsCompl p r) (hqr : IsCompl q r) : p ≃ₗ[ℂ] q :=
  commonComplementEquiv q r p hqr hpr

private theorem centralProjection_symm (p q r : Submodule ℂ E)
    (hpr : IsCompl p r) (hqr : IsCompl q r) :
    (centralProjection p q r hpr hqr).symm = centralProjection q p r hqr hpr := by
  apply LinearEquiv.ext
  intro y
  apply (centralProjection p q r hpr hqr).injective
  rw [LinearEquiv.apply_symm_apply]
  let x := centralProjection q p r hqr hpr y
  have hx : (x : E) - (y : E) ∈ r :=
    (projectionAlong_eq_iff hpr y x x.2).mp rfl
  apply Subtype.ext
  symm
  exact (projectionAlong_eq_iff hqr x y y.2).mpr (by simpa only [neg_sub] using r.neg_mem hx)

variable (L : ι → Submodule ℂ E) (hc : ∀ i j, i ≠ j → IsCompl (L i) (L j))

/-- The central projection from the source plane to the target with the given center. -/
noncomputable def projectiveCentralProjection {i j k : ι} (hik : i ≠ k) (hjk : j ≠ k) :
    (ℙ ℂ (L i)) ≃ (ℙ ℂ (L j)) :=
  projectivize (centralProjection (L i) (L j) (L k) (hc _ _ hik) (hc _ _ hjk))

/-- Composable words of central projections. An edge uses three distinct planes. -/
inductive ProjectionWord :
    (i j : ι) → ((ℙ ℂ (L i)) ≃ (ℙ ℂ (L j))) → Prop
  | empty (i) : ProjectionWord i i (Equiv.refl _)
  | edge {i j k : ι} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
      ProjectionWord i j (projectiveCentralProjection L hc hik hjk)
  | comp {i j k : ι} {p : (ℙ ℂ (L i)) ≃ (ℙ ℂ (L j))}
      {q : (ℙ ℂ (L j)) ≃ (ℙ ℂ (L k))} :
      ProjectionWord i j p → ProjectionWord j k q → ProjectionWord i k (p.trans q)

private theorem ProjectionWord.reverse {i j : ι} {p : (ℙ ℂ (L i)) ≃ (ℙ ℂ (L j))}
    (h : ProjectionWord L hc i j p) : ProjectionWord L hc j i p.symm := by
  induction h with
  | empty i => exact .empty i
  | edge hij hik hjk =>
    rw [projectiveCentralProjection, projectivize_symm, centralProjection_symm]
    exact ProjectionWord.edge (L := L) (hc := hc) hij.symm hjk hik
  | comp _ _ ih₁ ih₂ => exact ih₂.comp ih₁

/-- The group of closed projection words, acting by permutations on the chosen base plane. -/
def projectionWordGroup (base : ι) : Subgroup (Equiv.Perm (ℙ ℂ (L base))) where
  carrier := {p | ProjectionWord L hc base base p}
  one_mem' := .empty base
  mul_mem' hp hq := ProjectionWord.comp hq hp
  inv_mem' hp := ProjectionWord.reverse L hc hp

private theorem ProjectionWord.eq_refl_of_no_triples
    (hs : ∀ i j k : ι, i ≠ j → i ≠ k → j ≠ k → False)
    {i j : ι} {p : (ℙ ℂ (L i)) ≃ (ℙ ℂ (L j))} (h : ProjectionWord L hc i j p) :
    ∃ h : i = j, p = Equiv.cast (congrArg (fun a => ℙ ℂ (L a)) h) := by
  induction h with
  | empty i => exact ⟨rfl, rfl⟩
  | edge hij hik hjk => exact (hs _ _ _ hij hik hjk).elim
  | comp _ _ ih₁ ih₂ =>
    obtain ⟨rfl, rfl⟩ := ih₁
    obtain ⟨rfl, rfl⟩ := ih₂
    exact ⟨rfl, rfl⟩

private theorem projectionWordGroup_eq_bot_of_no_triples
    (hs : ∀ i j k : ι, i ≠ j → i ≠ k → j ≠ k → False) (base : ι) :
    projectionWordGroup L hc base = ⊥ := by
  apply le_antisymm _ bot_le
  intro p hp
  obtain ⟨_, he⟩ := ProjectionWord.eq_refl_of_no_triples L hc hs hp
  exact Subgroup.mem_bot.mpr (he.trans rfl)

end Native

section Incidence

variable {E : Type*} [AddCommGroup E] [Module ℂ E]

/-- The central projection is characterized by the intersection with the projective
span of the source point and the center. -/
theorem centralProjection_span_iff {p q r : Submodule ℂ E}
    (hpr : IsCompl p r) (hqr : IsCompl q r)
    (v : p) (hv : v ≠ 0) (w : q) (hw : w ≠ 0) :
    projectivize (centralProjection p q r hpr hqr) (Projectivization.mk ℂ v hv) =
        Projectivization.mk ℂ w hw ↔
      (w : E) ∈ r ⊔ Submodule.span ℂ {(v : E)} := by
  let f := centralProjection p q r hpr hqr
  change projectivize f (Projectivization.mk ℂ v hv) =
    Projectivization.mk ℂ w hw ↔ _
  rw [projectivize_mk]
  have hfv := f.map_ne_zero_iff.mpr hv
  constructor
  · intro h
    obtain ⟨a, ha⟩ := (Projectivization.mk_eq_mk_iff' ℂ w (f v) hw hfv).mp h.symm
    have hm : (f v : E) - (v : E) ∈ r :=
      (projectionAlong_eq_iff hqr v (f v) (f v).2).mp rfl
    have hs : (f v : E) ∈ r ⊔ Submodule.span ℂ {(v : E)} :=
      Submodule.mem_sup.mpr
        ⟨(f v : E) - (v : E), hm, v, Submodule.mem_span_singleton_self _, sub_add_cancel _ _⟩
    rw [← ha]
    exact Submodule.smul_mem _ a hs
  · intro hs
    obtain ⟨u, hu, t, ht, he⟩ := Submodule.mem_sup.mp hs
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp ht
    have hproj := congrArg (q.projectionOnto r hqr) he
    rw [map_add, map_smul, Submodule.projectionOnto_apply_of_mem_right hqr hu,
      Submodule.projectionOnto_apply_of_mem_left hqr w.2, zero_add] at hproj
    exact ((Projectivization.mk_eq_mk_iff' ℂ w (f v) hw hfv).mpr ⟨a, hproj⟩).symm

end Incidence

section Reindex

variable {E : Type*} [AddCommGroup E] [Module ℂ E]
variable {ι κ : Type*} (L : ι → Submodule ℂ E)
variable (hc : ∀ i j, i ≠ j → IsCompl (L i) (L j))
variable (r : κ ≃ ι)

private theorem projectionWord_reindex_iff {a b : κ} {p : (ℙ ℂ (L (r a))) ≃ (ℙ ℂ (L (r b)))} :
    ProjectionWord (L ∘ r) (fun _ _ h => hc _ _ (r.injective.ne h)) a b p ↔
      ProjectionWord L hc (r a) (r b) p := by
  constructor
  · have push {i j : κ} {f : (ℙ ℂ ((L ∘ r) i)) ≃ (ℙ ℂ ((L ∘ r) j))}
        (h : ProjectionWord (L ∘ r) (fun _ _ h => hc _ _ (r.injective.ne h)) i j f) :
          ProjectionWord L hc (r i) (r j) f := by
      induction h with
      | empty i => exact .empty (r i)
      | edge hij hik hjk =>
        exact .edge (r.injective.ne hij) (r.injective.ne hik) (r.injective.ne hjk)
      | comp _ _ ih₁ ih₂ => exact ih₁.comp ih₂
    exact push
  · have lift {i j : ι} {f : (ℙ ℂ (L i)) ≃ (ℙ ℂ (L j))}
        (h : ProjectionWord L hc i j f) :
        ∀ (a b : κ), r a = i → r b = j →
          ∀ q : (ℙ ℂ (L (r a))) ≃ (ℙ ℂ (L (r b))), HEq q f →
            ProjectionWord (L ∘ r) (fun _ _ h => hc _ _ (r.injective.ne h)) a b q := by
      induction h with
      | empty i =>
        intro a b ha hb q hq
        have hab := r.injective (ha.trans hb.symm)
        subst b
        cases ha
        cases eq_of_heq hq
        exact .empty _
      | @edge i j k hij hik hjk =>
        intro a b ha hb q hq
        cases ha
        cases hb
        cases eq_of_heq hq
        obtain ⟨c, rfl⟩ := r.surjective k
        exact .edge (r.injective.ne_iff.mp hij) (r.injective.ne_iff.mp hik)
          (r.injective.ne_iff.mp hjk)
      | @comp i j k f g _ _ ih₁ ih₂ =>
        intro a b ha hb q hq
        cases ha
        cases hb
        cases eq_of_heq hq
        obtain ⟨c, rfl⟩ := r.surjective j
        exact (ih₁ a c rfl rfl f HEq.rfl).comp (ih₂ c b rfl rfl g HEq.rfl)
    intro h
    exact lift h a b rfl rfl p HEq.rfl

private theorem projectionWordGroup_reindex (a : κ) :
    projectionWordGroup (L ∘ r) (fun _ _ h => hc _ _ (r.injective.ne h)) a =
      projectionWordGroup L hc (r a) := by
  ext p
  exact projectionWord_reindex_iff L hc r

end Reindex

section Chart

variable {E : Type*} [AddCommGroup E] [Module ℂ E]
variable {d : Type*} [Fintype d]
variable {ι : Type*}
local notation "Mat" => Matrix d d ℂ
local notation "Vec" => (d → ℂ)
local notation "Pts" => ℙ ℂ Vec

private noncomputable def planeCoordinates (i : Option ι) : Vec × Vec →ₗ[ℂ] Vec :=
  match i with
  | none => LinearMap.snd ℂ Vec Vec
  | some _ => LinearMap.fst ℂ Vec Vec

private theorem planeCoordinates_planeVector (M : ι → Mat) (i : Option ι) (x : Vec) :
    planeCoordinates i (planeVector M i x) = x := by
  cases i <;> rfl

private theorem chart_coordinate_spec
    (L : Option ι → Submodule ℂ E) (C : E ≃ₗ[ℂ] (Vec × Vec)) (M : ι → Mat)
    (hC : ∀ i (v : E), v ∈ L i ↔ ∃ x, C v = planeVector M i x) (i : Option ι) (v : L i) :
    C v = planeVector M i (planeCoordinates i (C v)) := by
  obtain ⟨x, hx⟩ := (hC i v).mp v.2
  rw [hx, planeCoordinates_planeVector]

/-- The graph or vertical coordinate on each original vector subspace. -/
private noncomputable def nativeChart
    (L : Option ι → Submodule ℂ E) (C : E ≃ₗ[ℂ] (Vec × Vec)) (M : ι → Mat)
    (hC : ∀ i (v : E), v ∈ L i ↔ ∃ x, C v = planeVector M i x) (i : Option ι) : L i ≃ₗ[ℂ] Vec := by
  let f : L i →ₗ[ℂ] Vec := (planeCoordinates i).comp (C.toLinearMap.comp (L i).subtype)
  refine LinearEquiv.ofBijective f ⟨?_, ?_⟩
  · intro v w hvw
    apply Subtype.ext
    apply C.injective
    rw [chart_coordinate_spec L C M hC i v, chart_coordinate_spec L C M hC i w]
    exact congrArg (planeVector M i) hvw
  · intro x
    let v := C.symm (planeVector M i x)
    have hv : C v = planeVector M i x := C.apply_symm_apply _
    refine ⟨⟨v, (hC i v).mpr ⟨x, hv⟩⟩, ?_⟩
    change planeCoordinates i (C v) = x
    rw [hv, planeCoordinates_planeVector]

private theorem nativeChart_spec
    (L : Option ι → Submodule ℂ E) (C : E ≃ₗ[ℂ] (Vec × Vec)) (M : ι → Mat)
    (hC : ∀ i (v : E), v ∈ L i ↔ ∃ x, C v = planeVector M i x) (i : Option ι) (v : L i) :
    C v = planeVector M i (nativeChart L C M hC i v) :=
  chart_coordinate_spec L C M hC i v

/-- Transport a dependent projective map into the common coordinate space. -/
private noncomputable def chartConjugate
    (L : Option ι → Submodule ℂ E) (C : E ≃ₗ[ℂ] (Vec × Vec)) (M : ι → Mat)
    (hC : ∀ i (v : E), v ∈ L i ↔ ∃ x, C v = planeVector M i x) {i j : Option ι}
    (p : (ℙ ℂ (L i)) ≃ (ℙ ℂ (L j))) : Equiv.Perm Pts :=
  (projectivize (nativeChart L C M hC i)).symm.trans
    (p.trans (projectivize (nativeChart L C M hC j)))

private theorem chartConjugate_refl
    (L : Option ι → Submodule ℂ E) (C : E ≃ₗ[ℂ] (Vec × Vec)) (M : ι → Mat)
    (hC : ∀ i (v : E), v ∈ L i ↔ ∃ x, C v = planeVector M i x) (i : Option ι) :
    chartConjugate L C M hC (Equiv.refl (ℙ ℂ (L i))) = 1 := by
  apply Equiv.ext
  intro p
  exact (projectivize (nativeChart L C M hC i)).apply_symm_apply p

private theorem chartConjugate_comp
    (L : Option ι → Submodule ℂ E) (C : E ≃ₗ[ℂ] (Vec × Vec)) (M : ι → Mat)
    (hC : ∀ i (v : E), v ∈ L i ↔ ∃ x, C v = planeVector M i x) {i j k : Option ι}
    (p : (ℙ ℂ (L i)) ≃ (ℙ ℂ (L j))) (q : (ℙ ℂ (L j)) ≃ (ℙ ℂ (L k))) :
    chartConjugate L C M hC (p.trans q) =
      chartConjugate L C M hC q * chartConjugate L C M hC p := by
  apply Equiv.ext
  intro x
  change _ = projectivize (nativeChart L C M hC k)
    (q ((projectivize (nativeChart L C M hC j)).symm
      (projectivize (nativeChart L C M hC j) (p ((projectivize (nativeChart L C M hC i)).symm x)))))
  rw [Equiv.symm_apply_apply]
  rfl

variable [DecidableEq d]

private theorem chartConjugate_centralProjection
    (L : Option ι → Submodule ℂ E) (C : E ≃ₗ[ℂ] (Vec × Vec)) (M : ι → Mat)
    (hC : ∀ i (v : E), v ∈ L i ↔ ∃ x, C v = planeVector M i x)
    {i j k : Option ι} {p : Equiv.Perm Pts}
    (hc : ∀ i j, i ≠ j → IsCompl (L i) (L j)) (h : projectiveEdge M i j k p) :
    chartConjugate L C M hC (projectiveCentralProjection L hc h.2.1 h.2.2.1) = p := by
  rcases h with ⟨hij, hik, hjk, A, hA, rfl⟩
  let ti := nativeChart L C M hC i
  let tj := nativeChart L C M hC j
  let f := centralProjection (L i) (L j) (L k) (hc i k hik) (hc j k hjk)
  apply Equiv.ext
  intro x
  obtain ⟨u, rfl⟩ := (projectivize ti).surjective x
  change projectivize tj (projectivize f ((projectivize ti).symm (projectivize ti u))) =
    (ProjGenLinGroup.mk A : PGL(d, ℂ)) • projectivize ti u
  rw [Equiv.symm_apply_apply]
  induction u using Projectivization.ind with
  | h v hv =>
    have hproj : (L j).projection (L k) (hc j k hjk) v = (f v : E) := rfl
    have he := (chart_preserves_centerProjection L C M hC (hc j k hjk)
      (nativeChart_spec L C M hC i v) (nativeChart_spec L C M hC j (f v))).mp hproj
    have hy : tj (f v) = A.val *ᵥ ti v := (hA _ _).mp he
    rw [projectivize_mk, projectivize_mk, projectivize_mk, Projectivization.PGL.mk_smul_mk]
    apply (Projectivization.mk_eq_mk_iff ℂ _ _ _ _).mpr
    refine ⟨1, ?_⟩
    rw [one_smul]
    exact hy.symm

end Chart

section GroupTransport

variable {E : Type*} [AddCommGroup E] [Module ℂ E]
variable {d : Type*} [Fintype d]
variable {ι : Type*}
local notation "Mat" => Matrix d d ℂ
local notation "Vec" => (d → ℂ)
local notation "Pts" => ℙ ℂ Vec

private theorem chartConjugate_bijective
    (L : Option ι → Submodule ℂ E) (C : E ≃ₗ[ℂ] (Vec × Vec)) (M : ι → Mat)
    (hC : ∀ i (v : E), v ∈ L i ↔ ∃ x, C v = planeVector M i x) (i j : Option ι) :
    Function.Bijective (chartConjugate L C M hC (i := i) (j := j)) :=
  ((projectivize (nativeChart L C M hC i)).equivCongr
    (projectivize (nativeChart L C M hC j))).bijective

variable [DecidableEq d]

private theorem projectionWord_iff_geometricWord
    (L : Option ι → Submodule ℂ E)
    (hc : ∀ i j, i ≠ j → IsCompl (L i) (L j))
    (C : E ≃ₗ[ℂ] (Vec × Vec)) (M : ι → Mat)
    (hC : ∀ i (v : E), v ∈ L i ↔ ∃ x, C v = planeVector M i x)
    (hu : ∀ i j, i ≠ j → IsUnit (M i - M j)) {i j : Option ι}
    {p : (ℙ ℂ (L i)) ≃ (ℙ ℂ (L j))} :
    ProjectionWord L hc i j p ↔ GeometricWord M i j (chartConjugate L C M hC p) := by
  constructor
  · intro h
    induction h with
    | empty i =>
      rw [chartConjugate_refl]
      exact .empty i
    | @edge i j k hij hik hjk =>
      obtain ⟨g, hg⟩ := normalizedEdge_exists (d := d)
        (fun a b h => ProjGenLinGroup.mk (hu a b h).unit) hij hik hjk
      have he := (normalizedEdge_projective_iff M hu i j k _).mpr ⟨g, hg, rfl⟩
      rw [chartConjugate_centralProjection L C M hC hc he]
      exact .edge he
    | comp _ _ ih₁ ih₂ =>
      rw [chartConjugate_comp]
      exact ih₁.comp ih₂
  · have lift {a b : Option ι} {q : Equiv.Perm Pts} (h : GeometricWord M a b q) :
        ∃ f, ProjectionWord L hc a b f ∧ chartConjugate L C M hC f = q := by
      induction h with
      | empty a =>
        exact ⟨_, .empty a, chartConjugate_refl L C M hC a⟩
      | edge he =>
        exact ⟨_, .edge he.1 he.2.1 he.2.2.1, chartConjugate_centralProjection L C M hC hc he⟩
      | comp _ _ ih₁ ih₂ =>
        obtain ⟨f, hf, rfl⟩ := ih₁
        obtain ⟨g, hg, rfl⟩ := ih₂
        exact ⟨_, hf.comp hg, chartConjugate_comp L C M hC f g⟩
    intro h
    obtain ⟨f, hf, he⟩ := lift h
    exact (chartConjugate_bijective L C M hC i j).injective he ▸ hf

/-- Conjugation on the chosen base gives the equivalence of closed-word permutation groups. -/
noncomputable def projectionWordGroupEquiv
    (L : Option ι → Submodule ℂ E)
    (hc : ∀ i j, i ≠ j → IsCompl (L i) (L j))
    (C : E ≃ₗ[ℂ] (Vec × Vec)) (M : ι → Mat)
    (hC : ∀ i (v : E), v ∈ L i ↔ ∃ x, C v = planeVector M i x)
    (hu : ∀ i j, i ≠ j → IsUnit (M i - M j)) (base : Option ι) :
    projectionWordGroup L hc base ≃* geometricWordGroup M hu base := by
  let toCoords : projectionWordGroup L hc base →* geometricWordGroup M hu base :=
    { toFun := fun p => ⟨chartConjugate L C M hC p.1, (mem_geometricWordGroup_iff M hu _ _).mpr
        ((projectionWord_iff_geometricWord L hc C M hC hu).mp p.2)⟩
      map_one' := Subtype.ext (chartConjugate_refl L C M hC base)
      map_mul' := fun p q => Subtype.ext (chartConjugate_comp L C M hC q.1 p.1) }
  refine MulEquiv.ofBijective toCoords ⟨?_, ?_⟩
  · intro p q h
    exact Subtype.ext ((chartConjugate_bijective L C M hC base base).injective
      (congrArg Subtype.val h))
  · intro p
    obtain ⟨q, hq⟩ := (chartConjugate_bijective L C M hC base base).surjective p.1
    have hw : GeometricWord M base base (chartConjugate L C M hC q) :=
      hq.symm ▸ (mem_geometricWordGroup_iff M hu base p.1).mp p.2
    exact ⟨⟨q, (projectionWord_iff_geometricWord L hc C M hC hu).mpr hw⟩, Subtype.ext hq⟩

end GroupTransport

section Published

variable {E : Type*} [AddCommGroup E] [Module ℂ E] [FiniteDimensional ℂ E]
variable {ι : Type*}

private theorem even_projective_dim_gives_odd_matrix_dim {n : ℕ} (hn : Even n) :
    Odd (Fintype.card (Fin (n + 1))) := by
  simpa using hn.add_odd (show Odd (1 : ℕ) by decide)

/-- The dimensions and pairwise skewness in the source imply complementary vector subspaces. -/
theorem skewPlaneComplements {n : ℕ} (L : ι → Submodule ℂ E)
    (hE : Module.finrank ℂ E = 2 * n + 2)
    (hL : ∀ i, Module.finrank ℂ (L i) = n + 1)
    (hskew : Pairwise (fun i j => Disjoint (L i) (L j))) :
    ∀ i j, i ≠ j → IsCompl (L i) (L j) :=
  fun i j hij => disjoint_equal_rank_planes_are_complementary hE (hL i) (hL j) (hskew hij)

/-- Favacchio, arXiv:2612.14960v1, Conjecture 5.16. The base is an arbitrary
member of the finite configuration. -/
theorem finite_projectionWordGroup_isCyclic [Finite ι] (n : ℕ) (_hn : 2 ≤ n) (heven : Even n)
    (L : ι → Submodule ℂ E) (hE : Module.finrank ℂ E = 2 * n + 2)
    (hL : ∀ i, Module.finrank ℂ (L i) = n + 1)
    (hskew : Pairwise (fun i j => Disjoint (L i) (L j))) (base : ι)
    [Finite (projectionWordGroup L (skewPlaneComplements L hE hL hskew) base)] :
    IsCyclic (projectionWordGroup L (skewPlaneComplements L hE hL hskew) base) := by
  classical
  let hc := skewPlaneComplements L hE hL hskew
  change IsCyclic (projectionWordGroup L hc base)
  by_cases hthree : ∃ a b c : ι, a ≠ b ∧ a ≠ c ∧ b ≠ c
  · obtain ⟨a, b, c, hab, hac, hbc⟩ := hthree
    let r := Equiv.optionSubtypeNe a
    let z : {i : ι // i ≠ a} := ⟨b, hab.symm⟩
    let e : {i : ι // i ≠ a} := ⟨c, hac.symm⟩
    have hze : z ≠ e := fun h => hbc (congrArg Subtype.val h)
    let L' := L ∘ r
    let hc' : ∀ i j, i ≠ j → IsCompl (L' i) (L' j) :=
      fun _ _ h => hc _ _ (r.injective.ne h)
    have hdim : Module.finrank ℂ (L' (some z)) = Fintype.card (Fin (n + 1)) := by
      rw [Fintype.card_fin]
      exact hL (r (some z))
    obtain ⟨C, M, h0, h1, hu, hC⟩ :=
      normalize_pairwise_complementary_planes L' hc' z e hze hdim
    let b' := r.symm base
    have heq : projectionWordGroup L' hc' b' = projectionWordGroup L hc (r b') :=
      projectionWordGroup_reindex L hc r b'
    have hb : r b' = base := r.apply_symm_apply base
    have hfin : Finite (projectionWordGroup L hc (r b')) :=
      hb.symm ▸ (inferInstance : Finite (projectionWordGroup L hc base))
    let : Finite (projectionWordGroup L' hc' b') := heq.symm ▸ hfin
    let F := projectionWordGroupEquiv L' hc' C M hC hu b'
    let : Finite (geometricWordGroup M hu b') := Finite.of_surjective F F.surjective
    let : IsCyclic (geometricWordGroup M hu b') :=
      finite_geometricWordGroup_isCyclic M z e hze h0 h1 hu
        (even_projective_dim_gives_odd_matrix_dim heven) b'
    have hcyc : IsCyclic (projectionWordGroup L' hc' b') :=
      isCyclic_of_injective F.toMonoidHom F.injective
    rw [heq] at hcyc
    exact hb ▸ hcyc
  · have hs i j k (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : False :=
      hthree ⟨i, j, k, hij, hik, hjk⟩
    rw [projectionWordGroup_eq_bot_of_no_triples L hc hs base]
    infer_instance

end Published

end SkewPlaneProjections
