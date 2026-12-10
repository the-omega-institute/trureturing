/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATAxisPublicRank
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATAxisPublicRank
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: When two distinguishable reference colours in each block can be read at selected sites, all private colour indicators lie in the affine span of those readings. Realizing the order n+1 permanent then requires at least n squared divided by two selected vertices, also for arbitrary rational monomial weights. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisBoundaryTrace
import D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisPermanentRank
namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisPublicRank

open Finset Equiv KleinOctantSATSharedAxisFaces KleinOctantSATAxisFacePropagation KleinOctantSATAxisSurfaceSupport
  KleinOctantSATAxisSharedVertices KleinOctantSATAxisPermanentRank
set_option autoImplicit false
variable {S C A I : Type} {B P J : C → Type}
variable (attach : (c : C) → B c → S) (faces : (c : C) → Faces (B c ⊕ P c) (J c))

private def localSolution (a : Solution (joined attach faces)) (c : C) : Solution (faces c) :=
  ⟨a.val ∘ includeVertex attach c,fun j => a.property ⟨c,j⟩⟩

private theorem third_flag : ∀ x y z : Axis, x≠y → z≠x → z≠y →
    ∀ t, flag z t=1-flag x t-flag y t := by decide +kernel

private theorem last_flag : ∀ x : Axis, flag x 2=1-flag x 0-flag x 1 := by decide +kernel

variable (seed : (c : C) → J c) (conn : ∀ c j, Relation.ReflTransGen (Touch (faces c)) (seed c) j)
variable (cover : ∀ c v, ∃ j i, faces c j i=v) (base : (c : C) → Solution (faces c))
variable (mark : A → Vertex S P) (public_mem : ∀ s, ∃ j, mark j=.inl s)
variable (observed : ∀ c, ∃ l r : B c ⊕ P c, (base c).val l≠(base c).val r ∧
    (∃ i,mark i=includeVertex attach c l) ∧ (∃ i,mark i=includeVertex attach c r))

include seed conn cover base public_mem observed in
theorem spans_readings (a b : I → Solution (joined attach faces)) :
    ∃ g : A × Fin 2 → I → ℚ, ∀ v t, difference a b v t ∈ Submodule.span ℚ (Set.range g) := by
  let g (i : A × Fin 2) := difference a b (mark i.1) i.2.castSucc
  let U := Submodule.span ℚ (Set.range g)
  refine ⟨g,?_⟩
  have atMark (j : A) (t : Axis) : difference a b (mark j) t ∈ U := by
    have first (h : Fin 2) : difference a b (mark j) h.castSucc ∈ U := Submodule.subset_span ⟨(j,h),rfl⟩
    fin_cases t
    · exact first 0
    · exact first 1
    · have eq : difference a b (mark j) 2 = - difference a b (mark j) 0 - difference a b (mark j) 1 := by
        funext i
        simp only [difference,last_flag,Pi.neg_apply,Pi.sub_apply]
        ring
      change difference a b (mark j) 2 ∈ U
      rw [eq]
      exact U.sub_mem (U.neg_mem (first 0)) (first 1)
  intro v t
  rcases v with s|⟨c,p⟩
  · obtain ⟨j,hj⟩ := public_mem s
    exact hj ▸ atMark j t
  · obtain ⟨l,r,ne,⟨j,hj⟩,⟨k,hk⟩⟩ := observed c
    let read := includeVertex (P:=P) attach c
    change mark j=read l at hj
    change mark k=read r at hk
    have permutes (z : Solution (joined attach faces)) : ∃ σ : Perm Axis, ∀ v, z.val (read v)=σ ((base c).val v) := by
      obtain ⟨σ,h⟩ := (orbit (faces c) (seed c) (conn c) (cover c) (base c)).surjective (localSolution attach faces z c)
      exact ⟨σ,fun v => (congrArg (fun u : Solution (faces c) => u.val v) h).symm⟩
    have transfer_eq (v : B c ⊕ P c) (h : (base c).val (.inr p)=(base c).val v) :
        difference a b (read (.inr p)) t = difference a b (read v) t := by
      funext i
      obtain ⟨σ,hσ⟩ := permutes (a i)
      obtain ⟨τ,hτ⟩ := permutes (b i)
      simp only [difference,hσ,hτ,h]
    change difference a b (read (.inr p)) t ∈ U
    by_cases hl : (base c).val (.inr p)=(base c).val l
    · rw [transfer_eq l hl]
      exact hj ▸ atMark j t
    by_cases hr : (base c).val (.inr p)=(base c).val r
    · rw [transfer_eq r hr]
      exact hk ▸ atMark k t
    have eq : difference a b (read (.inr p)) t = -difference a b (read l) t - difference a b (read r) t := by
      funext i
      have relation (z : Solution (joined attach faces)) :
          flag (z.val (read (.inr p))) t=1-flag (z.val (read l)) t-flag (z.val (read r)) t := by
        obtain ⟨σ,hσ⟩ := permutes z
        simp only [hσ]
        exact third_flag _ _ _ (σ.injective.ne ne) (σ.injective.ne hl) (σ.injective.ne hr) t
      simp only [difference,Pi.neg_apply,Pi.sub_apply,relation]
      ring
    rw [eq]
    exact U.sub_mem (U.neg_mem (hj ▸ atMark j t)) (hk ▸ atMark k t)

include seed conn cover base public_mem observed in
theorem permanent_budget [Fintype S] [Fintype C] [∀ c, Fintype (P c)] [∀ c, Fintype (J c)] [Fintype A]
    {n : ℕ} (e : Vertex S P → Axis → Cell (n+1) →₀ ℕ) (q : Vertex S P → Axis → ℚ)
    (eq : weightSum (joined attach faces) e q = Statement.perm ℚ (n+1)) : n^2 ≤ 2*Fintype.card A := by
  have h := rank_of_generators e q eq (fun a b => spans_readings attach faces seed conn cover base mark public_mem observed a b)
  simpa [Nat.mul_comm] using h

include seed conn cover base in
theorem public_budget [Fintype S] [Fintype C] [∀ c, Fintype (P c)] [∀ c, Fintype (J c)]
    (exposed : ∀ c, ∃ l r : B c, (base c).val (.inl l) ≠ (base c).val (.inl r))
    {n : ℕ} (e : Vertex S P → Axis → Cell (n+1) →₀ ℕ) (q : Vertex S P → Axis → ℚ)
    (eq : weightSum (joined attach faces) e q = Statement.perm ℚ (n+1)) : n^2 ≤ 2*Fintype.card S := by
  apply permanent_budget attach faces seed conn cover base (fun s : S => Sum.inl s) (fun s => ⟨s,rfl⟩) _ e q eq
  intro c
  obtain ⟨l,r,ne⟩ := exposed c
  exact ⟨.inl l,.inl r,ne,⟨attach c l,rfl⟩,⟨attach c r,rfl⟩⟩


end D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisPublicRank
