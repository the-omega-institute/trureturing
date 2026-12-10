/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATAxisBranchMinimum
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATAxisBranchMinimum
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The least sector budget realizing a rational generic permanent by a connected three-axis triangle table obeys two quadratic bounds. The upper construction uses only original variables and constants zero, one and minus one. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisPrefixTopology

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisBranchMinimum

open Finset MvPolynomial KleinOctantSATSharedAxisFaces KleinOctantSATAxisFacePropagation
  KleinOctantSATAxisSurfaceSupport KleinOctantSATAxisLinkExcess KleinOctantSATAxisNineTriangleClause
  KleinOctantSATAxisPrefixTopology ExactOnePermutationFormula
set_option autoImplicit false

abbrev Vars (n : ℕ) := Fin n × Fin n
abbrev Point (n : ℕ) := Site (varCount n) (clauses n) ⊕ Wire (clauses n)

def leaf (n : ℕ) : Point n → Axis → Vars n ⊕ ℚ
  | .inr _, _ => .inr 1
  | .inl (.inr h), a => .inr (helper h.2 a)
  | .inl (.inl i), a =>
    match a with
    | 0 => .inr 1
    | 1 => ExactOnePermanentProjection.substitution n i
    | 2 => .inr 0

noncomputable def exponent {n : ℕ} : Vars n ⊕ ℚ → Vars n →₀ ℕ := Sum.elim (fun x => Finsupp.single x 1) (fun _ => 0)
def scalar {n : ℕ} : Vars n ⊕ ℚ → ℚ := Sum.elim (fun _ => 1) id

theorem constants (n : ℕ) (v : Point n) (a : Axis) (q : ℚ) (h : leaf n v a = .inr q) :
    q=0 ∨ q=1 ∨ q= -1 := by
  rcases v with (i|⟨c,t⟩)|s
  · fin_cases a
    · simp [leaf] at h; simp [←h]
    · change ExactOnePermanentProjection.substitution n i = .inr q at h
      unfold ExactOnePermanentProjection.substitution at h
      split at h <;> simp_all
    · simp [leaf] at h; simp [←h]
  · cases t <;> fin_cases a <;> simp [leaf,helper] at h <;> simp [←h]
  · simp [leaf] at h; simp [←h]

private noncomputable def matrix (n : ℕ) : Matrix (Fin n) (Fin n) (MvPolynomial (Vars n) ℚ) := fun i j => X (i,j)

private theorem site_leaf (n : ℕ) (s : Site (varCount n) (clauses n)) (a : Axis) :
    monomial (exponent (leaf n (.inl s) a)) (scalar (leaf n (.inl s) a)) =
      weight (ExactOnePermanentProjection.entry (matrix n) ∘ (varIndex n).symm) s a := by
  rcases s with i|⟨c,t⟩
  · fin_cases a
    · simp [weight,leaf,exponent,scalar,KleinOctantSATAxisIncidenceSum.vertex]
    · change monomial (exponent (ExactOnePermanentProjection.substitution n i)) (scalar (ExactOnePermanentProjection.substitution n i)) =
        ExactOnePermanentProjection.entry (matrix n) ((varIndex n).symm i)
      unfold ExactOnePermanentProjection.substitution
      rcases (varIndex n).symm i with _|(⟨j,l⟩|_) <;> simp [exponent,scalar,ExactOnePermanentProjection.entry,matrix,X]
    · simp [weight,leaf,exponent,scalar,KleinOctantSATAxisIncidenceSum.vertex]
  · cases t <;> fin_cases a <;> simp [weight,leaf,exponent,scalar,helper,←C_apply]

theorem realizes (n : ℕ) : weightSum (complex (formula n)) (fun v a => exponent (leaf n v a))
    (fun v a => scalar (leaf n v a)) = Statement.perm ℚ n := by
  classical
  let w := ExactOnePermanentProjection.entry (matrix n) ∘ (varIndex n).symm
  have same : weightSum (complex (formula n)) (fun v a => exponent (leaf n v a))
      (fun v a => scalar (leaf n v a)) = value (formula n) w := by
    unfold weightSum value triangleSum
    apply sum_congr _ _
    · ext; simp
    · intro a _
      rw [Fintype.prod_sum_type]
      have privateWeight (s : Wire (clauses n)) (c : Axis) :
          monomial (exponent (leaf n (.inr s) c)) (scalar (leaf n (.inr s) c))=1 := by
        simp [leaf,exponent,scalar]
      simp only [site_leaf,privateWeight,prod_const_one,mul_one,w]
  rw [same,KleinOctantSATAxisNineTriangleClause.permanent]
  rfl

/-- The natural number counts extra sectors. One representative per true link component
    attains the smallest admissible cover of a given complex. -/
def Admits (n budget : ℕ) : Prop :=
  ∃ (V F : Type) (_ : Fintype V) (_ : Fintype F) (f : Faces V F) (k : V → ℕ) (_ : Sectors f k) (seed : F),
    (∀ t, Relation.ReflTransGen (Meet f) seed t) ∧ (∑ v, k v) = budget ∧
    ∃ (e : V → Axis → Vars n →₀ ℕ) (q : V → Axis → ℚ), weightSum f e q = Statement.perm ℚ n

theorem upper (n : ℕ) : Admits n (51*n^2+80*n+12) :=
  ⟨_,_,inferInstance,inferInstance,_,_,sectors _ (covered n),seed n,connected n,quadratic_budget n,_,_,realizes n⟩

theorem lower {n b : ℕ} (h : Admits (n+1) b) : n^2 ≤ 4+2*b := by
  obtain ⟨V,F,iv,ifc,f,k,ss,root,conn,rfl,e,q,eq⟩ := h
  exact KleinOctantSATAxisPermanentRank.permanent_rank ss root conn e q eq

open scoped Classical in
noncomputable def minimum (n : ℕ) := Nat.find (show ∃ b, Admits n b from ⟨_,upper n⟩)

theorem quadratic (n : ℕ) : n^2 ≤ 4+2*minimum (n+1) ∧ minimum (n+1) ≤ 51*(n+1)^2+80*(n+1)+12 := by
  classical
  exact ⟨lower (Nat.find_spec _),Nat.find_min' _ (upper (n+1))⟩

end D5.S3.Geometry.AngularReadouts.KleinOctantSATAxisBranchMinimum
