/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATMetricParameterBarrier
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATMetricParameterBarrier
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The generic order-q permanent cannot factor rationally through fewer than q² affine-linear measurements of its matrix entries. This rules out even an unrestricted rational readout from one six-length affine chart for q at least three. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATTetrahedronPolynomial
import D5.S3.Geometry.AngularReadouts.FullBoxGradient

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATMetricParameterBarrier
set_option autoImplicit false

open GridIncidence GridPortPartition MvPolynomial FullBoxGradient
variable {q : ℕ} {J : Type} [Fintype J]

omit [Fintype J] in
private theorem kills_substitution (D : Derivation ℚ (Poly q) (Poly q)) (f : J → Poly q)
    (kill : ∀ j, D (f j)=0) (p : MvPolynomial J ℚ) : D (aeval f p)=0 := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p r hp hr => simp only [map_add,hp,hr,add_zero]
  | mul_X p j hp => simp only [map_mul,aeval_X,Derivation.leibniz,kill,hp,smul_zero,add_zero]

/-- The identity also covers equality of rational functions after clearing a
denominator whose pullback is not identically zero. -/
theorem rational_barrier (f : J → Poly q) (P Q : MvPolynomial J ℚ)
    (linear : ∀ i j, ∃ a : ℚ, pderiv i (f j)=C a) (nonzero : aeval f Q≠0)
    (identity : aeval f P=Statement.perm ℚ q*aeval f Q) : q^2≤Fintype.card J := by
  by_contra! small
  let cell := Function.Embedding.refl (Cell q)
  have large : Fintype.card J<Fintype.card (Cell q) := by simpa only [Cell,Fintype.card_prod,Fintype.card_fin,pow_two] using small
  obtain ⟨D,kill,live⟩ := annihilator cell large _ (independent cell) f (fun i j => linear _ j)
  have rel := congrArg D identity
  rw [kills_substitution D f kill P,Derivation.leibniz,kills_substitution D f kill Q,smul_zero,zero_add] at rel
  exact live ((mul_eq_zero.mp rel.symm).resolve_left nonzero)

theorem polynomial_barrier (f : J → Poly q) (p : MvPolynomial J ℚ)
    (linear : ∀ i j, ∃ a : ℚ, pderiv i (f j)=C a) (identity : aeval f p=Statement.perm ℚ q) :
    q^2≤Fintype.card J := by
  apply rational_barrier f p 1 linear (by simp)
  simpa using identity

noncomputable def affine (c : ℚ) (a : Cell q → ℚ) : Poly q := C c + ∑ i, C (a i)*X i

theorem affine_partial (c : ℚ) (a : Cell q → ℚ) (i : Cell q) : pderiv i (affine c a)=C (a i) := by
  classical
  simp [affine,pderiv_X,Pi.single_apply]

/-- Each edge scalar is any polynomial of the six shared lengths. -/
noncomputable def tied (n : ℕ) (w : EdgeId n → MvPolynomial (Fin 6) ℚ) : MvPolynomial (Fin 6) ℚ :=
  KleinOctantSATTetrahedronPolynomial.value C X w

theorem no_shared (n : ℕ) (w : EdgeId n → MvPolynomial (Fin 6) ℚ) (hq : 3≤q)
    (c : Fin 6 → ℚ) (a : Fin 6 → Cell q → ℚ) :
    aeval (fun k => affine (c k) (a k)) (tied n w)≠Statement.perm ℚ q := by
  intro h
  have lim := polynomial_barrier _ _ (fun i j => ⟨_,affine_partial _ _ i⟩) h
  rw [Fintype.card_fin] at lim
  nlinarith

theorem ordinary_budget (p : MvPolynomial J ℚ) (f : J → Cell q ⊕ ℚ)
    (identity : bind₁ (OmegaMatching.leaf ∘ f) p=Statement.perm ℚ q) : q^2≤Fintype.card J := by
  rw [←aeval_eq_bind₁] at identity
  apply polynomial_barrier _ _ _ identity
  intro i j
  cases h : f j with
  | inr c => exact ⟨0,by simp [Function.comp_apply,h,OmegaMatching.leaf]⟩
  | inl k =>
    classical
    exact ⟨if k=i then 1 else 0,by by_cases eq : k=i <;> simp [Function.comp_apply,h,OmegaMatching.leaf,pderiv_X,eq]⟩


end D5.S3.Geometry.AngularReadouts.KleinOctantSATMetricParameterBarrier
