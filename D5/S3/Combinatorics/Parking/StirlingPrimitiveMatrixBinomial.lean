/- GID: D5/S3/Combinatorics/Parking/StirlingPrimitiveMatrixBinomial
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Parking/StirlingPrimitiveMatrixBinomial
   mirror-E: none(waiver:exact-matrix-multidegree)
   anchors: []
   utility: none
   digest: Cancellation of the common suffix leaves a primitive two-point monomial multidegree with no smaller contributing binomial multiple. -/
import D5.S3.Combinatorics.Parking.StirlingObservedPathMatrix

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Parking.StirlingPrimitiveMatrixBinomial
open D5.S3.Combinatorics.Parking.StirlingLayeredUnitFlow
open D5.S3.Combinatorics.Parking.StirlingObservedPathMatrix
open D5.S3.Combinatorics.Parking.StirlingUnboundedSpanFamily
open scoped BigOperators

variable {E V D : Type*} [DecidableEq E] [DecidableEq V] [DecidableEq D]

/-- Equal exponent vectors under the actual nonnegative total, observation and
shifted incidence rows, with no exponents outside the finite arc variable set. -/
def SameMatrixDegree (G : LayeredGraph E V D) (obs : ℕ → D) (x y : E → ℕ) : Prop :=
  (∀ e, e∉G.edges → x e=0 ∧ y e=0) ∧
  (∑ e∈G.edges,x e=∑ e∈G.edges,y e) ∧
  (∀ r∈readoutRows G obs, ∑ e∈G.edges,x e*observedCoeff G r e =
    ∑ e∈G.edges,y e*observedCoeff G r e) ∧
  ∀ r∈interiorRows G, ∑ e∈G.edges,x e*shiftedInc G r e=
    ∑ e∈G.edges,y e*shiftedInc G r e

private theorem degree_refl (G : LayeredGraph E V D) (obs : ℕ → D) (x : E → ℕ)
    (h : ∀ e,e∉G.edges → x e=0) : SameMatrixDegree G obs x x :=
  ⟨fun e he => ⟨h e he,h e he⟩,rfl,fun _ _ => rfl,fun _ _ => rfl⟩

private theorem degree_symm {G : LayeredGraph E V D} {obs : ℕ → D} {x y : E → ℕ}
    (h : SameMatrixDegree G obs x y) : SameMatrixDegree G obs y x :=
  ⟨fun e he => (h.1 e he).symm,h.2.1.symm,fun r hr => (h.2.2.1 r hr).symm,
    fun r hr => (h.2.2.2 r hr).symm⟩

private theorem degree_trans {G : LayeredGraph E V D} {obs : ℕ → D} {x y z : E → ℕ}
    (h : SameMatrixDegree G obs x y) (h' : SameMatrixDegree G obs y z) :
    SameMatrixDegree G obs x z :=
  ⟨fun e he => ⟨(h.1 e he).1,(h'.1 e he).2⟩,h.2.1.trans h'.2.1,
    fun r hr => (h.2.2.1 r hr).trans (h'.2.2.1 r hr),
    fun r hr => (h.2.2.2 r hr).trans (h'.2.2.2 r hr)⟩

private theorem degree_of_fibres {G : LayeredGraph E V D} {obs : ℕ → D} {x y : E → ℕ}
    (hx : NonnegativeMatrixFiber G obs x) (hy : NonnegativeMatrixFiber G obs y) :
    SameMatrixDegree G obs x y :=
  ⟨fun e he => ⟨hx.1 e he,hy.1 e he⟩,hx.2.1.trans hy.2.1.symm,
    fun r hr => (hx.2.2.1 r hr).trans (hy.2.2.1 r hr).symm,
    fun r hr => (hx.2.2.2 r hr).trans (hy.2.2.2 r hr).symm⟩

private theorem degree_transfer {G : LayeredGraph E V D} {obs : ℕ → D} {x y : E → ℕ}
    (h : SameMatrixDegree G obs x y) (hy : NonnegativeMatrixFiber G obs y) :
    NonnegativeMatrixFiber G obs x :=
  ⟨fun e he => (h.1 e he).1,h.2.1.trans hy.2.1,
    fun r hr => (h.2.2.1 r hr).trans (hy.2.2.1 r hr),
    fun r hr => (h.2.2.2 r hr).trans (hy.2.2.2 r hr)⟩

/-- Adding the same monomial exponent vector to each side preserves matrix degree. -/
theorem degree_add {G : LayeredGraph E V D} {obs : ℕ → D} {x y c : E → ℕ}
    (h : SameMatrixDegree G obs x y) (hc : ∀ e,e∉G.edges → c e=0) :
    SameMatrixDegree G obs (fun e => x e+c e) (fun e => y e+c e) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro e he
    simp [(h.1 e he).1,(h.1 e he).2,hc e he]
  · rw [Finset.sum_add_distrib,Finset.sum_add_distrib,h.2.1]
  · intro r hr
    simp only [Nat.add_mul,Finset.sum_add_distrib,h.2.2.1 r hr]
  · intro r hr
    simp only [Nat.add_mul,Finset.sum_add_distrib,h.2.2.2 r hr]

/-- Cancellation of a common monomial exponent vector is exact for every row. -/
theorem degree_cancel {G : LayeredGraph E V D} {obs : ℕ → D} {x y c : E → ℕ}
    (h : SameMatrixDegree G obs (fun e => x e+c e) (fun e => y e+c e)) :
    SameMatrixDegree G obs x y := by
  refine ⟨?_,?_,?_,?_⟩
  · intro e he
    have hh := h.1 e he
    change x e+c e=0 ∧ y e+c e=0 at hh
    omega
  · have hh := h.2.1
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib] at hh
    omega
  · intro r hr
    have hh := h.2.2.1 r hr
    simp only [Nat.add_mul,Finset.sum_add_distrib] at hh
    omega
  · intro r hr
    have hh := h.2.2.2 r hr
    simp only [Nat.add_mul,Finset.sum_add_distrib] at hh
    omega

/-- Shared monomial factor of the two actual word-path indicators. -/
noncomputable def commonFactor (m : ℕ) (e : Edge) : ℕ :=
  min (wordIndicator (3*m) (wordA m) e) (wordIndicator (3*m) (wordB m) e)

noncomputable def leftMonomial (m : ℕ) (e : Edge) : ℕ :=
  wordIndicator (3*m) (wordA m) e-commonFactor m e

noncomputable def rightMonomial (m : ℕ) (e : Edge) : ℕ :=
  wordIndicator (3*m) (wordB m) e-commonFactor m e

/-- Cancelling the shared monomial factor decomposes the two path vectors. -/
theorem monomial_factorization (m : ℕ) :
    (fun e => leftMonomial m e+commonFactor m e)=wordIndicator (3*m) (wordA m) ∧
    (fun e => rightMonomial m e+commonFactor m e)=wordIndicator (3*m) (wordB m) := by
  constructor <;> funext e
  · unfold leftMonomial commonFactor
    exact Nat.sub_add_cancel (min_le_left _ _)
  · unfold rightMonomial commonFactor
    exact Nat.sub_add_cancel (min_le_right _ _)

/-- The two stripped monomials are relatively prime coordinatewise. -/
theorem stripped_disjoint (m : ℕ) (e : Edge) :
    min (leftMonomial m e) (rightMonomial m e)=0 := by
  unfold leftMonomial rightMonomial commonFactor
  by_cases h : wordIndicator (3*m) (wordA m) e ≤ wordIndicator (3*m) (wordB m) e
  · rw [min_eq_left h]
    simp
  · have h' : wordIndicator (3*m) (wordB m) e ≤ wordIndicator (3*m) (wordA m) e := by omega
    rw [min_eq_right h']
    simp

private theorem full_fibres (m : ℕ) (hm : 2≤m) :
    NonnegativeMatrixFiber (actualGraph (3*m)) (spanObservation m) (wordIndicator (3*m) (wordA m)) ∧
    NonnegativeMatrixFiber (actualGraph (3*m)) (spanObservation m) (wordIndicator (3*m) (wordB m)) :=
  ⟨(actual_matrix_fibre_exact m hm _).mpr (Or.inl rfl),
    (actual_matrix_fibre_exact m hm _).mpr (Or.inr rfl)⟩

private theorem factor_outside (m : ℕ) (hm : 2≤m) :
    ∀ e,e∉(actualGraph (3*m)).edges → commonFactor m e=0 := by
  intro e he
  unfold commonFactor
  rw [(full_fibres m hm).1.1 e he]
  simp

/-- The stripped monomials have exactly the same degree under all finite actual
nonnegative matrix rows. -/
theorem stripped_same_degree (m : ℕ) (hm : 2≤m) :
    SameMatrixDegree (actualGraph (3*m)) (spanObservation m) (leftMonomial m) (rightMonomial m) := by
  have hh := degree_of_fibres (full_fibres m hm).1 (full_fibres m hm).2
  rw [← (monomial_factorization m).1,←(monomial_factorization m).2] at hh
  exact degree_cancel hh

/-- The genuine smaller monomial multidegree has exactly two nonnegative
integer points after cancellation of the common suffix factor. -/
theorem stripped_fibre_exact (m : ℕ) (hm : 2≤m) (x : Edge → ℕ) :
    SameMatrixDegree (actualGraph (3*m)) (spanObservation m) x (leftMonomial m) ↔
      x=leftMonomial m ∨ x=rightMonomial m := by
  constructor
  · intro h
    have hadd := degree_add (c:=commonFactor m) h (factor_outside m hm)
    rw [(monomial_factorization m).1] at hadd
    have hF := degree_transfer hadd (full_fibres m hm).1
    rcases (actual_matrix_fibre_exact m hm _).mp hF with he|he
    · left; funext e
      rw [← (monomial_factorization m).1] at he
      have hh := congrFun he e
      omega
    · right; funext e
      rw [← (monomial_factorization m).2] at he
      have hh := congrFun he e
      omega
  · rintro (rfl|rfl)
    · exact degree_refl _ _ _ (fun e he => ((stripped_same_degree m hm).1 e he).1)
    · exact degree_symm (stripped_same_degree m hm)

/-- The two relatively prime stripped monomials have ordinary total degree
four-m, measured on the actual edge variable set. -/
theorem stripped_degrees (m : ℕ) (hm : 2≤m) :
    (∑ e∈(actualGraph (3*m)).edges,leftMonomial m e)=4*m ∧
    (∑ e∈(actualGraph (3*m)).edges,rightMonomial m e)=4*m := by
  have hL (e : Edge) : leftMonomial m e=(spanMove m e).toNat := by
    unfold leftMonomial commonFactor spanMove
    by_cases h : wordIndicator (3*m) (wordA m) e ≤ wordIndicator (3*m) (wordB m) e
    · rw [min_eq_left h]; omega
    · rw [min_eq_right (by omega)]; omega
  have hR (e : Edge) : rightMonomial m e=(-spanMove m e).toNat := by
    unfold rightMonomial commonFactor spanMove
    by_cases h : wordIndicator (3*m) (wordA m) e ≤ wordIndicator (3*m) (wordB m) e
    · rw [min_eq_left h]; omega
    · rw [min_eq_right (by omega)]; omega
  simp_rw [hL,hR]
  exact spanMove_degrees m hm

/-- A nontrivial binomial of the stripped multidegree cannot be a common
monomial multiple of a smaller matrix-relation binomial. Any such common
factor must be zero, and the two exponents are precisely the stripped points. -/
theorem indispensable_monomial_multiple (m : ℕ) (hm : 2≤m)
    (x y c : Edge → ℕ)
    (hxy : SameMatrixDegree (actualGraph (3*m)) (spanObservation m) x y)
    (hne : x≠y)
    (hdeg : SameMatrixDegree (actualGraph (3*m)) (spanObservation m)
      (fun e => x e+c e) (leftMonomial m)) :
    c=(fun _ => 0) ∧
      ((x=leftMonomial m ∧ y=rightMonomial m) ∨
        (x=rightMonomial m ∧ y=leftMonomial m)) := by
  have hc : ∀ e,e∉(actualGraph (3*m)).edges → c e=0 := by
    intro e he
    have hh := (hdeg.1 e he).1
    change x e+c e=0 at hh
    omega
  have hdeg' := degree_trans (degree_symm (degree_add hxy hc)) hdeg
  have hx := (stripped_fibre_exact m hm _).mp hdeg
  have hy := (stripped_fibre_exact m hm _).mp hdeg'
  have hcancel : (fun e => x e+c e)≠(fun e => y e+c e) := by
    intro he
    apply hne
    funext e
    have hh := congrFun he e
    omega
  rcases hx with hx|hx <;> rcases hy with hy|hy
  · exact False.elim (hcancel (hx.trans hy.symm))
  · have hc0 : c=(fun _ => 0) := by
      funext e
      have h1 := congrFun hx e
      have h2 := congrFun hy e
      have h3 := stripped_disjoint m e
      omega
    refine ⟨hc0,Or.inl ⟨?_,?_⟩⟩
    · simpa [hc0] using hx
    · simpa [hc0] using hy
  · have hc0 : c=(fun _ => 0) := by
      funext e
      have h1 := congrFun hx e
      have h2 := congrFun hy e
      have h3 := stripped_disjoint m e
      omega
    refine ⟨hc0,Or.inr ⟨?_,?_⟩⟩
    · simpa [hc0] using hx
    · simpa [hc0] using hy
  · exact False.elim (hcancel (hx.trans hy.symm))

end D5.S3.Combinatorics.Parking.StirlingPrimitiveMatrixBinomial
