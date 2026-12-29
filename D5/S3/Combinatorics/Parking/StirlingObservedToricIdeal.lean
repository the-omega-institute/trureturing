/- GID: D5/S3/Combinatorics/Parking/StirlingObservedToricIdeal
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Parking/StirlingObservedToricIdeal
   mirror-E: none(waiver:exact-matrix-multidegree)
   anchors: []
   utility: none
   digest: Genuine monomial presentation of the actual Stirling edge-flow matrix and its indispensable degree-four-m binomial. -/
import D5.S3.Combinatorics.Parking.StirlingPrimitiveMatrixBinomial
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.Ideal.Maps

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.Parking.StirlingObservedToricIdeal
open D5.S3.Combinatorics.Parking.StirlingLayeredUnitFlow
open D5.S3.Combinatorics.Parking.StirlingObservedPathMatrix
open D5.S3.Combinatorics.Parking.StirlingPrimitiveMatrixBinomial
open D5.S3.Combinatorics.Parking.StirlingUnboundedSpanFamily
open scoped BigOperators

/-- Row tags of the genuine nonnegative matrix. -/
inductive Row
  | total
  | observed : ℕ × Option ℕ → Row
  | incidence : ℕ × State → Row
  deriving DecidableEq

/-- Exactly the finite matrix rows already used by the nonnegative fibre. -/
noncomputable def rowSet (m : ℕ) : Finset Row :=
  insert Row.total
    (((readoutRows (actualGraph (3*m)) (spanObservation m)).image Row.observed) ∪
     ((interiorRows (actualGraph (3*m))).image Row.incidence))

abbrev EdgeVar (m : ℕ) := {e : Edge // e∈(actualGraph (3*m)).edges}
abbrev RowVar (m : ℕ) := {r : Row // r∈rowSet m}

noncomputable instance (m : ℕ) : Fintype (EdgeVar m) :=
  Fintype.ofFinset ((actualGraph (3*m)).edges) (by simp [EdgeVar])
noncomputable instance (m : ℕ) : Fintype (RowVar m) :=
  Fintype.ofFinset (rowSet m) (by simp [RowVar])

/-- Actual matrix-entry encoding, with nonnegative exponent coefficients. -/
noncomputable def entry (m : ℕ) (r : Row) (e : Edge) : ℕ :=
  match r with
  | Row.total => 1
  | Row.observed r => observedCoeff (actualGraph (3*m)) r e
  | Row.incidence r => shiftedInc (actualGraph (3*m)) r e

/-- Extend a finite monomial exponent vector by zero outside actual graph edges. -/
noncomputable def extendExponent (m : ℕ) (a : EdgeVar m →₀ ℕ) (e : Edge) : ℕ :=
  if h : e∈(actualGraph (3*m)).edges then a ⟨e,h⟩ else 0

/-- Restrict a natural actual arc vector to its finite polynomial variables. -/
noncomputable def restrictExponent (m : ℕ) (x : Edge → ℕ) : EdgeVar m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun e => x e.val)

private theorem extend_outside (m : ℕ) (a : EdgeVar m →₀ ℕ) :
    ∀ e,e∉(actualGraph (3*m)).edges → extendExponent m a e=0 := by
  intro e h
  simp [extendExponent,h]

private theorem extend_restrict (m : ℕ) (x : Edge → ℕ)
    (h : ∀ e,e∉(actualGraph (3*m)).edges → x e=0) :
    extendExponent m (restrictExponent m x)=x := by
  funext e
  unfold extendExponent restrictExponent
  split_ifs with he
  · rw [Finsupp.coe_equivFunOnFinite_symm]
  · exact (h e he).symm

private theorem restrict_extend (m : ℕ) (a : EdgeVar m →₀ ℕ) :
    restrictExponent m (extendExponent m a)=a := by
  ext e
  simp [restrictExponent,extendExponent,e.property,Finsupp.coe_equivFunOnFinite_symm]

private theorem extend_add (m : ℕ) (a b : EdgeVar m →₀ ℕ) :
    extendExponent m (a+b)=fun e => extendExponent m a e+extendExponent m b e := by
  funext e
  unfold extendExponent
  split_ifs <;> simp [Finsupp.add_apply]

private theorem extend_row_sum (m : ℕ) (a : EdgeVar m →₀ ℕ) (f : Edge → ℕ) :
    ∑ e∈(actualGraph (3*m)).edges, extendExponent m a e*f e =
      ∑ e : EdgeVar m, a e*f e.val := by
  rw [Finset.sum_subtype (actualGraph (3*m)).edges (fun e => Iff.rfl)]
  apply Finset.sum_congr rfl
  intro e he
  simp [extendExponent,e.property]

/-- Finite matrix degree of a monomial exponent. -/
noncomputable def matrixDegree (m : ℕ) (a : EdgeVar m →₀ ℕ) : RowVar m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun r => ∑ e : EdgeVar m,a e*entry m r.val e.val)

/-- Each edge variable maps to the monomial with its actual nonnegative matrix column. -/
noncomputable def column (m : ℕ) (e : EdgeVar m) : RowVar m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun r => entry m r.val e.val)

private theorem entry_sum (m : ℕ) (a : EdgeVar m →₀ ℕ) (r : RowVar m) :
    matrixDegree m a r = ∑ e∈(actualGraph (3*m)).edges,extendExponent m a e*entry m r.val e := by
  unfold matrixDegree
  rw [Finsupp.coe_equivFunOnFinite_symm,extend_row_sum]

/-- Equality of polynomial monomial matrix degrees is precisely equality of
the already verified genuine finite matrix multidegrees. -/
theorem matrixDegree_eq_iff (m : ℕ) (a b : EdgeVar m →₀ ℕ) :
    matrixDegree m a=matrixDegree m b ↔
      SameMatrixDegree (actualGraph (3*m)) (spanObservation m)
        (extendExponent m a) (extendExponent m b) := by
  constructor
  · intro h
    have hr : ∀ r : RowVar m,
        (∑ e∈(actualGraph (3*m)).edges,extendExponent m a e*entry m r.val e) =
        ∑ e∈(actualGraph (3*m)).edges,extendExponent m b e*entry m r.val e := by
      intro r; rw [← entry_sum,← entry_sum,h]
    refine ⟨fun e he => ⟨extend_outside m a e he,extend_outside m b e he⟩,?_,?_,?_⟩
    · have ht := hr ⟨Row.total,Finset.mem_insert_self _ _⟩
      simpa [entry] using ht
    · intro r hr'
      have he : Row.observed r∈rowSet m := by
        unfold rowSet
        exact Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨r,hr',rfl⟩))
      exact hr ⟨Row.observed r,he⟩
    · intro r hr'
      have he : Row.incidence r∈rowSet m := by
        unfold rowSet
        exact Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨r,hr',rfl⟩))
      exact hr ⟨Row.incidence r,he⟩
  · intro h
    ext r
    rw [entry_sum,entry_sum]
    obtain ⟨r,hr⟩ := r
    unfold rowSet at hr
    rcases Finset.mem_insert.mp hr with rfl|hr
    · simpa [entry] using h.2.1
    · rcases Finset.mem_union.mp hr with hr|hr
      · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hr
        exact h.2.2.1 x hx
      · obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hr
        exact h.2.2.2 x hx

/-- Genuine polynomial monomial presentation of the actual edge matrix. This
is the multivariate counterpart of the library SignedResidueRelation map. -/
noncomputable def monomialMap (m : ℕ) :
    MvPolynomial (EdgeVar m) ℚ →+* MvPolynomial (RowVar m) ℚ :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun e => MvPolynomial.monomial (column m e) 1)

/-- The actual toric kernel, as an ideal of the arc-variable polynomial ring. -/
noncomputable def actualToricIdeal (m : ℕ) : Ideal (MvPolynomial (EdgeVar m) ℚ) :=
  RingHom.ker (monomialMap m)

private theorem prod_monomial {X Y : Type*} [DecidableEq X] (s : Finset X)
    (f : X → Y →₀ ℕ) :
    (∏ i∈s,(MvPolynomial.monomial (f i) (1:ℚ))) =
      MvPolynomial.monomial (∑ i∈s,f i) 1 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha,Finset.sum_insert ha,ih,MvPolynomial.monomial_mul]
    simp

/-- Evaluating a monomial gives the monomial of its actual finite matrix degree. -/
theorem monomialMap_image (m : ℕ) (a : EdgeVar m →₀ ℕ) :
    monomialMap m (MvPolynomial.monomial a 1) =
      MvPolynomial.monomial (matrixDegree m a) 1 := by
  unfold monomialMap
  rw [MvPolynomial.eval₂Hom_monomial,map_one,one_mul,Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp_rw [MvPolynomial.monomial_pow,one_pow]
  rw [prod_monomial]
  have he : (∑ e : EdgeVar m,a e • column m e)=matrixDegree m a := by
    ext r
    simp [matrixDegree,column,Finsupp.finset_sum_apply,Finsupp.coe_equivFunOnFinite_symm,nsmul_eq_mul]
  rw [he]

/-- Normalized binomial in the real polynomial ring of actual finite arc variables. -/
noncomputable def binomial (m : ℕ) (a b : EdgeVar m →₀ ℕ) : MvPolynomial (EdgeVar m) ℚ :=
  MvPolynomial.monomial a 1-MvPolynomial.monomial b 1

/-- A normalized binomial belongs to the genuine toric ideal exactly when its
two exponents have equal actual nonnegative matrix degree. -/
theorem binomial_kernel_iff (m : ℕ) (a b : EdgeVar m →₀ ℕ) :
    binomial m a b∈actualToricIdeal m ↔ matrixDegree m a=matrixDegree m b := by
  rw [actualToricIdeal,RingHom.mem_ker,binomial,map_sub,monomialMap_image,monomialMap_image,sub_eq_zero]
  constructor
  · intro h
    by_contra he
    have hc := congrArg (fun p : MvPolynomial (RowVar m) ℚ => p.coeff (matrixDegree m a)) h
    simp [MvPolynomial.coeff_monomial,Ne.symm he] at hc
  · intro h
    rw [h]

end D5.S3.Combinatorics.Parking.StirlingObservedToricIdeal

namespace D5.S3.Combinatorics.Parking.StirlingObservedToricIdeal
open D5.S3.Combinatorics.Parking.StirlingLayeredUnitFlow
open D5.S3.Combinatorics.Parking.StirlingObservedPathMatrix
open D5.S3.Combinatorics.Parking.StirlingPrimitiveMatrixBinomial
open scoped BigOperators

noncomputable def leftExponent (m : ℕ) : EdgeVar m →₀ ℕ := restrictExponent m (leftMonomial m)
noncomputable def rightExponent (m : ℕ) : EdgeVar m →₀ ℕ := restrictExponent m (rightMonomial m)

private theorem left_extend (m : ℕ) (hm : 2≤m) :
    extendExponent m (leftExponent m)=leftMonomial m :=
  extend_restrict m _ (fun e he => ((stripped_same_degree m hm).1 e he).1)

private theorem right_extend (m : ℕ) (hm : 2≤m) :
    extendExponent m (rightExponent m)=rightMonomial m :=
  extend_restrict m _ (fun e he => ((stripped_same_degree m hm).1 e he).2)

private theorem exponents_ne (m : ℕ) (hm : 2≤m) : leftExponent m≠rightExponent m := by
  intro h
  have hh := congrArg (extendExponent m) h
  rw [left_extend m hm,right_extend m hm] at hh
  have hzero : leftMonomial m=fun _=>0 := by
    funext e
    have hdis := stripped_disjoint m e
    rw [← hh,min_self] at hdis
    exact hdis
  have hd := (stripped_degrees m hm).1
  rw [hzero] at hd
  simp at hd
  omega

/-- The actual map contains the primitive stripped relation in its genuine toric ideal. -/
theorem primitive_binomial_mem (m : ℕ) (hm : 2≤m) :
    binomial m (leftExponent m) (rightExponent m)∈actualToricIdeal m := by
  apply (binomial_kernel_iff m _ _).mpr
  apply (matrixDegree_eq_iff m _ _).mpr
  rw [left_extend m hm,right_extend m hm]
  exact stripped_same_degree m hm

/-- Matrix-relation exponents with one term dividing the left primitive
monomial must be exactly the primitive pair. -/
private theorem divides_primitive (m : ℕ) (hm : 2≤m) (a b : EdgeVar m →₀ ℕ)
    (hab : a≠b) (ha : a≤leftExponent m)
    (hrel : binomial m a b∈actualToricIdeal m) :
    (a=leftExponent m ∧ b=rightExponent m) ∨
      (a=rightExponent m ∧ b=leftExponent m) := by
  let c := leftExponent m-a
  have hadd : a+c=leftExponent m := by
    ext e
    have h := (Finsupp.le_def.mp ha) e
    simp [c,Finsupp.add_apply,Finsupp.tsub_apply]
    omega
  have hxy := (matrixDegree_eq_iff m a b).mp ((binomial_kernel_iff m a b).mp hrel)
  have hne : extendExponent m a≠extendExponent m b := by
    intro h
    exact hab (by rw [← restrict_extend m a,← restrict_extend m b,h])
  have hleft : (fun e=>extendExponent m a e+extendExponent m c e)=leftMonomial m := by
    rw [← extend_add,hadd,left_extend m hm]
  have hdeg : SameMatrixDegree (actualGraph (3*m)) (spanObservation m)
      (fun e=>extendExponent m a e+extendExponent m c e) (leftMonomial m) := by
    rw [hleft]
    -- reflexivity on an actual finite support
    refine ⟨fun e he => ⟨((stripped_same_degree m hm).1 e he).1,((stripped_same_degree m hm).1 e he).1⟩,
      rfl,fun _ _=>rfl,fun _ _=>rfl⟩
  obtain ⟨_,hpair⟩ := indispensable_monomial_multiple m hm
    (extendExponent m a) (extendExponent m b) (extendExponent m c) hxy hne hdeg
  rcases hpair with ⟨ha',hb'⟩|⟨ha',hb'⟩
  · left
    constructor
    · rw [← restrict_extend m a,ha']; rfl
    · rw [← restrict_extend m b,hb']; rfl
  · right
    constructor
    · rw [← restrict_extend m a,ha']; rfl
    · rw [← restrict_extend m b,hb']; rfl

/-- Polynomials whose coefficients vanish on every divisor of a fixed monomial
form an ideal. This permits a direct coefficient proof of indispensability. -/
noncomputable def divisorVanishingIdeal (m : ℕ) (a : EdgeVar m →₀ ℕ) :
    Ideal (MvPolynomial (EdgeVar m) ℚ) where
  carrier := {p | ∀ d≤a,p.coeff d=0}
  zero_mem' := by intro d hd; simp
  add_mem' := by
    intro p q hp hq d hd
    rw [MvPolynomial.coeff_add,hp d hd,hq d hd]
    simp
  smul_mem' := by
    intro p q hq d hd
    rw [smul_eq_mul,MvPolynomial.coeff_mul]
    apply Finset.sum_eq_zero
    intro u hu
    have hsum := Finset.HasAntidiagonal.mem_antidiagonal.mp hu
    have hle : u.2≤d := by
      apply Finsupp.le_def.mpr
      intro e
      have h := congrArg (fun z : EdgeVar m→₀ ℕ => z e) hsum
      simp only [Finsupp.add_apply] at h
      omega
    rw [hq u.2 (hle.trans hd),mul_zero]

/-- A normalized binomial generator whose coefficient is nonzero on a divisor
of the primitive left monomial must be the primitive binomial or its reverse. -/
private theorem not_divisor_vanishing (m : ℕ) (hm : 2≤m) (a b : EdgeVar m →₀ ℕ)
    (hne : a≠b) (hker : binomial m a b∈actualToricIdeal m)
    (hban : binomial m a b≠binomial m (leftExponent m) (rightExponent m))
    (hban' : binomial m a b≠binomial m (rightExponent m) (leftExponent m)) :
    binomial m a b∈divisorVanishingIdeal m (leftExponent m) := by
  intro d hd
  unfold binomial
  rw [MvPolynomial.coeff_sub,MvPolynomial.coeff_monomial,MvPolynomial.coeff_monomial]
  by_cases ha : a=d
  · have hle : a≤leftExponent m := by simpa [ha] using hd
    rcases divides_primitive m hm a b hne hle hker with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact False.elim (hban rfl)
    · exact False.elim (hban' rfl)
  · by_cases hb : b=d
    · have hle : b≤leftExponent m := by simpa [hb] using hd
      have hker' : binomial m b a∈actualToricIdeal m :=
        (binomial_kernel_iff m b a).mpr (((binomial_kernel_iff m a b).mp hker).symm)
      rcases divides_primitive m hm b a (Ne.symm hne) hle hker' with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact False.elim (hban' rfl)
      · exact False.elim (hban rfl)
    · simp [ha,hb]

/-- Genuine ideal-level indispensability: every normalized binomial generating
set of this actual toric kernel contains the primitive binomial in one
orientation. The proof uses coefficient vanishing on all its monomial divisors,
so it is an ideal-generation statement rather than just a move-graph bound. -/
theorem primitive_binomial_indispensable (m : ℕ) (hm : 2≤m)
    (generators : Set (MvPolynomial (EdgeVar m) ℚ))
    (hgen : ∀ g∈generators, ∃ a b, a≠b ∧ g=binomial m a b ∧
      g∈actualToricIdeal m)
    (hspan : Ideal.span generators=actualToricIdeal m) :
    binomial m (leftExponent m) (rightExponent m)∈generators ∨
      binomial m (rightExponent m) (leftExponent m)∈generators := by
  by_contra! hn
  have hs : Ideal.span generators≤divisorVanishingIdeal m (leftExponent m) := by
    apply Ideal.span_le.mpr
    intro g hg
    obtain ⟨a,b,hne,rfl,hker⟩ := hgen g hg
    apply not_divisor_vanishing m hm a b hne hker
    · intro he; exact hn.1 (he ▸ hg)
    · intro he; exact hn.2 (he ▸ hg)
  have hmem := primitive_binomial_mem m hm
  rw [← hspan] at hmem
  have hvan := hs hmem
  have hc := hvan (leftExponent m) le_rfl
  unfold binomial at hc
  rw [MvPolynomial.coeff_sub,MvPolynomial.coeff_monomial,MvPolynomial.coeff_monomial] at hc
  simp [Ne.symm (exponents_ne m hm)] at hc

end D5.S3.Combinatorics.Parking.StirlingObservedToricIdeal

namespace D5.S3.Combinatorics.Parking.StirlingObservedToricIdeal
open D5.S3.Combinatorics.Parking.StirlingObservedPathMatrix
open D5.S3.Combinatorics.Parking.StirlingPrimitiveMatrixBinomial
open scoped BigOperators

private theorem exponent_sum_degree (m : ℕ) (hm : 2≤m) :
    (leftExponent m).sum (fun _ e => e)=4*m ∧
      (rightExponent m).sum (fun _ e => e)=4*m := by
  obtain ⟨hL,hR⟩ := stripped_degrees m hm
  constructor
  · rw [Finsupp.sum_fintype _ _ (by simp)]
    unfold leftExponent restrictExponent
    simp only [Finsupp.coe_equivFunOnFinite_symm]
    rw [Finset.sum_subtype (actualGraph (3*m)).edges (fun e => Iff.rfl)] at hL
    exact hL
  · rw [Finsupp.sum_fintype _ _ (by simp)]
    unfold rightExponent restrictExponent
    simp only [Finsupp.coe_equivFunOnFinite_symm]
    rw [Finset.sum_subtype (actualGraph (3*m)).edges (fun e => Iff.rfl)] at hR
    exact hR

/-- The genuine primitive binomial has ordinary polynomial total degree exactly four-m. -/
theorem primitive_binomial_totalDegree (m : ℕ) (hm : 2≤m) :
    (binomial m (leftExponent m) (rightExponent m)).totalDegree=4*m := by
  obtain ⟨hL,hR⟩ := exponent_sum_degree m hm
  apply le_antisymm
  · unfold binomial
    have h := MvPolynomial.totalDegree_sub
      (MvPolynomial.monomial (leftExponent m) (1:ℚ))
      (MvPolynomial.monomial (rightExponent m) (1:ℚ))
    rw [MvPolynomial.totalDegree_monomial _ (by decide : (1:ℚ)≠0),
      MvPolynomial.totalDegree_monomial _ (by decide : (1:ℚ)≠0),hL,hR,max_self] at h
    exact h
  · have hm' : leftExponent m∈(binomial m (leftExponent m) (rightExponent m)).support := by
      apply MvPolynomial.mem_support_iff.mpr
      unfold binomial
      rw [MvPolynomial.coeff_sub,MvPolynomial.coeff_monomial,MvPolynomial.coeff_monomial]
      simp [Ne.symm (exponents_ne m hm)]
    have h := MvPolynomial.le_totalDegree hm'
    rw [hL] at h
    exact h

/-- Every normalized binomial generating set of the genuine actual toric kernel
contains an element of polynomial degree exactly four-m. -/
theorem every_binomial_basis_degree (m : ℕ) (hm : 2≤m)
    (generators : Set (MvPolynomial (EdgeVar m) ℚ))
    (hgen : ∀ g∈generators, ∃ a b, a≠b ∧ g=binomial m a b ∧
      g∈actualToricIdeal m)
    (hspan : Ideal.span generators=actualToricIdeal m) :
    ∃ g∈generators,g.totalDegree=4*m := by
  rcases primitive_binomial_indispensable m hm generators hgen hspan with h|h
  · exact ⟨_,h,primitive_binomial_totalDegree m hm⟩
  · refine ⟨_,h,?_⟩
    have he : binomial m (rightExponent m) (leftExponent m)=
        -(binomial m (leftExponent m) (rightExponent m)) := by
      simp [binomial,neg_sub]
    rw [he,MvPolynomial.totalDegree_neg,primitive_binomial_totalDegree m hm]

end D5.S3.Combinatorics.Parking.StirlingObservedToricIdeal

namespace D5.S3.Combinatorics.Parking.StirlingObservedToricIdeal
open D5.S3.Combinatorics.Parking.StirlingObservedPathMatrix
open D5.S3.Combinatorics.Parking.StirlingPrimitiveMatrixBinomial

/-- A nonzero scalar multiple of a binomial lies in the toric kernel exactly
when the binomial itself does. -/
theorem scalar_binomial_kernel (m : ℕ) (a b : EdgeVar m →₀ ℕ) (c : ℚ)
    (hc : c≠0) :
    MvPolynomial.C c * binomial m a b∈actualToricIdeal m ↔
      binomial m a b∈actualToricIdeal m := by
  rw [actualToricIdeal,RingHom.mem_ker,RingHom.mem_ker,map_mul]
  unfold monomialMap
  rw [MvPolynomial.eval₂Hom_C,mul_eq_zero]
  simp [MvPolynomial.C_ne_zero.mpr hc]

/-- Indispensability also holds for arbitrary nonzero scalar multiples of
normalized binomial generators, not just the normalized presentation. -/
theorem primitive_binomial_indispensable_up_to_scalar (m : ℕ) (hm : 2≤m)
    (generators : Set (MvPolynomial (EdgeVar m) ℚ))
    (hgen : ∀ g∈generators, ∃ a b, ∃ c : ℚ, a≠b ∧ c≠0 ∧
      g=MvPolynomial.C c*binomial m a b ∧ g∈actualToricIdeal m)
    (hspan : Ideal.span generators=actualToricIdeal m) :
    ∃ g∈generators, ∃ c : ℚ, c≠0 ∧
      (g=MvPolynomial.C c*binomial m (leftExponent m) (rightExponent m) ∨
       g=MvPolynomial.C c*binomial m (rightExponent m) (leftExponent m)) := by
  by_contra hn
  have hs : Ideal.span generators≤divisorVanishingIdeal m (leftExponent m) := by
    apply Ideal.span_le.mpr
    intro g hg
    obtain ⟨a,b,c,hne,hc,rfl,hker⟩ := hgen g hg
    have hker' := (scalar_binomial_kernel m a b c hc).mp hker
    apply Ideal.mul_mem_left
    apply not_divisor_vanishing m hm a b hne hker'
    · intro he
      exact hn ⟨_,hg,c,hc,Or.inl (by rw [he])⟩
    · intro he
      exact hn ⟨_,hg,c,hc,Or.inr (by rw [he])⟩
  have hmem := primitive_binomial_mem m hm
  rw [← hspan] at hmem
  have hvan := hs hmem
  have hc := hvan (leftExponent m) le_rfl
  unfold binomial at hc
  rw [MvPolynomial.coeff_sub,MvPolynomial.coeff_monomial,MvPolynomial.coeff_monomial] at hc
  simp [Ne.symm (exponents_ne m hm)] at hc

private theorem totalDegree_scalar (m : ℕ) (p : MvPolynomial (EdgeVar m) ℚ) (c : ℚ)
    (hc : c≠0) : (MvPolynomial.C c*p).totalDegree=p.totalDegree := by
  have hs : (MvPolynomial.C c*p).support=p.support := by
    ext e
    simp [MvPolynomial.mem_support_iff,MvPolynomial.coeff_C_mul,hc]
  unfold MvPolynomial.totalDegree
  rw [hs]

/-- Every generating set of scaled nonzero binomials contains a generator of
ordinary polynomial degree exactly four-m. -/
theorem every_scaled_binomial_basis_degree (m : ℕ) (hm : 2≤m)
    (generators : Set (MvPolynomial (EdgeVar m) ℚ))
    (hgen : ∀ g∈generators, ∃ a b, ∃ c : ℚ, a≠b ∧ c≠0 ∧
      g=MvPolynomial.C c*binomial m a b ∧ g∈actualToricIdeal m)
    (hspan : Ideal.span generators=actualToricIdeal m) :
    ∃ g∈generators,g.totalDegree=4*m := by
  obtain ⟨g,hg,c,hc,he|he⟩ :=
    primitive_binomial_indispensable_up_to_scalar m hm generators hgen hspan
  · exact ⟨g,hg,by rw [he,totalDegree_scalar m _ c hc,primitive_binomial_totalDegree m hm]⟩
  · refine ⟨g,hg,?_⟩
    have h' : binomial m (rightExponent m) (leftExponent m)=
        -(binomial m (leftExponent m) (rightExponent m)) := by simp [binomial,neg_sub]
    rw [he,totalDegree_scalar m _ c hc,h',MvPolynomial.totalDegree_neg,primitive_binomial_totalDegree m hm]

end D5.S3.Combinatorics.Parking.StirlingObservedToricIdeal
