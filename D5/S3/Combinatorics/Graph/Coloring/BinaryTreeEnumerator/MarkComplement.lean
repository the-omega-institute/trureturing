/- GID: D5/S3/Combinatorics/Graph/Coloring/BinaryTreeEnumerator/MarkComplement
   generality: G
   mirror-B: none(waiver:internal-proof-support)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The ring involution that complements the strict and weak marks. -/

import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.RingTheory.MvPowerSeries.Rename
import Mathlib.Tactic.Ring
import D5.S3.Combinatorics.Graph.Coloring.BinaryTreeEnumerator.PartitionRecurrence

section

open Finsupp MvPowerSeries

namespace D5.S3.Combinatorics.Graph.Coloring.BinaryTreeEnumerator

noncomputable def headAt (m k : ℕ) (tail : ℕ →₀ ℕ) : ℕ →₀ ℕ :=
  (degreeHead k tail).embDomain (shiftBy m).toEmbedding

private theorem degreeHead_at_zero (k : ℕ) (tail : ℕ →₀ ℕ) : degreeHead k tail 0 = k := by
  have hz : (tail.embDomain ⟨Nat.succ,Nat.succ_injective⟩) 0 = 0 := by
    apply embDomain_of_notMem_range
    rintro ⟨j,hj⟩
    exact Nat.succ_ne_zero j hj
  simp [degreeHead,hz]

private theorem headAt_at_head (m k : ℕ) (tail : ℕ →₀ ℕ) : headAt m k tail m = k := by
  have he := Finsupp.embDomain_apply_self (shiftBy m).toEmbedding (degreeHead k tail) 0
  change headAt m k tail (m+0) = _ at he
  simpa [degreeHead_at_zero] using he

private theorem headAt_below_head {i m : ℕ} (hi : i < m) (k : ℕ) (tail : ℕ →₀ ℕ) :
    headAt m k tail i = 0 := by
  apply Finsupp.embDomain_of_notMem_range
  rintro ⟨j,hj⟩
  change m+j = i at hj
  omega

private theorem headAt_unique {i j a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    {s t : ℕ →₀ ℕ} (h : headAt i a s = headAt j b t) :
    i = j ∧ a = b ∧ s = t := by
  have hij : i = j := by
    apply le_antisymm
    · by_contra ht
      have hh := congrArg (fun d : ℕ →₀ ℕ => d j) h
      rw [headAt_at_head, headAt_below_head (by omega : j < i)] at hh
      omega
    · by_contra ht
      have hh := congrArg (fun d : ℕ →₀ ℕ => d i) h
      rw [headAt_at_head, headAt_below_head (by omega : i < j)] at hh
      omega
  subst j
  have hab : a = b := by
    have hh := congrArg (fun d : ℕ →₀ ℕ => d i) h
    simpa [headAt_at_head] using hh
  subst b
  have he := (Finsupp.embDomain_injective (shiftBy i).toEmbedding) h
  change Finsupp.single 0 a + s.embDomain ⟨Nat.succ,Nat.succ_injective⟩ =
    Finsupp.single 0 a + t.embDomain ⟨Nat.succ,Nat.succ_injective⟩ at he
  exact ⟨rfl,rfl,Finsupp.embDomain_injective _ (add_left_cancel he)⟩

private theorem headAt_exists {d : ℕ →₀ ℕ} (hd : d ≠ 0) :
    ∃ m k tail, 0 < k ∧ headAt m k tail = d := by
  classical
  have hs : d.support.Nonempty := Finsupp.support_nonempty_iff.mpr hd
  let m := d.support.min' hs
  have hr : d ∈ Set.range (Finsupp.embDomain (shiftBy m).toEmbedding) := by
    apply (Finsupp.mem_range_embDomain_iff _ _).mpr
    intro i hi
    have hle : m ≤ i := Finset.min'_le _ _ hi
    exact ⟨i-m,by change m+(i-m)=i; omega⟩
  obtain ⟨t,ht⟩ := hr
  have ht0 : 0 < t 0 := by
    have hne : d m ≠ 0 := Finsupp.mem_support_iff.mp (Finset.min'_mem _ hs)
    have he := Finsupp.embDomain_apply_self (shiftBy m).toEmbedding t 0
    change (t.embDomain (shiftBy m).toEmbedding) (m+0) = _ at he
    rw [ht,add_zero] at he
    exact Nat.pos_of_ne_zero (he ▸ hne)
  refine ⟨m,t 0,t.comapDomain Nat.succ Nat.succ_injective.injOn,ht0,?_⟩
  rw [headAt,degreeHead_tail,ht]

private theorem headAt_degree (m k : ℕ) (tail : ℕ →₀ ℕ) :
    (headAt m k tail).degree = k + tail.degree := by
  rw [headAt,embDomain_eq_mapDomain,degree_mapDomain,degreeHead_degree]

def shiftTail (e : ℕ ↪o ℕ) (m : ℕ) : ℕ ↪o ℕ :=
  OrderEmbedding.ofStrictMono (fun n => e (m+1+n) - (e m+1)) (by
    intro a b hab
    change e (m+1+a) - (e m+1) < e (m+1+b) - (e m+1)
    have heab : e (m+1+a) < e (m+1+b) := e.strictMono (by omega)
    have hma : e m < e (m+1+a) := e.strictMono (by omega)
    omega)

private theorem headAt_embDomain (e : ℕ ↪o ℕ) (m k : ℕ) (tail : ℕ →₀ ℕ) :
    (headAt m k tail).embDomain e.toEmbedding =
      headAt (e m) k (tail.embDomain (shiftTail e m).toEmbedding) := by
  unfold headAt degreeHead
  rw [Finsupp.embDomain_add, Finsupp.embDomain_add,
    Finsupp.embDomain_add, Finsupp.embDomain_single,Finsupp.embDomain_single,
    Finsupp.embDomain_single]
  congr 1
  simp only [← Finsupp.embDomain_trans_apply]
  congr 1
  apply Function.Embedding.ext
  intro i
  change e (m + i.succ) = e m + (e (m+1+i) - (e m+1)).succ
  have hm : e m < e (m+1+i) := e.strictMono (by omega)
  have he : m+i.succ = m+1+i := by omega
  rw [he]
  omega

private theorem headAt_ne_zero (m k : ℕ) (t : ℕ →₀ ℕ) (hk : 0 < k) :
    headAt m k t ≠ 0 := by
  intro h
  have h' := congrArg (fun d : ℕ →₀ ℕ => d m) h
  rw [headAt_at_head,Finsupp.zero_apply] at h'
  omega

noncomputable def liftFirstSeries (p : Polynomial QSym) : MvPowerSeries ℕ ℚ := by
  classical
  exact fun d => if hd : d = 0 then 0 else
    let he := (headAt_exists hd).choose_spec
    let k := he.choose
    let tail := he.choose_spec.choose
    MvPowerSeries.coeff tail (p.coeff (k-1)).1

private theorem liftFirstSeries_nonzero_head (p : Polynomial QSym) (m k : ℕ) (t : ℕ →₀ ℕ)
    (hk : 0 < k) : MvPowerSeries.coeff (headAt m k t) (liftFirstSeries p) =
      MvPowerSeries.coeff t (p.coeff (k-1)).1 := by
  classical
  let hd := headAt_ne_zero m k t hk
  change (if hz : headAt m k t = 0 then 0 else _) = _
  rw [dite_eq_right hd]
  let he := headAt_exists hd
  have hh := he.choose_spec.choose_spec.choose_spec
  obtain ⟨_,heq,ht⟩ := headAt_unique hh.1 hk hh.2
  change MvPowerSeries.coeff he.choose_spec.choose_spec.choose
    (p.coeff (he.choose_spec.choose-1)).1 = _
  exact congrArg₂ (fun k t => MvPowerSeries.coeff t (p.coeff (k-1)).1) heq ht

private theorem liftFirstSeries_zero (p : Polynomial QSym) :
    MvPowerSeries.coeff 0 (liftFirstSeries p) = 0 := by
  classical
  simp [liftFirstSeries,MvPowerSeries.coeff_apply]

private theorem liftFirstSeries_quasisymmetric (p : Polynomial QSym) :
    IsQuasisymmetric (liftFirstSeries p) := by
  intro e
  apply MvPowerSeries.ext
  intro d
  rw [MvPowerSeries.coeff_killCompl]
  by_cases h : d = 0
  · rw [h,embDomain_zero]
  obtain ⟨m,k,t,hk,rfl⟩ := headAt_exists h
  rw [headAt_embDomain,liftFirstSeries_nonzero_head _ _ _ _ hk,
    liftFirstSeries_nonzero_head _ _ _ _ hk, ← MvPowerSeries.coeff_killCompl,
    (p.coeff (k-1)).2.1 (shiftTail e m)]

private theorem liftFirstSeries_bounded (p : Polynomial QSym) :
    IsBounded (liftFirstSeries p) := by
  let D := (Finset.range (p.natDegree+1)).sup (fun j => j+1+sizeBound (p.coeff j))
  refine ⟨D,fun d hd => ?_⟩
  have hd0 : d ≠ 0 := fun h => by simp [h] at hd
  obtain ⟨m,k,t,hk,rfl⟩ := headAt_exists hd0
  rw [headAt_degree] at hd
  rw [liftFirstSeries_nonzero_head _ _ _ _ hk]
  by_cases hzero : p.coeff (k-1) = 0
  · rw [hzero]
    exact map_zero _
  have hr := Polynomial.le_natDegree_of_ne_zero hzero
  have hle : k-1+1+sizeBound (p.coeff (k-1)) ≤ D :=
    Finset.le_sup (f := fun j => j+1+sizeBound (p.coeff j))
      (Finset.mem_range.mpr (by omega : k-1 < p.natDegree+1))
  exact bound_spec _ _ (by omega)

noncomputable def liftFirst (p : Polynomial QSym) : QSym :=
  ⟨liftFirstSeries p, liftFirstSeries_quasisymmetric p,liftFirstSeries_bounded p⟩

noncomputable def firstDifference (f : QSym) : Polynomial QSym := (prepend f).divX

theorem prepend_eq_firstDifference (f : QSym) :
    prepend f = Polynomial.C f + Polynomial.X * firstDifference f := by
  have he := Polynomial.X_mul_divX_add (prepend f)
  rw [prepend_constant,add_comm] at he
  exact he.symm

private theorem headAt_zero_index (k : ℕ) (t : ℕ →₀ ℕ) : headAt 0 k t = degreeHead k t := by
  unfold headAt
  have he : (shiftBy 0).toEmbedding = Function.Embedding.refl ℕ := by
    apply Function.Embedding.ext
    intro i
    change 0 + i = i
    exact Nat.zero_add i
  rw [he,embDomain_refl]
  rfl

private theorem firstDifference_liftFirst (p : Polynomial QSym) :
    firstDifference (liftFirst p) = p := by
  apply Polynomial.ext
  intro n
  rw [firstDifference,Polynomial.coeff_divX,prepend_coeff]
  apply Subtype.ext
  apply MvPowerSeries.ext
  intro d
  change MvPowerSeries.coeff (degreeHead (n+1) d) (liftFirstSeries p) =
    MvPowerSeries.coeff d (p.coeff n).1
  rw [← headAt_zero_index,liftFirstSeries_nonzero_head _ _ _ _ (by omega)]
  congr 2

theorem firstDifference_coeff (f : QSym) (k : ℕ) :
    (firstDifference f).coeff k = headQs f (k+1) := by
  rw [firstDifference,Polynomial.coeff_divX,prepend_coeff]

private theorem firstDifference_coeff_bound (f : QSym) (k : ℕ) :
    sizeBound ((firstDifference f).coeff k) ≤ sizeBound f - (k+1) := by
  rw [firstDifference_coeff]
  apply bound_le
  intro d hd
  change MvPowerSeries.coeff (degreeHead (k+1) d) f.1 = 0
  apply bound_spec
  rw [degreeHead_degree]
  omega

private theorem firstDifference_support_lt {f : QSym} {k : ℕ} (hk : k ∈ (firstDifference f).support) :
    sizeBound ((firstDifference f).coeff k) < sizeBound f := by
  have hb := firstDifference_coeff_bound f k
  have hf : 0 < sizeBound f := by
    by_contra hf
    have hz : ((firstDifference f).coeff k).1 = 0 := by
      rw [firstDifference_coeff]
      apply MvPowerSeries.ext
      intro d
      change MvPowerSeries.coeff (degreeHead (k+1) d) f.1 = MvPowerSeries.coeff d 0
      rw [map_zero]
      apply bound_spec
      rw [degreeHead_degree]
      omega
    exact (Polynomial.mem_support_iff.mp hk) (Subtype.ext hz)
  omega

private theorem firstDifference_equal_of_positive_coeff {f g : QSym}
    (h : firstDifference f = firstDifference g) {d : ℕ →₀ ℕ} (hd : d ≠ 0) :
    MvPowerSeries.coeff d f.1 = MvPowerSeries.coeff d g.1 := by
  obtain ⟨m,k,t,hk,rfl⟩ := headAt_exists hd
  have h₁ (p : QSym) : MvPowerSeries.coeff (headAt m k t) p.1 =
      MvPowerSeries.coeff (degreeHead k t) p.1 := by
    rw [headAt,← MvPowerSeries.coeff_killCompl,p.2.1 (shiftBy m)]
  rw [h₁ f,h₁ g]
  have he := congrArg (fun p : Polynomial QSym => MvPowerSeries.coeff t (p.coeff (k-1)).1) h
  simp only [firstDifference_coeff] at he
  have hk' : k-1+1=k := by omega
  rwa [hk'] at he

theorem eq_of_firstDifference_const {f g : QSym}
    (h : firstDifference f = firstDifference g)
    (hc : MvPowerSeries.coeff 0 f.1 = MvPowerSeries.coeff 0 g.1) : f = g := by
  apply Subtype.ext
  apply MvPowerSeries.ext
  intro d
  by_cases hd : d = 0
  · simpa [hd] using hc
  · exact firstDifference_equal_of_positive_coeff h hd

end D5.S3.Combinatorics.Graph.Coloring.BinaryTreeEnumerator

end

section

open Finsupp MvPowerSeries

namespace D5.S3.Combinatorics.Graph.Coloring.BinaryTreeEnumerator

private theorem prepend_scalar (r : ℚ) :
    prepend (algebraMap ℚ QSym r) = Polynomial.C (algebraMap ℚ QSym r) := by
  apply Polynomial.ext
  intro i
  by_cases hi : i = 0
  · subst i
    rw [prepend_constant,Polynomial.coeff_C_zero]
  · rw [prepend_coeff,Polynomial.coeff_C_of_ne_zero hi]
    apply Subtype.ext
    apply MvPowerSeries.ext
    intro d
    change MvPowerSeries.coeff (degreeHead i d) (MvPowerSeries.C r) =
      MvPowerSeries.coeff d 0
    rw [map_zero]
    apply MvPowerSeries.coeff_C_of_ne_zero
    intro h
    have he := congrArg (fun d : ℕ →₀ ℕ => d 0) h
    exact hi ((degreeHead_at_zero i d).symm.trans he)

private theorem firstDifference_scalar (r : ℚ) : firstDifference (algebraMap ℚ QSym r) = 0 := by
  rw [firstDifference,prepend_scalar,Polynomial.divX_C]

private theorem firstDifference_add (f g : QSym) :
    firstDifference (f+g) = firstDifference f + firstDifference g := by
  rw [firstDifference,map_add,Polynomial.divX_add]
  rfl

noncomputable def markComplement (f : QSym) : QSym :=
  algebraMap ℚ QSym (MvPowerSeries.coeff 0 f.1) +
    liftFirst (∑ j ∈ (firstDifference f).support.attach,
      (-Polynomial.X) ^ j.1 * prepend (markComplement ((firstDifference f).coeff j.1)))
termination_by sizeBound f
decreasing_by exact firstDifference_support_lt j.2

noncomputable def transformPoly (B : QSym → QSym) (p : Polynomial QSym) : Polynomial QSym :=
  ∑ j ∈ p.support, (-Polynomial.X)^j * prepend (B (p.coeff j))

theorem firstDifference_markComplement (f : QSym) :
    firstDifference (markComplement f) = transformPoly markComplement (firstDifference f) := by
  rw [markComplement,firstDifference_add,firstDifference_scalar,zero_add,firstDifference_liftFirst]
  exact Finset.sum_attach (firstDifference f).support
    (fun j : ℕ => (-Polynomial.X) ^ j * prepend (markComplement ((firstDifference f).coeff j)))

theorem constant_markComplement (f : QSym) :
    MvPowerSeries.coeff 0 (markComplement f).1 = MvPowerSeries.coeff 0 f.1 := by
  rw [markComplement]
  change MvPowerSeries.coeff 0 (MvPowerSeries.C (MvPowerSeries.coeff 0 f.1) +
    liftFirstSeries _) = _
  rw [map_add,liftFirstSeries_zero,add_zero]
  simp

private theorem markComplement_zero : markComplement 0 = 0 := by
  apply eq_of_firstDifference_const
  · rw [firstDifference_markComplement]
    have hz : firstDifference (0 : QSym) = 0 := by
      rw [firstDifference,map_zero,Polynomial.divX_zero]
    rw [hz]
    simp [transformPoly]
  · exact constant_markComplement 0

private theorem markComplement_scalar (r : ℚ) : markComplement (algebraMap ℚ QSym r) = algebraMap ℚ QSym r := by
  apply eq_of_firstDifference_const
  · rw [firstDifference_markComplement,firstDifference_scalar]
    simp [transformPoly]
  · exact constant_markComplement _

private theorem transformPoly_sum_on (B : QSym → QSym) (hz : B 0 = 0)
    (p : Polynomial QSym) {s : Finset ℕ} (hs : p.support ⊆ s) :
    transformPoly B p = ∑ j ∈ s, (-Polynomial.X)^j * prepend (B (p.coeff j)) := by
  unfold transformPoly
  apply Finset.sum_subset hs
  intro j _ h
  rw [Polynomial.notMem_support_iff.mp h,hz,map_zero,mul_zero]

private theorem markComplement_add (f g : QSym) :
    markComplement (f+g) = markComplement f + markComplement g := by
  classical
  generalize hn : max (sizeBound f) (sizeBound g) = n
  induction n using Nat.strong_induction_on generalizing f g with
  | h n ih =>
    apply eq_of_firstDifference_const
    · rw [firstDifference_markComplement,firstDifference_add f g,
        firstDifference_add,firstDifference_markComplement,firstDifference_markComplement]
      let p := firstDifference f
      let q := firstDifference g
      let s := p.support ∪ q.support
      have hp : p.support ⊆ s := Finset.subset_union_left
      have hq : q.support ⊆ s := Finset.subset_union_right
      have hsum : (p+q).support ⊆ s := Polynomial.support_add
      change transformPoly markComplement (p+q) =
        transformPoly markComplement p + transformPoly markComplement q
      rw [transformPoly_sum_on _ markComplement_zero _ hsum,
        transformPoly_sum_on _ markComplement_zero _ hp,
        transformPoly_sum_on _ markComplement_zero _ hq, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      have hpos : 0 < n := by
        rcases Finset.mem_union.mp hj with h | h
        · have hb := firstDifference_support_lt h
          have hl : sizeBound f ≤ n := hn ▸ le_max_left _ _
          omega
        · have hb := firstDifference_support_lt h
          have hl : sizeBound g ≤ n := hn ▸ le_max_right _ _
          omega
      have hb₁ : sizeBound (p.coeff j) ≤ sizeBound f - (j+1) :=
        firstDifference_coeff_bound f j
      have hb₂ : sizeBound (q.coeff j) ≤ sizeBound g - (j+1) :=
        firstDifference_coeff_bound g j
      have hlt : max (sizeBound (p.coeff j)) (sizeBound (q.coeff j)) < n := by omega
      rw [Polynomial.coeff_add, ih _ hlt (p.coeff j) (q.coeff j) rfl, map_add, mul_add]
    · rw [constant_markComplement]
      change MvPowerSeries.coeff 0 (f.1 + g.1) =
        MvPowerSeries.coeff 0 ((markComplement f).1 + (markComplement g).1)
      rw [map_add,map_add,constant_markComplement,constant_markComplement]

private theorem transformPoly_add (p q : Polynomial QSym) :
    transformPoly markComplement (p+q) = transformPoly markComplement p + transformPoly markComplement q := by
  classical
  let s := p.support ∪ q.support
  have hp : p.support ⊆ s := Finset.subset_union_left
  have hq : q.support ⊆ s := Finset.subset_union_right
  have hs : (p+q).support ⊆ s := Polynomial.support_add
  rw [transformPoly_sum_on _ markComplement_zero _ hs,
    transformPoly_sum_on _ markComplement_zero _ hp,
    transformPoly_sum_on _ markComplement_zero _ hq, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rw [Polynomial.coeff_add,markComplement_add,map_add,mul_add]

noncomputable def transformMarkHom : Polynomial QSym →+ Polynomial QSym where
  toFun := transformPoly markComplement
  map_zero' := by simp [transformPoly]
  map_add' := transformPoly_add

private theorem transformPoly_monomial (j : ℕ) (c : QSym) :
    transformPoly markComplement (Polynomial.monomial j c) =
      (-Polynomial.X)^j * prepend (markComplement c) := by
  rw [transformPoly_sum_on _ markComplement_zero _ (Polynomial.support_monomial_subset j c)]
  simp

theorem transformPoly_C (c : QSym) :
    transformPoly markComplement (Polynomial.C c) = prepend (markComplement c) := by
  rw [← Polynomial.monomial_zero_left,transformPoly_monomial,pow_zero,one_mul]

private theorem transformPoly_mul_of (p q : Polynomial QSym)
    (h : ∀ i ∈ p.support, ∀ j ∈ q.support,
      markComplement (p.coeff i * q.coeff j) =
        markComplement (p.coeff i) * markComplement (q.coeff j)) :
    transformPoly markComplement (p*q) =
      transformPoly markComplement p * transformPoly markComplement q := by
  classical
  have he : p*q = (∑ i ∈ p.support, Polynomial.monomial i (p.coeff i)) *
      (∑ j ∈ q.support, Polynomial.monomial j (q.coeff j)) :=
    congrArg₂ (· * ·) p.as_sum_support q.as_sum_support
  change transformMarkHom (p*q) = _
  rw [he,Finset.sum_mul]
  simp only [Finset.mul_sum,map_sum]
  unfold transformPoly
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  apply Finset.sum_congr rfl
  intro j hj
  change transformPoly markComplement (Polynomial.monomial i (p.coeff i) *
    Polynomial.monomial j (q.coeff j)) = _
  rw [Polynomial.monomial_mul_monomial,transformPoly_monomial,h i hi j hj,map_mul,pow_add]
  ring

private theorem markComplement_one : markComplement 1 = 1 := by
  simpa only [map_one] using markComplement_scalar 1

private theorem transformPoly_X_mul (p : Polynomial QSym) :
    transformPoly markComplement (Polynomial.X*p) =
      -Polynomial.X * transformPoly markComplement p := by
  have hx : (Polynomial.X : Polynomial QSym) = Polynomial.monomial 1 1 := rfl
  have he := transformPoly_mul_of (Polynomial.X : Polynomial QSym) p (by
    intro i hi j _
    have h₁ : i = 1 := by
      have h := Polynomial.support_monomial_subset (R := QSym) 1 1
      rw [hx] at hi
      simpa using h hi
    subst i
    simp [Polynomial.coeff_X,markComplement_one])
  have hphi : transformPoly markComplement (Polynomial.X : Polynomial QSym) = -Polynomial.X := by
    rw [hx,transformPoly_monomial,pow_one,markComplement_one,map_one,mul_one]
    rfl
  rw [hphi] at he
  exact he

private theorem firstDifference_mul (f g : QSym) :
    firstDifference (f*g) = Polynomial.C f * firstDifference g +
      Polynomial.C g * firstDifference f +
      Polynomial.X * (firstDifference f * firstDifference g) := by
  let : IsDomain QSym := NoZeroDivisors.to_isDomain QSym
  apply mul_left_cancel₀ (Polynomial.X_ne_zero (R := QSym))
  have hl : Polynomial.X * firstDifference (f*g) = prepend (f*g) - Polynomial.C (f*g) := by
    have hh := prepend_eq_firstDifference (f*g)
    rw [hh]
    ring
  rw [hl,map_mul,prepend_eq_firstDifference f,prepend_eq_firstDifference g, map_mul]
  ring

theorem transformPoly_prepend (f : QSym) :
    transformPoly markComplement (prepend f) = Polynomial.C (markComplement f) := by
  rw [prepend_eq_firstDifference f,transformPoly_add,transformPoly_C,
    transformPoly_X_mul,← firstDifference_markComplement,prepend_eq_firstDifference (markComplement f)]
  ring

private theorem markComplement_mul (f g : QSym) :
    markComplement (f*g) = markComplement f * markComplement g := by
  classical
  generalize hN : sizeBound f + sizeBound g = N
  induction N using Nat.strong_induction_on generalizing f g with
  | h N ih =>
    apply eq_of_firstDifference_const
    · let P := firstDifference f
      let Q := firstDifference g
      have hc {c : QSym} {i : ℕ} (hi : i ∈ (Polynomial.C c).support) : i = 0 := by
        by_contra h
        exact (Polynomial.mem_support_iff.mp hi) (Polynomial.coeff_C_of_ne_zero h)
      have h₁ : transformPoly markComplement (Polynomial.C f * Q) =
          prepend (markComplement f) * transformPoly markComplement Q := by
        rw [← transformPoly_C f]
        apply transformPoly_mul_of
        intro i hi j hj
        rw [hc hi,Polynomial.coeff_C_zero]
        have hlt := firstDifference_support_lt hj
        change sizeBound (Q.coeff j) < sizeBound g at hlt
        exact ih _ (by omega) f (Q.coeff j) rfl
      have h₂ : transformPoly markComplement (Polynomial.C g * P) =
          prepend (markComplement g) * transformPoly markComplement P := by
        rw [← transformPoly_C g]
        apply transformPoly_mul_of
        intro i hi j hj
        rw [hc hi,Polynomial.coeff_C_zero]
        have hlt := firstDifference_support_lt hj
        change sizeBound (P.coeff j) < sizeBound f at hlt
        exact ih _ (by omega) g (P.coeff j) rfl
      have h₃ : transformPoly markComplement (P*Q) =
          transformPoly markComplement P * transformPoly markComplement Q := by
        apply transformPoly_mul_of
        intro i hi j hj
        have hlt₁ := firstDifference_support_lt hi
        have hlt₂ := firstDifference_support_lt hj
        change sizeBound (P.coeff i) < sizeBound f at hlt₁
        change sizeBound (Q.coeff j) < sizeBound g at hlt₂
        exact ih _ (by omega) (P.coeff i) (Q.coeff j) rfl
      rw [firstDifference_markComplement, firstDifference_mul f g]
      change transformPoly markComplement
        (Polynomial.C f * Q + Polynomial.C g * P + Polynomial.X * (P*Q)) = _
      rw [transformPoly_add,transformPoly_add,h₁,h₂,transformPoly_X_mul,h₃]
      change prepend (markComplement f) * transformPoly markComplement (firstDifference g) +
        prepend (markComplement g) * transformPoly markComplement (firstDifference f) +
        -Polynomial.X * (transformPoly markComplement (firstDifference f) *
          transformPoly markComplement (firstDifference g)) = _
      rw [← firstDifference_markComplement f, ← firstDifference_markComplement g,
        firstDifference_mul, prepend_eq_firstDifference (markComplement f),
        prepend_eq_firstDifference (markComplement g)]
      ring
    · rw [constant_markComplement]
      change MvPowerSeries.coeff 0 (f.1 * g.1) =
        MvPowerSeries.coeff 0 ((markComplement f).1 * (markComplement g).1)
      have he (u v : MvPowerSeries ℕ ℚ) : MvPowerSeries.coeff 0 (u*v) =
          MvPowerSeries.coeff 0 u * MvPowerSeries.coeff 0 v := by
        simp only [MvPowerSeries.coeff_zero_eq_constantCoeff,map_mul]
      rw [he,he,constant_markComplement,constant_markComplement]

noncomputable def markComplementHom : QSym →+* QSym where
  toFun := markComplement
  map_zero' := markComplement_zero
  map_one' := markComplement_one
  map_add' := markComplement_add
  map_mul' := markComplement_mul

noncomputable def transformMarkRingHom : Polynomial QSym →+* Polynomial QSym where
  toFun := transformPoly markComplement
  map_zero' := by simp [transformPoly]
  map_one' := by
    change transformPoly markComplement (Polynomial.C 1) = 1
    rw [transformPoly_C,markComplement_one,map_one]
  map_add' := transformPoly_add
  map_mul' p q := transformPoly_mul_of p q (fun _ _ _ _ => markComplement_mul _ _)

private theorem transformMarkRingHom_X :
    transformMarkRingHom (Polynomial.X : Polynomial QSym) = -Polynomial.X := by
  change transformPoly markComplement (Polynomial.monomial 1 1) = _
  rw [transformPoly_monomial,pow_one,markComplement_one,map_one,mul_one]

private theorem transformMarkRingHom_monomial (i : ℕ) (c : QSym) :
    transformMarkRingHom (Polynomial.monomial i c) =
      (-Polynomial.X)^i * prepend (markComplement c) :=
  transformPoly_monomial i c

private theorem transformMark_twice_of (p : Polynomial QSym)
    (h : ∀ i ∈ p.support, markComplement (markComplement (p.coeff i)) = p.coeff i) :
    transformMarkRingHom (transformMarkRingHom p) = p := by
  calc
    transformMarkRingHom (transformMarkRingHom p) =
        ∑ i ∈ p.support, transformMarkRingHom
          (transformMarkRingHom (Polynomial.monomial i (p.coeff i))) := by
      conv_lhs => rw [p.as_sum_support]
      simp only [map_sum]
    _ = ∑ i ∈ p.support, Polynomial.monomial i (p.coeff i) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hx : transformMarkRingHom (-(Polynomial.X : Polynomial QSym)) = Polynomial.X := by
        calc
          _ = -transformMarkRingHom Polynomial.X := map_neg transformMarkRingHom _
          _ = _ := by
            rw [transformMarkRingHom_X]
            exact neg_neg (Polynomial.X : Polynomial QSym)
      rw [transformMarkRingHom_monomial,map_mul,map_pow,hx]
      have hE : transformMarkRingHom (prepend (markComplement (p.coeff i))) =
          Polynomial.C (markComplement (markComplement (p.coeff i))) :=
        transformPoly_prepend _
      rw [hE,h i hi,mul_comm,Polynomial.C_mul_X_pow_eq_monomial]
    _ = p := p.as_sum_support.symm

private theorem markComplement_twice (f : QSym) : markComplement (markComplement f) = f := by
  classical
  generalize hN : sizeBound f = N
  induction N using Nat.strong_induction_on generalizing f with
  | h N ih =>
    apply eq_of_firstDifference_const
    · rw [firstDifference_markComplement,firstDifference_markComplement]
      change transformMarkRingHom (transformMarkRingHom (firstDifference f)) = firstDifference f
      apply transformMark_twice_of
      intro i hi
      apply ih _ _ _ rfl
      exact (firstDifference_support_lt hi).trans_le hN.le
    · rw [constant_markComplement,constant_markComplement]

noncomputable def markComplementEquiv : QSym ≃+* QSym :=
  RingEquiv.ofBijective markComplementHom
    ⟨Function.Involutive.injective markComplement_twice, Function.Involutive.surjective markComplement_twice⟩

end D5.S3.Combinatorics.Graph.Coloring.BinaryTreeEnumerator

end
