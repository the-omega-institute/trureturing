/- GID: D5/S3/Combinatorics/Graph/Coloring/BinaryTreeEnumerator/ChildFactorization
   generality: G
   mirror-B: none(waiver:internal-proof-support)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Prime branch factors and recovery of their marks. -/

import Mathlib.Algebra.AffineMonoid.UniqueSums
import Mathlib.Algebra.GroupWithZero.Submonoid.CancelMulZero
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Push
import D5.S3.Combinatorics.Graph.Coloring.BinaryTreeEnumerator.FiniteFactorization

section

open Finsupp MvPowerSeries MvPolynomial

namespace D5.S3.Combinatorics.Graph.Coloring.BinaryTreeEnumerator

private theorem totalDegree_le_from_coeff {α : Type*} {p : MvPolynomial α ℚ} {n : ℕ}
    (h : ∀ d : α →₀ ℕ, n < d.degree → p.coeff d = 0) :
    p.totalDegree ≤ n := by
  apply Finset.sup_le
  intro d hd
  change d.degree ≤ n
  exact le_of_not_gt (fun hlt => (MvPolynomial.mem_support_iff.mp hd) (h d hlt))

private theorem window_degree_le_sizeBound (f : QSym) (n : ℕ) :
    (window n f).totalDegree ≤ sizeBound f := by
  apply totalDegree_le_from_coeff
  intro d hd
  change (windowFun n f).coeff d = _
  rw [window_coeff]
  apply bound_spec
  rwa [embDomain_eq_mapDomain, degree_mapDomain]

private theorem degree_killCompl_le {α β : Type*} (e : α ↪ β) (p : MvPolynomial β ℚ) :
    (MvPolynomial.killCompl e.injective p).totalDegree ≤ p.totalDegree := by
  apply totalDegree_le_from_coeff
  intro d hd
  rw [MvPolynomial.coeff_killCompl]
  by_contra h
  have hdeg := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr h)
  change (d.mapDomain e).degree ≤ p.totalDegree at hdeg
  rw [degree_mapDomain] at hdeg
  omega

noncomputable def assembleBounded {P : ∀ n, MvPolynomial (Fin n) ℚ}
    (hc : WindowCoherent P) {D : ℕ} (hb : ∀ n, (P n).totalDegree ≤ D) : QSym :=
  ⟨assembleSeries P, assembleSeries_quasisymmetric hc, ⟨D, fun d hd => by
    obtain ⟨n,x,hx⟩ := finite_support_in_window d
    rw [← hx, assembleSeries_coeff hc]
    by_contra h
    have hdeg := MvPolynomial.le_totalDegree (MvPolynomial.mem_support_iff.mpr h)
    change x.degree ≤ (P n).totalDegree at hdeg
    rw [← hx, embDomain_eq_mapDomain, degree_mapDomain] at hd
    exact (not_lt_of_ge (hdeg.trans (hb n))) hd⟩⟩

private theorem assembleBounded_window {P : ∀ n, MvPolynomial (Fin n) ℚ}
    (hc : WindowCoherent P) {D : ℕ} (hb : ∀ n, (P n).totalDegree ≤ D) (n : ℕ) :
    window n (assembleBounded hc hb) = P n := by
  apply MvPolynomial.ext
  intro d
  change (windowFun n (assembleBounded hc hb)).coeff d = _
  rw [window_coeff]
  exact assembleSeries_coeff hc d

private theorem dvd_of_eventually_window_dvd {p a : QSym} {k : ℕ}
    (hne : ∀ n ≥ k, window n p ≠ 0)
    (h : ∀ n ≥ k, window n p ∣ window n a) : p ∣ a := by
  classical
  let Q (n : ℕ) : MvPolynomial (Fin n) ℚ := if hn : k ≤ n then (h n hn).choose else 0
  have hQ (n : ℕ) (hn : k ≤ n) : window n p * Q n = window n a :=
    by simpa only [Q,dite_eq_left hn] using (h n hn).choose_spec.symm
  have hc (n m : ℕ) (hn : k ≤ n) (hm : k ≤ m) (e : Fin n ↪o Fin m)
      (_ : FixesInitial hn hm e) : MvPolynomial.killCompl e.injective (Q m) = Q n := by
    apply mul_left_cancel₀ (hne n hn)
    have hh := congrArg (MvPolynomial.killCompl e.injective) (hQ m hm)
    rw [map_mul, window_order_restrict, window_order_restrict] at hh
    exact hh.trans (hQ n hn).symm
  have ht : WindowCoherent (removePrefix k Q) := removePrefix_coherent hc
  have hdeg (n : ℕ) (hn : k ≤ n) : (Q n).totalDegree ≤ sizeBound a := by
    by_cases ha : window n a = 0
    · have hz : Q n = 0 :=
        (mul_eq_zero.mp ((hQ n hn).trans ha)).resolve_left (hne n hn)
      simp [hz]
    · exact (MvPolynomial.totalDegree_le_of_dvd_of_isDomain ⟨_, by rw [mul_comm,hQ n hn]⟩ ha)
        |>.trans (window_degree_le_sizeBound a n)
  have hb (n : ℕ) : (removePrefix k Q n).totalDegree ≤ sizeBound a :=
    (degree_killCompl_le _ _).trans (hdeg _ (Nat.le_add_right k n))
  refine ⟨assembleBounded ht hb, ?_⟩
  apply window_ext
  intro n
  rw [map_mul, assembleBounded_window ht hb]
  have hh := congrArg (MvPolynomial.killCompl (skipPrefix k n).injective)
    (hQ (k+n) (Nat.le_add_right k n))
  rw [map_mul,window_order_restrict,window_order_restrict] at hh
  exact hh.symm

theorem homogeneous_irreducible_prime {p : QSym} {d : ℕ}
    (hp : Irreducible p) (hhom : p.1.IsHomogeneous d) (hd : 0 < d) :
    Prime p := by
  obtain ⟨k,hirr⟩ := irreducible_window_eventually hp hhom hd
  have hne (n : ℕ) (hn : k ≤ n) := (hirr n hn).ne_zero
  refine ⟨hp.ne_zero,hp.not_isUnit,?_⟩
  intro a b hab
  by_cases ha : ∀ n ≥ k, window n p ∣ window n a
  · exact Or.inl (dvd_of_eventually_window_dvd hne ha)
  push Not at ha
  obtain ⟨j,hj,hnot⟩ := ha
  apply Or.inr
  apply dvd_of_eventually_window_dvd hne
  intro n hn
  let m := max j n
  have hm : k ≤ m := hj.trans (le_max_left _ _)
  have hprime := UniqueFactorizationMonoid.irreducible_iff_prime.mp (hirr m hm)
  have hh := map_dvd (window m) hab
  rw [map_mul] at hh
  have hbd : window m p ∣ window m b := by
    rcases hprime.dvd_mul.mp hh with ha' | hb'
    · exfalso
      apply hnot
      let e := Fin.castLEOrderEmb (le_max_left j n)
      have hc := map_dvd (MvPolynomial.killCompl e.injective) ha'
      rwa [window_order_restrict,window_order_restrict] at hc
    · exact hb'
  let e := Fin.castLEOrderEmb (le_max_right j n)
  have hc := map_dvd (MvPolynomial.killCompl e.injective) hbd
  rwa [window_order_restrict,window_order_restrict] at hc

end D5.S3.Combinatorics.Graph.Coloring.BinaryTreeEnumerator

end

section

open Finsupp MvPowerSeries MvPolynomial

namespace D5.S3.Combinatorics.Graph.Coloring.BinaryTreeEnumerator

private theorem cons_embed_fin (n k : ℕ) (d : Fin n →₀ ℕ) :
    (d.cons k).embDomain (Fin.valEmbedding (n := n+1)) =
      degreeHead k (d.embDomain Fin.valEmbedding) := by
  apply Finsupp.ext
  intro i
  by_cases hi : i < n+1
  · have he := Finsupp.embDomain_apply_self (M := ℕ) Fin.valEmbedding (d.cons k) ⟨i,hi⟩
    change ((d.cons k).embDomain Fin.valEmbedding) i = _ at he
    rw [he]
    cases i with
    | zero =>
      have hz : (Finsupp.embDomain ⟨Nat.succ,Nat.succ_injective⟩
          (d.embDomain Fin.valEmbedding)) 0 = 0 := by
        apply embDomain_of_notMem_range
        rintro ⟨j,hj⟩
        exact Nat.succ_ne_zero j hj
      simp [degreeHead,hz]
    | succ i =>
      have hj : i < n := by omega
      have hleft : (d.cons k) (⟨i, hj⟩ : Fin n).succ = d ⟨i,hj⟩ := by
        exact Finsupp.cons_succ ⟨i,hj⟩ k d
      change (d.cons k) (⟨i,hj⟩ : Fin n).succ = _
      rw [hleft]
      have hs : (Finsupp.embDomain ⟨Nat.succ,Nat.succ_injective⟩
          (d.embDomain Fin.valEmbedding)) i.succ = (d.embDomain Fin.valEmbedding) i :=
        Finsupp.embDomain_apply_self ⟨Nat.succ,Nat.succ_injective⟩ _ i
      rw [degreeHead,Finsupp.add_apply,Finsupp.single_eq_of_ne (Nat.succ_ne_zero i),zero_add,hs]
      symm
      exact Finsupp.embDomain_apply_self Fin.valEmbedding d ⟨i,hj⟩
  · have hleft : ((d.cons k).embDomain Fin.valEmbedding) i = 0 := by
      apply embDomain_of_notMem_range
      rintro ⟨j,rfl⟩
      exact hi j.isLt
    rw [hleft]
    have hpos : i ≠ 0 := by omega
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos
    have hs : (Finsupp.embDomain ⟨Nat.succ,Nat.succ_injective⟩
        (d.embDomain Fin.valEmbedding)) j.succ = (d.embDomain Fin.valEmbedding) j :=
      Finsupp.embDomain_apply_self ⟨Nat.succ,Nat.succ_injective⟩ _ j
    rw [degreeHead,Finsupp.add_apply,Finsupp.single_eq_of_ne (Nat.succ_ne_zero j),zero_add,hs]
    symm
    apply embDomain_of_notMem_range
    rintro ⟨j,rfl⟩
    exact hi (Nat.succ_lt_succ j.isLt)

private theorem window_prepend (f : QSym) (n : ℕ) :
    Polynomial.map (window n) (prepend f) =
      MvPolynomial.finSuccEquiv ℚ n (window (n+1) f) := by
  apply Polynomial.ext
  intro k
  apply MvPolynomial.ext
  intro d
  rw [Polynomial.coeff_map,prepend_coeff, MvPolynomial.finSuccEquiv_coeff_coeff]
  change (windowFun n (headQs f k)).coeff d =
    (windowFun (n+1) f).coeff (d.cons k)
  rw [window_coeff,window_coeff,cons_embed_fin]
  rfl

theorem irreducible_of_strict_root {t q : QSym}
    (ht : t ≠ 0) (hu : ¬IsUnit t) (hq : q ≠ 0)
    (hform : prepend t = Polynomial.C t + Polynomial.X * Polynomial.C q) :
    Irreducible t := by
  let : IsDomain QSym := NoZeroDivisors.to_isDomain QSym
  refine ⟨hu, ?_⟩
  intro a b he
  by_contra hh
  push Not at hh
  have hab : a*b ≠ 0 := he ▸ ht
  have ha := prepend_pos_of_nonunit (left_ne_zero_of_mul hab) hh.1
  have hb := prepend_pos_of_nonunit (right_ne_zero_of_mul hab) hh.2
  have hid := congrArg prepend he
  rw [map_mul] at hid
  have hdeg : (prepend t).natDegree = 1 := by
    rw [hform, Polynomial.natDegree_C_add, Polynomial.natDegree_mul
      Polynomial.X_ne_zero (Polynomial.C_ne_zero.mpr hq),
      Polynomial.natDegree_X, Polynomial.natDegree_C, add_zero]
  rw [hid, Polynomial.natDegree_mul
    (fun hz => by simp [hz] at ha)
    (fun hz => by simp [hz] at hb)] at hdeg
  omega

end D5.S3.Combinatorics.Graph.Coloring.BinaryTreeEnumerator

end

section

open Finsupp MvPowerSeries

namespace D5.S3.Combinatorics.Graph.Coloring.BinaryTreeEnumerator

private theorem match_prime_pairs {R : Type*} [CommMonoidWithZero R] [IsCancelMulZero R]
    {a b c d : R} (ha : Prime a) (_hb : Prime b) (hc : Prime c) (hd : Prime d)
    (he : a*b = c*d) :
    (Associated a c ∧ Associated b d) ∨ (Associated a d ∧ Associated b c) := by
  have had : a ∣ c*d := he ▸ dvd_mul_right a b
  rcases ha.dvd_mul.mp had with hac | had
  · have h := ha.associated_of_dvd hc hac
    obtain ⟨u,hu⟩ := h
    have hcancel : b = (u : R)*d := by
      apply mul_left_cancel₀ ha.ne_zero
      rwa [← mul_assoc,hu]
    refine Or.inl ⟨⟨u,hu⟩,?_⟩
    rw [hcancel]
    exact associated_unit_mul_left d u u.isUnit
  · have h := ha.associated_of_dvd hd had
    obtain ⟨u,hu⟩ := h
    have hcancel : b = (u : R)*c := by
      apply mul_left_cancel₀ ha.ne_zero
      rwa [← mul_assoc,hu,mul_comm d]
    refine Or.inr ⟨⟨u,hu⟩,?_⟩
    rw [hcancel]
    exact associated_unit_mul_left c u u.isUnit

private theorem associated_of_frequently_associated_windows {a b : QSym}
    (ha : a ≠ 0) (hb : b ≠ 0)
    (h : ∀ N : ℕ, ∃ n ≥ N, Associated (window n a) (window n b)) :
    Associated a b := by
  have lift {p q : QSym} (hp : p ≠ 0)
      (hd : ∀ N : ℕ, ∃ n ≥ N, window n p ∣ window n q) : p ∣ q := by
    obtain ⟨k,hne⟩ := window_eventually_ne_zero hp
    apply dvd_of_eventually_window_dvd hne
    intro n _
    obtain ⟨m,hm,hdiv⟩ := hd n
    let e := Fin.castLEOrderEmb hm
    have he := map_dvd (MvPolynomial.killCompl e.injective) hdiv
    rwa [window_order_restrict,window_order_restrict] at he
  exact associated_of_dvd_dvd
    (lift ha (fun N => ⟨(h N).choose,(h N).choose_spec.1,(h N).choose_spec.2.dvd⟩))
    (lift hb (fun N => ⟨(h N).choose,(h N).choose_spec.1,(h N).choose_spec.2.symm.dvd⟩))

noncomputable def childPoly (strict : Bool) (f : QSym) : Polynomial QSym :=
  if strict then Polynomial.C f else prepend f

private theorem child_window_constant (strict : Bool) (f : QSym) (n : ℕ) :
    Polynomial.constantCoeff (Polynomial.map (window n) (childPoly strict f)) = window n f := by
  change (Polynomial.map (window n) (childPoly strict f)).coeff 0 = _
  rw [Polynomial.coeff_map]
  cases strict with
  | false => simp [childPoly, prepend_constant]
  | true => simp [childPoly]

private theorem child_window_eventually_prime (strict : Bool) {p : QSym} {d : ℕ}
    (hp : Irreducible p) (hh : p.1.IsHomogeneous d) (hd : 0 < d) :
    ∃ k : ℕ, ∀ n ≥ k, Prime (Polynomial.map (window n) (childPoly strict p)) := by
  obtain ⟨k,hwin⟩ := irreducible_window_eventually hp hh hd
  refine ⟨k, fun n hn => ?_⟩
  cases strict with
  | true =>
    simpa [childPoly, Polynomial.map_C] using
      (Polynomial.prime_C_iff.mpr (UniqueFactorizationMonoid.irreducible_iff_prime.mp (hwin n hn)))
  | false =>
    rw [childPoly, ite_eq_right Bool.false_ne_true, window_prepend]
    exact (MulEquiv.prime_iff (MvPolynomial.finSuccEquiv ℚ n).toRingEquiv.toMulEquiv).mpr
      (UniqueFactorizationMonoid.irreducible_iff_prime.mp (hwin (n+1) (by omega)))

private theorem child_window_eventually_degree (strict : Bool) {p : QSym} (hp : Irreducible p) :
    ∃ k : ℕ, ∀ n ≥ k,
      ((Polynomial.map (window n) (childPoly strict p)).natDegree = 0 ↔ strict = true) := by
  cases strict with
  | true => exact ⟨0, fun n _ => by simp [childPoly]⟩
  | false =>
    have hpos := prepend_pos_of_nonunit hp.ne_zero hp.not_isUnit
    let r := (prepend p).natDegree
    have hlead : (prepend p).coeff r ≠ 0 :=
      Polynomial.leadingCoeff_ne_zero.mpr (fun h => by simp [h] at hpos)
    obtain ⟨k,hwin⟩ := window_eventually_ne_zero hlead
    refine ⟨k,fun n hn => ?_⟩
    simp only [childPoly, Bool.false_eq_true, ite_false, iff_false]
    have hcoeff : (Polynomial.map (window n) (prepend p)).coeff r ≠ 0 := by
      rw [Polynomial.coeff_map]
      exact hwin n hn
    exact Nat.ne_of_gt (hpos.trans_le (Polynomial.le_natDegree_of_ne_zero hcoeff))

structure ReconstructibleChild where
  weakStrict : Bool
  series : QSym
  size : ℕ
  positive : 0 < size
  homogeneous : series.1.IsHomogeneous size
  irreducible : Irreducible series

noncomputable def ReconstructibleChild.factor (a : ReconstructibleChild) : Polynomial QSym :=
  childPoly a.weakStrict a.series

private theorem ReconstructibleChild.eventually (a : ReconstructibleChild) :
    ∃ k : ℕ, ∀ n ≥ k,
      Prime (Polynomial.map (window n) a.factor) ∧
      ((Polynomial.map (window n) a.factor).natDegree = 0 ↔ a.weakStrict = true) := by
  obtain ⟨k,hk⟩ := child_window_eventually_prime a.weakStrict a.irreducible a.homogeneous a.positive
  obtain ⟨j,hj⟩ := child_window_eventually_degree a.weakStrict a.irreducible
  exact ⟨max k j,fun n hn => ⟨hk n (le_trans (le_max_left k j) hn),
    hj n (le_trans (le_max_right k j) hn)⟩⟩

private theorem ReconstructibleChild.associated_matches {a b : ReconstructibleChild}
    (h : ∀ N : ℕ, ∃ n ≥ N,
      Associated (Polynomial.map (window n) a.factor) (Polynomial.map (window n) b.factor)) :
    a.weakStrict = b.weakStrict ∧ Associated a.series b.series := by
  obtain ⟨ka,ha⟩ := a.eventually
  obtain ⟨kb,hb⟩ := b.eventually
  obtain ⟨n,hn,hwin⟩ := h (max ka kb)
  have ha' := (ha n (le_trans (le_max_left ka kb) hn)).2
  have hb' := (hb n (le_trans (le_max_right ka kb) hn)).2
  have hdegree := Polynomial.natDegree_eq_of_degree_eq (Polynomial.degree_eq_degree_of_associated hwin)
  have hmark : a.weakStrict = true ↔ b.weakStrict = true := by rw [← ha',← hb',hdegree]
  refine ⟨by cases ha0 : a.weakStrict <;> cases hb0 : b.weakStrict <;> simp_all, ?_⟩
  apply associated_of_frequently_associated_windows a.irreducible.ne_zero b.irreducible.ne_zero
  intro N
  obtain ⟨n,hn,hwin⟩ := h N
  refine ⟨n,hn,?_⟩
  have he := hwin.map (Polynomial.constantCoeff (R := MvPolynomial (Fin n) ℚ)).toMonoidHom
  change Associated (Polynomial.constantCoeff (Polynomial.map (window n) (childPoly a.weakStrict a.series)))
    (Polynomial.constantCoeff (Polynomial.map (window n) (childPoly b.weakStrict b.series))) at he
  rwa [child_window_constant,child_window_constant] at he

private theorem eventually_or_frequently {A B : ℕ → Prop} {K : ℕ}
    (h : ∀ n ≥ K, A n ∨ B n) :
    (∀ N : ℕ, ∃ n ≥ N, A n) ∨ (∀ N : ℕ, ∃ n ≥ N, B n) := by
  by_cases ha : ∀ N : ℕ, ∃ n ≥ N, A n
  · exact Or.inl ha
  push Not at ha
  obtain ⟨N,hN⟩ := ha
  apply Or.inr
  intro M
  let n := max (max N K) M
  have hNK : max N K ≤ n := le_max_left _ _
  have hnK : K ≤ n := (le_max_right N K).trans hNK
  have hnN : N ≤ n := (le_max_left N K).trans hNK
  exact ⟨n,le_max_right _ _,(h n hnK).resolve_left (hN n hnN)⟩

theorem recover_two_marked_factors (a b c d : ReconstructibleChild)
    (he : a.factor*b.factor = c.factor*d.factor) :
    ((a.weakStrict = c.weakStrict ∧ Associated a.series c.series) ∧
      (b.weakStrict = d.weakStrict ∧ Associated b.series d.series)) ∨
    ((a.weakStrict = d.weakStrict ∧ Associated a.series d.series) ∧
      (b.weakStrict = c.weakStrict ∧ Associated b.series c.series)) := by
  let matchWindow (x y : ReconstructibleChild) (n : ℕ) :=
    Associated (Polynomial.map (window n) x.factor) (Polynomial.map (window n) y.factor)
  obtain ⟨ka,ha⟩ := a.eventually
  obtain ⟨kb,hb⟩ := b.eventually
  obtain ⟨kc,hc⟩ := c.eventually
  obtain ⟨kd,hd⟩ := d.eventually
  let K := max (max ka kb) (max kc kd)
  have hwin (n : ℕ) (hn : K ≤ n) :
      (matchWindow a c n ∧ matchWindow b d n) ∨
        (matchWindow a d n ∧ matchWindow b c n) := by
    have h₁ : max ka kb ≤ n := (le_max_left _ _).trans hn
    have h₂ : max kc kd ≤ n := (le_max_right _ _).trans hn
    have hp := congrArg (Polynomial.map (window n)) he
    rw [Polynomial.map_mul,Polynomial.map_mul] at hp
    exact match_prime_pairs
      (ha n ((le_max_left _ _).trans h₁)).1
      (hb n ((le_max_right _ _).trans h₁)).1
      (hc n ((le_max_left _ _).trans h₂)).1
      (hd n ((le_max_right _ _).trans h₂)).1 hp
  rcases eventually_or_frequently hwin with h | h
  · exact Or.inl ⟨ReconstructibleChild.associated_matches (fun N =>
      ⟨(h N).choose,(h N).choose_spec.1,(h N).choose_spec.2.1⟩),
    ReconstructibleChild.associated_matches (fun N =>
      ⟨(h N).choose,(h N).choose_spec.1,(h N).choose_spec.2.2⟩)⟩
  · exact Or.inr ⟨ReconstructibleChild.associated_matches (fun N =>
      ⟨(h N).choose,(h N).choose_spec.1,(h N).choose_spec.2.1⟩),
    ReconstructibleChild.associated_matches (fun N =>
      ⟨(h N).choose,(h N).choose_spec.1,(h N).choose_spec.2.2⟩)⟩

end D5.S3.Combinatorics.Graph.Coloring.BinaryTreeEnumerator

end
