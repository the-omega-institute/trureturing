/- GID: D5/S3/Combinatorics/Graph/Coloring/BinaryTreeEnumerator/Grading
   generality: G
   mirror-B: none(waiver:internal-proof-support)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The total grading and finite alphabet truncations. -/

import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.RingTheory.MvPowerSeries.Rename
import Mathlib.RingTheory.UniqueFactorizationDomain.Defs
import Mathlib.Tactic.Push
import D5.S3.Combinatorics.Graph.Coloring.BinaryTreeEnumerator.Series
import D5.S3.Combinatorics.Graph.Coloring.BinaryTreeEnumerator.PolynomialAlgebra

section

open Finsupp MvPowerSeries Polynomial

namespace D5.S3.Combinatorics.Graph.Coloring.BinaryTreeEnumerator

theorem bound_spec (f : QSym) (d : ℕ →₀ ℕ) (h : sizeBound f < d.degree) :
    MvPowerSeries.coeff d f.1 = 0 := by
  classical
  exact Nat.find_spec f.2.2 d h

theorem bound_le (f : QSym) (n : ℕ)
    (hn : ∀ d : ℕ →₀ ℕ, n < d.degree → MvPowerSeries.coeff d f.1 = 0) :
    sizeBound f ≤ n := by
  classical
  exact Nat.find_min' f.2.2 hn

private theorem upper_component_nonzero {f : QSym} (hf : f ≠ 0) :
    homogeneousComponent (sizeBound f) f.1 ≠ 0 := by
  intro he
  have hzero (d : ℕ →₀ ℕ) (hd : sizeBound f = d.degree) :
      MvPowerSeries.coeff d f.1 = 0 := by
    have hc := congrArg (MvPowerSeries.coeff d) he
    simpa [coeff_homogeneousComponent, hd] using hc
  by_cases hz : sizeBound f = 0
  · apply hf
    apply Subtype.ext
    apply MvPowerSeries.ext
    intro d
    change MvPowerSeries.coeff d f.1 = MvPowerSeries.coeff d 0
    rw [map_zero]
    by_cases hd : sizeBound f = d.degree
    · exact hzero d hd
    · exact bound_spec f d (by omega)
  have hle := bound_le f (sizeBound f - 1) (fun d hd => by
    by_cases he : sizeBound f = d.degree
    · exact hzero d he
    · exact bound_spec f d (by omega))
  omega

private theorem component_mul_top (f g : QSym) :
    homogeneousComponent (sizeBound f + sizeBound g) (f * g : QSym).1 =
      homogeneousComponent (sizeBound f) f.1 * homogeneousComponent (sizeBound g) g.1 := by
  apply MvPowerSeries.ext
  intro d
  by_cases hd : d.degree = sizeBound f + sizeBound g
  · rw [coeff_homogeneousComponent, ite_eq_left hd]
    change MvPowerSeries.coeff d (f.1 * g.1) = _
    rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
    apply Finset.sum_congr rfl
    intro ij hij
    simp only [coeff_homogeneousComponent]
    have hsum := congrArg (Finsupp.degree (R := ℕ)) (Finset.HasAntidiagonal.mem_antidiagonal.mp hij)
    rw [map_add, hd] at hsum
    by_cases hi : ij.1.degree = sizeBound f
    · have hj : ij.2.degree = sizeBound g := by omega
      simp [hi,hj]
    by_cases hg : sizeBound f < ij.1.degree
    · simp [hi,bound_spec f _ hg]
    · have hj : sizeBound g < ij.2.degree := by omega
      simp [hi,bound_spec g _ hj]
  · rw [coeff_homogeneousComponent, ite_eq_right hd]
    symm
    exact MvPowerSeries.IsHomogeneous.coeff_eq_zero
      (MvPowerSeries.IsHomogeneous.mul
        (isHomogeneous_homogeneousComponent f.1 (sizeBound f))
        (isHomogeneous_homogeneousComponent g.1 (sizeBound g))) hd

private theorem sizeBound_mul {f g : QSym} (hf : f ≠ 0) (hg : g ≠ 0) :
    sizeBound (f * g) = sizeBound f + sizeBound g := by
  have hle : sizeBound (f * g) ≤ sizeBound f + sizeBound g := by
    apply bound_le
    intro d hd
    change MvPowerSeries.coeff d (f.1 * g.1) = 0
    rw [MvPowerSeries.coeff_mul]
    apply Finset.sum_eq_zero
    intro ij hij
    have hsum := congrArg (Finsupp.degree (R := ℕ)) (Finset.HasAntidiagonal.mem_antidiagonal.mp hij)
    rw [map_add] at hsum
    by_cases hi : sizeBound f < ij.1.degree
    · rw [bound_spec f _ hi, zero_mul]
    · rw [bound_spec g _ (by omega), mul_zero]
  have hcomponent : homogeneousComponent (sizeBound f + sizeBound g) (f*g : QSym).1 ≠ 0 := by
    rw [component_mul_top]
    exact mul_ne_zero (upper_component_nonzero hf) (upper_component_nonzero hg)
  by_contra h
  apply hcomponent
  apply MvPowerSeries.ext
  intro d
  rw [coeff_homogeneousComponent, map_zero]
  split_ifs with hd
  · exact bound_spec (f*g) d (by omega)
  · rfl

theorem sizeBound_of_homogeneous {f : QSym} {n : ℕ}
    (hf : f ≠ 0) (hh : f.1.IsHomogeneous n) : sizeBound f = n := by
  have hle : sizeBound f ≤ n := bound_le f n fun d hd =>
    MvPowerSeries.IsHomogeneous.coeff_eq_zero hh hd.ne'
  by_contra hn
  apply hf
  apply Subtype.ext
  apply MvPowerSeries.ext
  intro d
  change MvPowerSeries.coeff d f.1 = MvPowerSeries.coeff d 0
  rw [map_zero]
  by_cases hd : d.degree = n
  · exact bound_spec f d (by omega)
  · exact MvPowerSeries.IsHomogeneous.coeff_eq_zero hh hd

private theorem isUnit_of_bound_zero {f : QSym} (hf : f ≠ 0) (h : sizeBound f = 0) :
    IsUnit f := by
  let a := MvPowerSeries.coeff (0 : ℕ →₀ ℕ) f.1
  have he : f = algebraMap ℚ QSym a := by
    apply Subtype.ext
    apply MvPowerSeries.ext
    intro d
    change MvPowerSeries.coeff d f.1 = MvPowerSeries.coeff d (MvPowerSeries.C a)
    by_cases hd : d = 0
    · subst d
      simp [a]
    · rw [MvPowerSeries.coeff_C_of_ne_zero hd]
      apply bound_spec
      rw [h]
      exact Nat.pos_of_ne_zero (fun hz => hd ((Finsupp.degree_eq_zero_iff d).mp hz))
  rw [he]
  apply IsUnit.map
  exact isUnit_iff_ne_zero.mpr (fun ha => hf (by simp [he,ha]))

private theorem bound_le_of_dvd {f g : QSym} (hg : g ≠ 0) (h : f ∣ g) :
    sizeBound f ≤ sizeBound g := by
  obtain ⟨a, rfl⟩ := h
  rw [sizeBound_mul (left_ne_zero_of_mul hg) (right_ne_zero_of_mul hg)]
  omega

theorem prepend_pos_of_nonunit {f : QSym} (hf : f ≠ 0) (hu : ¬IsUnit f) :
    0 < (prepend f).natDegree := by
  apply prepend_natDegree_pos
  by_contra hc
  push Not at hc
  have hb := bound_le f 0 fun d hd => hc d (fun h => by simp [h] at hd)
  exact hu (isUnit_of_bound_zero hf (by omega))

private theorem headQs_homogeneous {f : QSym} {n k : ℕ} (hf : f.1.IsHomogeneous n) :
    (headQs f k).1.IsHomogeneous (n-k) := by
  intro d hd
  change MvPowerSeries.coeff (degreeHead k d) f.1 ≠ 0 at hd
  have he := hf hd
  change Finsupp.weight (fun _ : ℕ => (1 : ℕ)) (degreeHead k d) = n at he
  change Finsupp.weight (fun _ : ℕ => (1 : ℕ)) d = n-k
  rw [← Finsupp.degree_eq_weight_one, degreeHead_degree] at he
  rw [← Finsupp.degree_eq_weight_one]
  omega

private theorem coeff_prepend_bound {f : QSym} {n k : ℕ} (hf : f.1.IsHomogeneous n) :
    sizeBound ((prepend f).coeff k) ≤ n-k := by
  rw [prepend_coeff]
  apply bound_le
  intro d hd
  exact MvPowerSeries.IsHomogeneous.coeff_eq_zero (headQs_homogeneous hf) hd.ne'

private theorem wellFoundedQSymDivisibility : WfDvdMonoid QSym := by
  classical
  let rank (f : QSym) : WithTop ℕ := if f = 0 then ⊤ else ↑(sizeBound f)
  refine Subrelation.wf (r := InvImage (· < ·) rank) ?_ (InvImage.wf _ wellFounded_lt)
  intro a b hab
  obtain ⟨ha,q,hqu,he⟩ := hab
  change rank a < rank b
  by_cases hb : b = 0
  · simp [rank,ha,hb]
  have hq : q ≠ 0 := by intro h; apply hb; simp [he,h]
  have hqsize : 0 < sizeBound q := by
    by_contra h
    exact hqu (isUnit_of_bound_zero hq (by omega))
  have hbsize : sizeBound b = sizeBound a + sizeBound q := by
    rw [he, sizeBound_mul ha hq]
  simp only [rank, ite_eq_right ha, ite_eq_right hb]
  change (↑(sizeBound a) : WithTop ℕ) < ↑(sizeBound b)
  exact WithTop.coe_lt_coe.mpr (by omega : sizeBound a < sizeBound b)

private theorem sizeBound_one : sizeBound (1 : QSym) = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply bound_le
  intro d hd
  have hn : d ≠ 0 := fun h => by simp [h] at hd
  change MvPowerSeries.coeff d (1 : MvPowerSeries ℕ ℚ) = 0
  simp [MvPowerSeries.coeff_one,hn]

theorem not_unit_of_positive_bound {f : QSym} (hf : 0 < sizeBound f) : ¬IsUnit f := by
  intro hu
  obtain ⟨g,hg⟩ := hu.exists_right_inv
  have hf0 : f ≠ 0 := fun e => by simp [e] at hg
  have hg0 : g ≠ 0 := fun e => by simp [e] at hg
  have he := sizeBound_mul hf0 hg0
  rw [hg, sizeBound_one] at he
  omega

theorem irreducible_of_qsym_mixed_root {t p w : QSym} {N M : ℕ}
    (ht : t ≠ 0) (htd : 0 < sizeBound t)
    (hp : Prime p) (hP : p.1.IsHomogeneous N) (_hN : 0 < N)
    (hw : w ≠ 0) (hW : w.1.IsHomogeneous M) (hM : 0 < M) (horder : M ≤ N)
    (hform : prepend t = Polynomial.C t + Polynomial.X * Polynomial.C p * prepend w) :
    Irreducible t := by
  let : WfDvdMonoid QSym := wellFoundedQSymDivisibility
  let : IsDomain QSym := NoZeroDivisors.to_isDomain QSym
  have hpdegree := sizeBound_of_homogeneous hp.ne_zero hP
  have hwdegree := sizeBound_of_homogeneous hw hW
  have hposP := prepend_pos_of_nonunit hp.ne_zero hp.not_isUnit
  have hposW := prepend_pos_of_nonunit hw (not_unit_of_positive_bound (hwdegree ▸ hM))
  have hl {a : QSym} {m : ℕ} (ha : a ≠ 0) (hA : a.1.IsHomogeneous m)
      (hm : m ≤ N)
      (hpos : 0 < (prepend a).natDegree) : ¬p ∣ (prepend a).leadingCoeff := by
    intro hd
    have hne : (prepend a).leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr
      (fun h => by have hh := prepend_constant a; rw [h, Polynomial.coeff_zero] at hh; exact ha hh.symm)
    have hb := coeff_prepend_bound (k := (prepend a).natDegree) hA
    have hle := bound_le_of_dvd hne hd
    change sizeBound p ≤ sizeBound ((prepend a).coeff (prepend a).natDegree) at hle
    omega
  have hleadP := hl hp.ne_zero hP le_rfl hposP
  apply irreducible_of_mixed_root prepend prepend_constant hp ht
    (not_unit_of_positive_bound htd) hform ⟨(prepend p).natDegree, hleadP⟩
    (hl hw hW horder hposW)
  intro a b hab hua hub
  rw [hab] at ht
  exact ⟨prepend_pos_of_nonunit (left_ne_zero_of_mul ht) hua,
    prepend_pos_of_nonunit (right_ne_zero_of_mul ht) hub⟩

end D5.S3.Combinatorics.Graph.Coloring.BinaryTreeEnumerator

end

section

open Finsupp MvPowerSeries

namespace D5.S3.Combinatorics.Graph.Coloring.BinaryTreeEnumerator

noncomputable def windowFun (n : ℕ) (f : QSym) : MvPolynomial (Fin n) ℚ :=
  truncTotal (sizeBound f + 1) (killCompl Fin.valEmbedding f.1)

theorem window_coeff (n : ℕ) (f : QSym) (d : Fin n →₀ ℕ) :
    (windowFun n f).coeff d = coeff (d.embDomain Fin.valEmbedding) f.1 := by
  rw [windowFun, coeff_truncTotal_eq_ite, coeff_killCompl]
  split_ifs with h
  · rfl
  · symm
    apply bound_spec
    rw [embDomain_eq_mapDomain, degree_mapDomain]
    omega

private theorem window_to_series (n : ℕ) (f : QSym) :
    (windowFun n f : MvPowerSeries (Fin n) ℚ) = killCompl Fin.valEmbedding f.1 := by
  apply MvPowerSeries.ext
  intro d
  rw [MvPolynomial.coeff_coe, coeff_killCompl, window_coeff]

noncomputable def window (n : ℕ) : QSym →+* MvPolynomial (Fin n) ℚ where
  toFun := windowFun n
  map_zero' := by
    apply MvPolynomial.coe_injective
    rw [window_to_series, MvPolynomial.coe_zero]
    exact map_zero (killCompl Fin.valEmbedding)
  map_one' := by
    apply MvPolynomial.coe_injective
    rw [window_to_series, MvPolynomial.coe_one]
    exact map_one (killCompl Fin.valEmbedding)
  map_add' f g := by
    apply MvPolynomial.coe_injective
    rw [window_to_series, MvPolynomial.coe_add, window_to_series, window_to_series]
    exact map_add (killCompl Fin.valEmbedding) f.1 g.1
  map_mul' f g := by
    apply MvPolynomial.coe_injective
    rw [window_to_series, MvPolynomial.coe_mul, window_to_series, window_to_series]
    exact map_mul (killCompl Fin.valEmbedding) f.1 g.1

private theorem window_restrict {n m : ℕ} (hnm : n ≤ m) (f : QSym) :
    MvPolynomial.killCompl (Fin.castLEEmb hnm).injective (window m f) = window n f := by
  apply MvPolynomial.ext
  intro d
  rw [MvPolynomial.coeff_killCompl]
  change (windowFun m f).coeff _ = (windowFun n f).coeff _
  rw [window_coeff, window_coeff]
  simp only [← embDomain_eq_mapDomain, ← embDomain_trans_apply]
  rfl

theorem window_homogeneous (k : ℕ) {n : ℕ} {f : QSym}
    (hf : f.1.IsHomogeneous n) : (window k f).IsHomogeneous n := by
  intro d hd
  change (windowFun k f).coeff d ≠ 0 at hd
  rw [window_coeff] at hd
  have hw := hf hd
  change Finsupp.weight (fun _ : ℕ => (1 : ℕ)) (d.embDomain Fin.valEmbedding) = n at hw
  rw [← Finsupp.degree_eq_weight_one, embDomain_eq_mapDomain, degree_mapDomain] at hw
  change (Finsupp.weight (fun _ : Fin k => (1 : ℕ))) d = n
  rwa [← Finsupp.degree_eq_weight_one]

theorem finite_support_in_window (d : ℕ →₀ ℕ) :
    ∃ n : ℕ, ∃ e : Fin n →₀ ℕ, e.embDomain Fin.valEmbedding = d := by
  classical
  let n := d.support.sup id + 1
  refine ⟨n, ?_⟩
  apply (mem_range_embDomain_iff Fin.valEmbedding d).mpr
  intro i hi
  have hle : i ≤ d.support.sup id := Finset.le_sup (f := id) hi
  exact ⟨⟨i, by dsimp [n]; omega⟩,rfl⟩

theorem window_eventually_ne_zero {f : QSym} (hf : f ≠ 0) :
    ∃ n : ℕ, ∀ m ≥ n, window m f ≠ 0 := by
  have hcoef : ∃ d, coeff d f.1 ≠ 0 := by
    by_contra h
    push Not at h
    apply hf
    apply Subtype.ext
    apply MvPowerSeries.ext
    intro d
    change coeff d f.1 = coeff d 0
    rw [map_zero]
    exact h d
  obtain ⟨d,hd⟩ := hcoef
  obtain ⟨n,s,hs⟩ := finite_support_in_window d
  have hne : window n f ≠ 0 := by
    intro hz
    change windowFun n f = 0 at hz
    have he := window_coeff n f s
    rw [hz, hs] at he
    change (0 : ℚ) = coeff d f.1 at he
    exact hd he.symm
  refine ⟨n, fun m hm hz => hne ?_⟩
  rw [← window_restrict hm, hz, map_zero]

def extendWindowOrder {n m : ℕ} (e : Fin n ↪o Fin m) : ℕ ↪o ℕ := by
  let f (i : ℕ) := if h : i < n then (e ⟨i,h⟩).val else m+(i-n)
  refine OrderEmbedding.ofStrictMono f ?_
  intro a b hab
  by_cases hb : b < n
  · have ha : a < n := hab.trans hb
    simp only [f,dite_eq_left ha,dite_eq_left hb]
    exact Fin.lt_def.mp
      (e.strictMono (show (⟨a,ha⟩ : Fin n) < ⟨b,hb⟩ from hab))
  · by_cases ha : a < n
    · simpa only [f,dite_eq_left ha,dite_eq_right hb] using
        (show (e ⟨a,ha⟩).val < m + (b-n) by have h := (e ⟨a,ha⟩).isLt; omega)
    · simp only [f,dite_eq_right ha,dite_eq_right hb]
      omega

private theorem extendWindowOrder_apply {n m : ℕ} (e : Fin n ↪o Fin m) (i : Fin n) :
    extendWindowOrder e i = (e i).val := by
  change (if h : i.val < n then (e ⟨i.val,h⟩).val else m+(i.val-n)) = _
  rw [dite_eq_left i.isLt]

theorem window_order_restrict {n m : ℕ} (e : Fin n ↪o Fin m) (f : QSym) :
    MvPolynomial.killCompl e.injective (window m f) = window n f := by
  apply MvPolynomial.ext
  intro d
  rw [MvPolynomial.coeff_killCompl]
  change (windowFun m f).coeff _ = (windowFun n f).coeff _
  rw [window_coeff, window_coeff]
  change coeff ((d.mapDomain e.toEmbedding).embDomain Fin.valEmbedding) f.1 = _
  rw [← embDomain_eq_mapDomain, ← embDomain_trans_apply]
  have he : e.toEmbedding.trans Fin.valEmbedding =
      (Fin.valEmbedding (n := n)).trans (extendWindowOrder e).toEmbedding := by
    apply Function.Embedding.ext
    intro i
    exact (extendWindowOrder_apply e i).symm
  rw [he, embDomain_trans_apply, ← coeff_killCompl, f.2.1 (extendWindowOrder e)]

end D5.S3.Combinatorics.Graph.Coloring.BinaryTreeEnumerator

end
