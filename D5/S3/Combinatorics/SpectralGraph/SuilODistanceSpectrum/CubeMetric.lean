/- GID: D5/S3/Combinatorics/SpectralGraph/SuilODistanceSpectrum/CubeMetric
   generality: G
   mirror-B: none(waiver:private-consumed-implementation-described-at-endpoint)
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Shortest paths, sign moments and distance spectrum of a punctured cube. -/

module

import all D5.S3.Combinatorics.SpectralGraph.SuilODistanceSpectrum.AffineLayers
import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.Metric
import Mathlib.Data.Finset.CastCard
import Mathlib.Data.Fintype.BigOperators
import Mathlib.InformationTheory.Hamming
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Shortest paths, sign moments and distance spectrum of a punctured cube -/

open Finset

namespace D5.S3.Combinatorics.SpectralGraph.SuilODistanceSpectrum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def cube (ι : Type*) [Fintype ι] : SimpleGraph (ι → Bool) where
  Adj x y := hammingDist x y = 1
  symm := ⟨fun _ _ h => (hammingDist_comm _ _).trans h⟩
  loopless := ⟨by intro x; simp⟩

def survivors (deleted : Set (ι → Bool)) := {x : ι → Bool // x ∉ deleted}

def survivingCube (deleted : Set (ι → Bool)) : SimpleGraph (survivors deleted) :=
  (cube ι).comap Subtype.val

theorem update_reduces (x y : ι → Bool) (i : ι) (hi : x i ≠ y i) :
    hammingDist (Function.update x i (y i)) y + 1 = hammingDist x y := by
  have he :
      (univ.filter fun j => Function.update x i (y i) j ≠ y j) =
        (univ.filter fun j => x j ≠ y j).erase i := by
    ext j
    by_cases h : j = i
    · subst j
      simp
    · simp [h]
  simp only [hammingDist, he]
  exact card_erase_add_one (mem_filter.mpr ⟨mem_univ _, hi⟩)

theorem update_adj (x y : ι → Bool) (i : ι) (hi : x i ≠ y i) :
    hammingDist x (Function.update x i (y i)) = 1 := by
  have he : (univ.filter fun j => x j ≠ Function.update x i (y i) j) = {i} := by
    ext j
    by_cases h : j = i
    · subst j
      simp [hi]
    · simp [h]
  simp [hammingDist, he]

omit [Fintype ι] in
theorem update_ne (x y : ι → Bool) {i j : ι} (hij : i ≠ j) (hi : x i ≠ y i) :
    Function.update x i (y i) ≠ Function.update x j (y j) := by
  intro h
  have he := congrFun h i
  exact hi (by simpa [Function.update_of_ne hij] using he.symm)

theorem survivingCube_walk (deleted : Set (ι → Bool))
    (hsep : ∀ x ∈ deleted, ∀ y ∈ deleted, x ≠ y → 3 ≤ hammingDist x y)
    (x y : survivors deleted) :
    ∃ p : (survivingCube deleted).Walk x y, p.length = hammingDist x.val y.val := by
  generalize hk : hammingDist x.val y.val = k
  induction k using Nat.strong_induction_on generalizing x with
  | h k ih =>
    rcases k with _ | k
    · have hxy : x = y := Subtype.ext (hammingDist_eq_zero.mp hk)
      subst x
      exact ⟨.nil, rfl⟩
    cases k with
    | zero =>
      exact ⟨.cons hk .nil, rfl⟩
    | succ k =>
      have htwo : 1 < (univ.filter fun i => x.val i ≠ y.val i).card := by
        change 1 < hammingDist x.val y.val
        omega
      obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.mp htwo
      have hi' := (mem_filter.mp hi).2
      have hj' := (mem_filter.mp hj).2
      have hadj_i := update_adj x.val y.val i hi'
      have hadj_j := update_adj x.val y.val j hj'
      have hchoose : ∃ a : ι, x.val a ≠ y.val a ∧
          Function.update x.val a (y.val a) ∉ deleted := by
        by_cases h : Function.update x.val i (y.val i) ∈ deleted
        · refine ⟨j, hj', fun h' => ?_⟩
          have hge := hsep _ h _ h' (update_ne x.val y.val hij hi')
          have hle := hammingDist_triangle_left
            (Function.update x.val i (y.val i)) (Function.update x.val j (y.val j)) x.val
          omega
        · exact ⟨i, hi', h⟩
      obtain ⟨a, ha, hgood⟩ := hchoose
      let z : survivors deleted := ⟨Function.update x.val a (y.val a), hgood⟩
      have hz : hammingDist z.val y.val + 1 = k + 2 := by
        have h := update_reduces x.val y.val a ha
        change hammingDist (Function.update x.val a (y.val a)) y.val + 1 = _
        omega
      obtain ⟨p, hp⟩ := ih (hammingDist z.val y.val) (by omega) z rfl
      refine ⟨.cons (show (survivingCube deleted).Adj x z from update_adj x.val y.val a ha) p, ?_⟩
      simp only [SimpleGraph.Walk.length_cons, hp]
      omega

omit [DecidableEq ι] in
theorem walk_hamming_le (deleted : Set (ι → Bool)) {x y : survivors deleted}
    (p : (survivingCube deleted).Walk x y) : hammingDist x.val y.val ≤ p.length := by
  induction p with
  | nil => simp
  | @cons v w u h p ih =>
    have he : hammingDist v.val w.val = 1 := h
    have ht := hammingDist_triangle v.val w.val u.val
    rw [SimpleGraph.Walk.length_cons]
    omega

theorem survivingCube_connected (deleted : Set (ι → Bool)) [Nonempty (survivors deleted)]
    (hsep : ∀ x ∈ deleted, ∀ y ∈ deleted, x ≠ y → 3 ≤ hammingDist x y) :
    (survivingCube deleted).Connected :=
  ⟨fun x y => let ⟨p, _⟩ := survivingCube_walk deleted hsep x y; ⟨p⟩⟩

theorem survivingCube_dist (deleted : Set (ι → Bool))
    (hsep : ∀ x ∈ deleted, ∀ y ∈ deleted, x ≠ y → 3 ≤ hammingDist x y)
    (x y : survivors deleted) :
    (survivingCube deleted).dist x y = hammingDist x.val y.val := by
  obtain ⟨p, hp⟩ := survivingCube_walk deleted hsep x y
  obtain ⟨q, hq⟩ := (show (survivingCube deleted).Reachable x y from ⟨p⟩).exists_walk_length_eq_dist
  exact le_antisymm (hp ▸ SimpleGraph.dist_le p) (hq ▸ walk_hamming_le deleted q)

end D5.S3.Combinatorics.SpectralGraph.SuilODistanceSpectrum

open Matrix Polynomial Finset

namespace D5.S3.Combinatorics.SpectralGraph.SuilODistanceSpectrum

variable {V ι : Type*} [Fintype V] [Fintype ι] [DecidableEq V] [DecidableEq ι]

noncomputable def signColumns (H : Matrix V ι ℝ) : Matrix V (Option ι) ℝ :=
  fun x j => j.elim 1 (H x)

noncomputable def signedRows (d : ℝ) (H : Matrix V ι ℝ) : Matrix (Option ι) V ℝ :=
  fun j x => j.elim (d / 2) (fun i => -H x i / 2)

omit [Fintype V] [DecidableEq V] [DecidableEq ι] in
theorem sign_factor_apply (H : Matrix V ι ℝ) (d : ℝ) (x y : V) :
    (signColumns H * signedRows d H) x y = (d - ∑ i, H x i * H y i) / 2 := by
  simp only [Matrix.mul_apply, Fintype.sum_option, signColumns, signedRows, Option.elim_none,
    Option.elim_some, one_mul, sub_div]
  congr 1
  simp only [div_eq_mul_inv, neg_mul, mul_neg, ← mul_assoc, ← Finset.sum_mul,
    Finset.sum_neg_distrib]

noncomputable def rankCol (n d t u : ℝ) : Option ι → ℝ :=
  fun j => j.elim ((d * n + (n - u)) / 2) (fun _ => -t / 2)

noncomputable def rankRow (n d t u : ℝ) : Option ι → ℝ :=
  fun j => j.elim 1 (fun _ => d * t / (d * n + (n - u)))

omit [DecidableEq V] in
theorem compressed_eq (H : Matrix V ι ℝ) (t u : ℝ)
    (hcol : ∀ i, ∑ x, H x i = t)
    (hgram : ∀ i j, ∑ x, H x i * H x j =
      (if i = j then (Fintype.card V : ℝ) - u else 0) + u)
    (hrel : (Fintype.card ι : ℝ) * t ^ 2 =
      ((Fintype.card ι : ℝ) * Fintype.card V + ((Fintype.card V : ℝ) - u)) * u)
    (ha : (Fintype.card ι : ℝ) * Fintype.card V + ((Fintype.card V : ℝ) - u) ≠ 0) :
    signedRows (Fintype.card ι : ℝ) H * signColumns H =
      vecMulVec (rankCol (Fintype.card V : ℝ) (Fintype.card ι : ℝ) t u)
        (rankRow (Fintype.card V : ℝ) (Fintype.card ι : ℝ) t u) -
        Matrix.scalar (Option ι) (((Fintype.card V : ℝ) - u) / 2) := by
  have hcorner : -t / 2 * ((Fintype.card ι : ℝ) * t /
      ((Fintype.card ι : ℝ) * Fintype.card V + ((Fintype.card V : ℝ) - u))) = -u / 2 := by
    apply (eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)).mpr
    field_simp
    nlinarith only [hrel]
  ext i j
  cases i <;> cases j
  · simp [Matrix.mul_apply, signColumns, signedRows, vecMulVec_apply, rankCol, rankRow, scalar_apply]
    ring
  · simp only [Matrix.mul_apply, signColumns, signedRows, Option.elim_some, Option.elim_none,
      ← Finset.mul_sum, hcol, Matrix.sub_apply, vecMulVec_apply, rankCol, rankRow, scalar_apply, diagonal_apply,
      reduceCtorEq, ↓reduceIte, sub_zero]
    field_simp
  · simp only [Matrix.mul_apply, signColumns, signedRows, Option.elim_some, Option.elim_none,
      mul_one, div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_neg_distrib, hcol, Matrix.sub_apply,
      vecMulVec_apply, rankCol, rankRow, scalar_apply, diagonal_apply, reduceCtorEq, ↓reduceIte, sub_zero]
  · simp only [Matrix.mul_apply, signColumns, signedRows, Option.elim_some,
      Matrix.sub_apply, vecMulVec_apply, rankCol, rankRow, scalar_apply, diagonal_apply, Option.some.injEq,
      hcorner]
    conv_lhs =>
      enter [2, x]
      rw [div_mul_eq_mul_div, neg_mul, div_eq_mul_inv]
    rw [← Finset.sum_mul, Finset.sum_neg_distrib, hgram]
    split <;> ring

omit [DecidableEq ι] [DecidableEq V] in
theorem rank_dot (t u : ℝ)
    (hrel : (Fintype.card ι : ℝ) * t ^ 2 =
      ((Fintype.card ι : ℝ) * Fintype.card V + ((Fintype.card V : ℝ) - u)) * u)
    (ha : (Fintype.card ι : ℝ) * Fintype.card V + ((Fintype.card V : ℝ) - u) ≠ 0) :
    rankCol (ι := ι) (Fintype.card V : ℝ) (Fintype.card ι : ℝ) t u ⬝ᵥ
      rankRow (Fintype.card V : ℝ) (Fintype.card ι : ℝ) t u =
        ((Fintype.card ι : ℝ) + 1) * (((Fintype.card V : ℝ) - u) / 2) := by
  simp only [dotProduct, Fintype.sum_option, rankCol, rankRow, Option.elim_none, Option.elim_some,
    mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcorner : -t / 2 * ((Fintype.card ι : ℝ) * t /
      ((Fintype.card ι : ℝ) * Fintype.card V + ((Fintype.card V : ℝ) - u))) = -u / 2 := by
    apply (eq_div_iff (by norm_num : (2 : ℝ) ≠ 0)).mpr
    field_simp
    nlinarith only [hrel]
  rw [hcorner]
  ring

theorem sign_charpoly (H : Matrix V ι ℝ) (t u : ℝ)
    (hcol : ∀ i, ∑ x, H x i = t)
    (hgram : ∀ i j, ∑ x, H x i * H x j =
      (if i = j then (Fintype.card V : ℝ) - u else 0) + u)
    (hrel : (Fintype.card ι : ℝ) * t ^ 2 =
      ((Fintype.card ι : ℝ) * Fintype.card V + ((Fintype.card V : ℝ) - u)) * u)
    (hpos : u < (Fintype.card V : ℝ))
    (hcard : Fintype.card ι + 1 ≤ Fintype.card V) :
    (signColumns H * signedRows (Fintype.card ι : ℝ) H).charpoly =
      X ^ (Fintype.card V - (Fintype.card ι + 1)) *
        ((X + C (((Fintype.card V : ℝ) - u) / 2)) ^ Fintype.card ι *
          (X - C ((Fintype.card ι : ℝ) * (((Fintype.card V : ℝ) - u) / 2)))) := by
  have ha : (Fintype.card ι : ℝ) * Fintype.card V + ((Fintype.card V : ℝ) - u) ≠ 0 := by
    positivity
  rw [Matrix.charpoly_mul_comm_of_le _ _ (by simpa using hcard),
    compressed_eq H t u hcol hgram hrel ha, Matrix.charpoly_sub_scalar,
    Matrix.charpoly_vecMulVec, rank_dot (V := V) t u hrel ha]
  simp only [Fintype.card_option, Nat.add_sub_cancel, Polynomial.sub_comp,
    Polynomial.pow_comp, Polynomial.X_comp, Polynomial.smul_eq_C_mul,
    Polynomial.mul_comp, Polynomial.C_comp]
  rw [pow_succ]
  congr 1
  rw [mul_comm (C _), ← mul_sub]
  congr 1
  rw [add_sub_assoc, ← C_sub, sub_eq_add_neg X, ← C_neg]
  congr 2
  ring

theorem sign_spectrum (H : Matrix V ι ℝ) (t u : ℝ)
    (hcol : ∀ i, ∑ x, H x i = t)
    (hgram : ∀ i j, ∑ x, H x i * H x j =
      (if i = j then (Fintype.card V : ℝ) - u else 0) + u)
    (hrel : (Fintype.card ι : ℝ) * t ^ 2 =
      ((Fintype.card ι : ℝ) * Fintype.card V + ((Fintype.card V : ℝ) - u)) * u)
    (hpos : u < (Fintype.card V : ℝ))
    (hcard : Fintype.card ι + 1 < Fintype.card V) (hd : 0 < Fintype.card ι) :
    spectrum ℝ (signColumns H * signedRows (Fintype.card ι : ℝ) H) =
      {0, -(((Fintype.card V : ℝ) - u) / 2),
        (Fintype.card ι : ℝ) * (((Fintype.card V : ℝ) - u) / 2)} := by
  ext s
  rw [Matrix.mem_spectrum_iff_isRoot_charpoly, sign_charpoly H t u hcol hgram hrel hpos hcard.le]
  have hp : Fintype.card V - (Fintype.card ι + 1) ≠ 0 := by omega
  simp only [Polynomial.IsRoot, eval_mul, eval_pow, eval_X, eval_add, eval_sub, eval_C,
    mul_eq_zero, Set.mem_insert_iff, Set.mem_singleton_iff]
  rw [pow_eq_zero_iff hp, pow_eq_zero_iff hd.ne', add_eq_zero_iff_eq_neg, sub_eq_zero]

end D5.S3.Combinatorics.SpectralGraph.SuilODistanceSpectrum

open Matrix Polynomial Finset

namespace D5.S3.Combinatorics.SpectralGraph.SuilODistanceSpectrum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

noncomputable def sign (b : Bool) : ℝ := if b then -1 else 1

noncomputable def cubeSigns (deleted : Set (ι → Bool)) : Matrix (survivors deleted) ι ℝ :=
  fun x i => sign (x.val i)

noncomputable def realDistanceMatrix {V : Type*} (G : SimpleGraph V) : Matrix V V ℝ :=
  fun x y => G.dist x y

omit [DecidableEq ι] in
theorem sum_indicator (x y : ι → Bool) :
    (∑ i, if x i ≠ y i then (1 : ℝ) else 0) = hammingDist x y := by
  rw [hammingDist, ← Finset.sum_filter]
  simp

theorem realDistanceMatrix_eq_signFactor (deleted : Set (ι → Bool)) [Fintype (survivors deleted)]
    (hsep : ∀ x ∈ deleted, ∀ y ∈ deleted, x ≠ y → 3 ≤ hammingDist x y) :
    realDistanceMatrix (survivingCube deleted) =
      signColumns (cubeSigns deleted) * signedRows (Fintype.card ι : ℝ) (cubeSigns deleted) := by
  ext x y
  rw [sign_factor_apply]
  change ((survivingCube deleted).dist x y : ℝ) =
    ((Fintype.card ι : ℝ) - ∑ i, sign (x.val i) * sign (y.val i)) / 2
  rw [survivingCube_dist deleted hsep]
  have hsum : (∑ i, sign (x.val i) * sign (y.val i)) =
      (Fintype.card ι : ℝ) - 2 * hammingDist x.val y.val := by
    rw [← sum_indicator]
    have hd : (Fintype.card ι : ℝ) = ∑ _ : ι, (1 : ℝ) := by simp
    rw [hd, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by
      cases x.val i <;> cases y.val i <;> norm_num [sign]
  rw [hsum]
  ring

noncomputable def transmission {V : Type*} [Fintype V] (G : SimpleGraph V) (x : V) : ℝ :=
  ∑ y, realDistanceMatrix G x y

theorem survivingCube_transmission (deleted : Set (ι → Bool)) [Fintype (survivors deleted)]
    (hsep : ∀ x ∈ deleted, ∀ y ∈ deleted, x ≠ y → 3 ≤ hammingDist x y)
    (t : ℝ) (hcol : ∀ i, ∑ y, cubeSigns deleted y i = t) (x : survivors deleted) :
    transmission (survivingCube deleted) x =
      ((Fintype.card ι : ℝ) * Fintype.card (survivors deleted) -
        t * ∑ i, cubeSigns deleted x i) / 2 := by
  unfold transmission
  rw [realDistanceMatrix_eq_signFactor deleted hsep]
  simp_rw [sign_factor_apply]
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Finset.sum_comm, mul_comm (Fintype.card (survivors deleted) : ℝ)]
  simp_rw [← Finset.mul_sum, hcol, ← Finset.sum_mul]
  rw [mul_comm _ t]

theorem survivingCube_exact (deleted : Set (ι → Bool)) [Fintype (survivors deleted)]
    [DecidableEq (survivors deleted)] [Nonempty (survivors deleted)]
    (hsep : ∀ x ∈ deleted, ∀ y ∈ deleted, x ≠ y → 3 ≤ hammingDist x y)
    (t u : ℝ)
    (hcol : ∀ i, ∑ x, cubeSigns deleted x i = t)
    (hgram : ∀ i j, ∑ x, cubeSigns deleted x i * cubeSigns deleted x j =
      (if i = j then ((Fintype.card (survivors deleted) : ℕ) : ℝ) - u else 0) + u)
    (hrel : (Fintype.card ι : ℝ) * t ^ 2 =
      ((Fintype.card ι : ℝ) * Fintype.card (survivors deleted) +
        ((Fintype.card (survivors deleted) : ℝ) - u)) * u)
    (hpos : u < (Fintype.card (survivors deleted) : ℝ))
    (hcard : Fintype.card ι + 1 < Fintype.card (survivors deleted))
    (hd : 0 < Fintype.card ι)
    (ht : t ≠ 0) (x y : survivors deleted)
    (hxy : (∑ i, cubeSigns deleted x i) ≠ ∑ i, cubeSigns deleted y i) :
    let D := realDistanceMatrix (survivingCube deleted)
    let c := ((Fintype.card (survivors deleted) : ℝ) - u) / 2
    (survivingCube deleted).Connected ∧
      D.charpoly = X ^ (Fintype.card (survivors deleted) - (Fintype.card ι + 1)) *
        ((X + C c) ^ Fintype.card ι * (X - C ((Fintype.card ι : ℝ) * c))) ∧
      spectrum ℝ D = {0, -c, (Fintype.card ι : ℝ) * c} ∧
      transmission (survivingCube deleted) x ≠ transmission (survivingCube deleted) y := by
  dsimp only
  refine ⟨survivingCube_connected deleted hsep, ?_, ?_, ?_⟩
  · rw [realDistanceMatrix_eq_signFactor deleted hsep]
    exact sign_charpoly _ t u hcol hgram hrel hpos hcard.le
  · rw [realDistanceMatrix_eq_signFactor deleted hsep]
    exact sign_spectrum _ t u hcol hgram hrel hpos hcard hd
  · rw [survivingCube_transmission deleted hsep t hcol,
      survivingCube_transmission deleted hsep t hcol]
    intro he
    apply hxy
    apply mul_left_cancel₀ ht
    linarith only [he]

end D5.S3.Combinatorics.SpectralGraph.SuilODistanceSpectrum

open Finset

namespace D5.S3.Combinatorics.SpectralGraph.SuilODistanceSpectrum

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem rowSign_weight (x : ι → Bool) :
    (∑ i, sign (x i)) = (Fintype.card ι : ℝ) - 2 * (support x).card := by
  have h : (∑ i, if x i then (1 : ℝ) else 0) = (support x).card := by
    rw [support, ← Finset.sum_filter]
    simp
  rw [← h]
  have hd : (Fintype.card ι : ℝ) = ∑ _ : ι, (1 : ℝ) := by simp
  rw [hd, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by cases x i <;> norm_num [sign]

theorem sign_sq (a : Bool) : sign a * sign a = 1 := by
  cases a <;> norm_num [sign]

def flipAt (i : ι) : Equiv.Perm (ι → Bool) :=
  Function.Involutive.toPerm (f := fun x => Function.update x i (!(x i))) fun x => by
    funext j
    by_cases h : j = i
    · subst j
      simp
    · simp [h]

theorem sign_not (a : Bool) : sign (!a) = -sign a := by
  cases a <;> norm_num [sign]

theorem full_column_zero (i : ι) : ∑ x : ι → Bool, sign (x i) = 0 := by
  have h := Equiv.sum_comp (flipAt i) (fun x => sign (x i))
  change (∑ x : ι → Bool, sign (Function.update x i (!(x i)) i)) = _ at h
  simp only [Function.update_self, sign_not, Finset.sum_neg_distrib] at h
  linarith only [h]

theorem full_pair_zero {i j : ι} (hij : i ≠ j) :
    ∑ x : ι → Bool, sign (x i) * sign (x j) = 0 := by
  have h := Equiv.sum_comp (flipAt i) (fun x => sign (x i) * sign (x j))
  change (∑ x : ι → Bool, sign (Function.update x i (!(x i)) i) *
    sign (Function.update x i (!(x i)) j)) = _ at h
  simp only [Function.update_self, Function.update_of_ne hij.symm, sign_not, neg_mul,
    Finset.sum_neg_distrib] at h
  linarith only [h]

def wordPerm (e : Equiv.Perm ι) : Equiv.Perm (ι → Bool) where
  toFun x := x ∘ e
  invFun x := x ∘ e.symm
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

omit [Fintype ι] [DecidableEq ι] in
theorem reindex_word_sum
    (S : Finset (ι → Bool)) (e : Equiv.Perm ι)
    (he : ∀ x, x ∘ e ∈ S ↔ x ∈ S) (f : (ι → Bool) → ℝ) :
    (∑ x ∈ S, f (x ∘ e)) = ∑ x ∈ S, f x := by
  apply Finset.sum_bij (fun x _ => x ∘ e)
  · exact fun x hx => (he x).mpr hx
  · intro a _ b _ h
    exact (wordPerm e).injective h
  · intro b hb
    refine ⟨(wordPerm e).symm b, ?_, (wordPerm e).apply_symm_apply b⟩
    apply (he _).mp
    change (wordPerm e) ((wordPerm e).symm b) ∈ S
    simpa only [(wordPerm e).apply_symm_apply b] using hb
  · intros
    rfl

theorem row_pair_sum (x : ι → Bool) :
    (∑ i, ∑ j, if i = j then 0 else sign (x i) * sign (x j)) =
      (∑ i, sign (x i)) ^ 2 - (Fintype.card ι : ℝ) := by
  have hsplit : ∀ i j, (if i = j then (0 : ℝ) else sign (x i) * sign (x j)) =
      sign (x i) * sign (x j) - (if i = j then 1 else 0) := by
    intro i j
    by_cases h : i = j
    · subst j
      simp [sign_sq]
    · simp [h]
  simp_rw [hsplit, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [pow_two]
  simp

theorem uniform_layer_moments
    (S : Finset (ι → Bool)) (w : ℕ)
    (hw : ∀ x ∈ S, (support x).card = w)
    (hpair : ∀ i j i' j' : ι, i ≠ j → i' ≠ j' → ∃ e : Equiv.Perm ι,
      e i = i' ∧ e j = j' ∧ ∀ x, x ∘ e ∈ S ↔ x ∈ S)
    (hcard : 1 < Fintype.card ι) :
    (∀ i, (Fintype.card ι : ℝ) * (∑ x ∈ S, sign (x i)) =
      S.card * ((Fintype.card ι : ℝ) - 2 * w)) ∧
    (∀ i j, i ≠ j →
      (Fintype.card ι : ℝ) * ((Fintype.card ι : ℝ) - 1) *
        (∑ x ∈ S, sign (x i) * sign (x j)) =
      S.card * (((Fintype.card ι : ℝ) - 2 * w)^2 - Fintype.card ι)) := by
  have hcol : ∀ i i' : ι, ∑ x ∈ S, sign (x i) = ∑ x ∈ S, sign (x i') := by
    intro i i'
    obtain ⟨j, hj⟩ := Fintype.exists_ne_of_one_lt_card hcard i
    obtain ⟨j', hj'⟩ := Fintype.exists_ne_of_one_lt_card hcard i'
    obtain ⟨e, hei, _, he⟩ := hpair i j i' j' hj.symm hj'.symm
    simpa only [Function.comp_apply, hei] using (reindex_word_sum S e he (fun x => sign (x i))).symm
  have hoff : ∀ i j i' j' : ι, i ≠ j → i' ≠ j' →
      ∑ x ∈ S, sign (x i) * sign (x j) = ∑ x ∈ S, sign (x i') * sign (x j') := by
    intro i j i' j' hij hij'
    obtain ⟨e, hei, hej, he⟩ := hpair i j i' j' hij hij'
    simpa only [Function.comp_apply, hei, hej] using
      (reindex_word_sum S e he (fun x => sign (x i) * sign (x j))).symm
  constructor
  · intro i
    calc
      _ = ∑ k : ι, ∑ x ∈ S, sign (x k) := by
        simp_rw [hcol _ i]
        simp [nsmul_eq_mul]
      _ = _ := by
        rw [Finset.sum_comm]
        simp_rw [rowSign_weight]
        rw [Finset.sum_congr rfl (fun x hx => by rw [hw x hx])]
        simp [nsmul_eq_mul, mul_sub]
  · intro i j hij
    let p := ∑ x ∈ S, sign (x i) * sign (x j)
    have hcast : ((Fintype.card ι - 1 : ℕ) : ℝ) = Fintype.card ι - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_one]
    have hcount (k : ι) : (∑ l : ι, if k = l then 0 else p) =
        ((Fintype.card ι : ℝ) - 1) * p := by
      have h : (∑ l : ι, if k = l then (0 : ℝ) else p) =
          ∑ l ∈ (univ : Finset ι).erase k, p := by
        rw [← Finset.filter_ne']
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro l _
        by_cases hkl : k = l <;> simp [hkl, eq_comm]
      rw [h, Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem (mem_univ _),
        Finset.card_univ, hcast]
    calc
      _ = ∑ k : ι, ∑ l : ι, if k = l then 0 else
          ∑ x ∈ S, sign (x k) * sign (x l) := by
        have h (k l : ι) :
            (if k = l then 0 else ∑ x ∈ S, sign (x k) * sign (x l)) =
              if k = l then 0 else p := by
          split
          · rfl
          · exact hoff k l i j ‹k ≠ l› hij
        simp_rw [h, hcount]
        simp [p, nsmul_eq_mul, mul_assoc]
      _ = ∑ x ∈ S, ∑ k : ι, ∑ l : ι,
          if k = l then 0 else sign (x k) * sign (x l) := by
        have h (k l : ι) : (if k = l then 0 else ∑ x ∈ S, sign (x k) * sign (x l)) =
            ∑ x ∈ S, if k = l then 0 else sign (x k) * sign (x l) := by split <;> simp_all
        simp_rw [h, Finset.sum_comm (s := (univ : Finset ι)) (t := S)]
      _ = _ := by
        simp_rw [row_pair_sum, rowSign_weight]
        rw [Finset.sum_congr rfl (fun x hx => by rw [hw x hx])]
        simp [nsmul_eq_mul, mul_sub]

end D5.S3.Combinatorics.SpectralGraph.SuilODistanceSpectrum
