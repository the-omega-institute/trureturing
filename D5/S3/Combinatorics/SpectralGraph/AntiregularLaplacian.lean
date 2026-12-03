/- GID: D5/S3/Combinatorics/SpectralGraph/AntiregularLaplacian
   generality: I
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/AntiregularLaplacian
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The explicit antiregular Laplacian spectrum and nonvanishing at the retained root. -/

module

public import Mathlib.Combinatorics.SimpleGraph.LapMatrix
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

/-!
# Antiregular bases for Aguilar's twin-graph conjecture

The degree and Laplacian data for the cone-complement sequence are used
in the construction for arXiv:1911.06398v1, §III.
-/

namespace D5.S3.Combinatorics.SpectralGraph.Aguilar

open Finset Matrix

/-- Each vertex after the first was introduced as a cone vertex.
Its initial edges survive exactly an even number of complementations. -/
def antiregular (k : ℕ) : SimpleGraph (Fin k) :=
  SimpleGraph.fromRel fun i j => i.val < j.val ∧ (k - j.val - 1) % 2 = 0

instance (k : ℕ) : DecidableRel (antiregular k).Adj := by
  unfold antiregular
  infer_instance

private theorem adj_lt {k : ℕ} {i j : Fin k} (h : i.val < j.val) :
    (antiregular k).Adj i j ↔ (k - j.val - 1) % 2 = 0 := by
  rw [antiregular, SimpleGraph.fromRel_adj]
  have hij : i ≠ j := fun e => (Nat.ne_of_lt h) (congrArg Fin.val e)
  simp [hij, h, Nat.not_lt_of_ge (Nat.le_of_lt h)]

private theorem adj_last {k : ℕ} (i : Fin k) :
    (antiregular (k+1)).Adj i.castSucc (Fin.last k) := by
  rw [adj_lt (by simp)]
  simp

private theorem adj_old {k : ℕ} (i j : Fin k) :
    (antiregular (k+1)).Adj i.castSucc j.castSucc ↔
      (antiregular k)ᶜ.Adj i j := by
  rw [SimpleGraph.compl_adj]
  rcases lt_trichotomy i.val j.val with h | h | h
  · rw [adj_lt (i := i.castSucc) (j := j.castSucc) h, adj_lt h]
    have hij : i ≠ j := fun e => (Nat.ne_of_lt h) (congrArg Fin.val e)
    simp only [Fin.val_castSucc]
    omega
  · have e : i = j := Fin.ext h
    subst j
    simp
  · rw [SimpleGraph.adj_comm _ i.castSucc j.castSucc,
        SimpleGraph.adj_comm _ i j,
        adj_lt (i := j.castSucc) (j := i.castSucc) h, adj_lt h]
    have hij : i ≠ j := fun e => (Nat.ne_of_gt h) (congrArg Fin.val e)
    simp only [Fin.val_castSucc]
    omega

theorem connected (k : ℕ) : (antiregular (k+1)).Connected := by
  apply (SimpleGraph.connected_iff_exists_forall_reachable _).mpr
  refine ⟨Fin.last k, ?_⟩
  intro w
  induction w using Fin.lastCases with
  | last => exact .rfl
  | cast i => exact (adj_last i).symm.reachable

private theorem degree_sum {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (v : V) :
    G.degree v = ∑ w : V, if G.Adj v w then 1 else 0 := by
  simpa only [Nat.cast_id] using (G.degree_eq_sum_if_adj (R := ℕ) v)

private theorem degree_last (k : ℕ) :
    (antiregular (k+1)).degree (Fin.last k) = k := by
  rw [degree_sum, Fin.sum_univ_castSucc]
  simp [SimpleGraph.adj_comm _ (Fin.last k), adj_last]

private theorem degree_old {k : ℕ} (i : Fin k) :
    (antiregular (k+1)).degree i.castSucc = k - (antiregular k).degree i := by
  rw [degree_sum, Fin.sum_univ_castSucc]
  simp only [adj_last, ite_true, adj_old]
  rw [← degree_sum, SimpleGraph.degree_compl, Fintype.card_fin]
  have h := (antiregular k).degree_lt_card_verts i
  simp only [Fintype.card_fin] at h
  omega

theorem root_degree (n : ℕ) :
    (antiregular (n+2)).degree (0 : Fin (n+2)) = (n+2)/2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    have h := degree_old (0 : Fin (n+2))
    change (antiregular (n+2+1)).degree 0 = _ at h
    rw [h, ih]
    omega

theorem degree_pos (n : ℕ) (i : Fin (n+2)) :
    0 < (antiregular (n+2)).degree i := by
  induction i using Fin.lastCases with
  | last => rw [degree_last]; omega
  | cast i => exact (adj_last i).degree_pos_left

/-- Deleting the retained root leaves exactly one vertex of each degree
from 1 through k-1. -/
theorem nonroot_degree_unique (n : ℕ) (d : ℕ) :
    (1 ≤ d ∧ d < n+2) ↔
      ∃! i : Fin (n+2), i ≠ 0 ∧ (antiregular (n+2)).degree i = d := by
  refine ⟨?_, ?_⟩
  · induction n generalizing d with
    | zero =>
      intro h
      have hd (i : Fin 2) : (antiregular 2).degree i = 1 := by
        fin_cases i <;> decide
      simp only [hd]
      refine ⟨1, ⟨by decide, by omega⟩, ?_⟩
      intro i hi
      fin_cases i <;> simp_all
    | succ n ih =>
      intro hd
      have hdeg (j : Fin (n+2)) := degree_old j
      have hlast := degree_last (n+2)
      have hzero (j : Fin (n+2)) : j.castSucc = 0 ↔ j = 0 := by
        constructor
        · intro e
          exact Fin.ext (congrArg (fun i : Fin (n+3) => i.val) e)
        · rintro rfl
          rfl
      by_cases h : d = n+2
      · refine ⟨Fin.last (n+2), ⟨fun e => by have he := congrArg Fin.val e; simp only [Fin.val_last, Fin.val_zero] at he; omega, hlast.trans h.symm⟩, ?_⟩
        intro j hj
        induction j using Fin.lastCases with
        | last => rfl
        | cast j =>
          have hp := degree_pos n j
          have hj' := hj.2
          rw [hdeg] at hj'
          omega
      · obtain ⟨i, ⟨hi, hid⟩, hui⟩ := ih (n+2-d) (by omega)
        refine ⟨i.castSucc, ⟨fun e => hi ((hzero i).mp e), ?_⟩, ?_⟩
        · rw [hdeg, hid]
          omega
        · intro j hj
          induction j using Fin.lastCases with
          | last => exact (h (hj.2.symm.trans hlast)).elim
          | cast j =>
            have hj' := hj.2
            rw [hdeg] at hj'
            have hjlt := (antiregular (n+2)).degree_lt_card_verts j
            simp only [Fintype.card_fin] at hjlt
            exact congrArg Fin.castSucc
              (hui j ⟨fun e => hj.1 ((hzero j).mpr e), by omega⟩)
  · rintro ⟨i, ⟨_, hi⟩, _⟩
    have hp := degree_pos n i
    have ht := (antiregular (n+2)).degree_lt_card_verts i
    simp only [Fintype.card_fin] at ht
    omega

/-- For index zero take the constant vector. For positive index j take ones
on the older vertices, -j at j, and zeros on all later vertices. -/
private def mode {k : ℕ} (j i : Fin k) : ℝ :=
  if j.val = 0 then 1
  else if i.val < j.val then 1
  else if i = j then -(j.val : ℝ) else 0

/-- The eigenvalue follows the reflection imposed by each complement and cone. -/
private def eigenvalue {k : ℕ} (j : Fin k) : ℕ :=
  if j.val = 0 then 0
  else if (k-j.val-1) % 2 = 0 then k-(k-j.val-1)/2 else (k-j.val)/2

private theorem mode_root {k : ℕ} (j : Fin (k+1)) : mode j 0 = 1 := by
  unfold mode
  by_cases h : j.val = 0
  · simp [h]
  · simp [h, Nat.pos_of_ne_zero h]

private theorem mode_cast {k : ℕ} (j i : Fin k) :
    mode j.castSucc i.castSucc = mode j i := by
  simp [mode]

private theorem mode_at_last {k : ℕ} (j : Fin k) (hj : j.val ≠ 0) :
    mode j.castSucc (Fin.last k) = 0 := by
  have he : Fin.last k ≠ j.castSucc := fun h => by
    have h' := congrArg (fun i : Fin (k+1) => i.val) h
    simp only [Fin.val_last, Fin.val_castSucc] at h'
    exact (Nat.ne_of_gt j.isLt) h'
  simp [mode, hj, Nat.not_lt_of_ge j.isLt.le, he]

private theorem mode_last_cast {k : ℕ} (hk : k ≠ 0) (i : Fin k) :
    mode (Fin.last k) i.castSucc = 1 := by simp [mode, hk, i.isLt]

private theorem mode_last_last {k : ℕ} (hk : k ≠ 0) :
    mode (Fin.last k) (Fin.last k) = -(k : ℝ) := by simp [mode, hk]

private theorem mode_sum {k : ℕ} (j : Fin k) (hj : j.val ≠ 0) :
    ∑ i : Fin k, mode j i = 0 := by
  induction k with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    induction j using Fin.lastCases with
    | last =>
      have hk : k ≠ 0 := hj
      rw [Fin.sum_univ_castSucc, mode_last_last hk]
      simp [mode_last_cast hk]
    | cast j =>
      rw [Fin.sum_univ_castSucc, mode_at_last j hj]
      simp only [mode_cast, add_zero]
      exact ih j hj

private theorem eigenvalue_last {k : ℕ} (hk : k ≠ 0) :
    eigenvalue (Fin.last k) = k+1 := by
  simp [eigenvalue, hk]

private theorem eigenvalue_old {k : ℕ} (j : Fin k) (hj : j.val ≠ 0) :
    eigenvalue j.castSucc = k+1-eigenvalue j := by
  unfold eigenvalue
  simp only [Fin.val_castSucc, ite_eq_right hj]
  split <;> split <;> omega

private theorem eigenvalue_le {k : ℕ} (j : Fin k) : eigenvalue j ≤ k := by
  unfold eigenvalue
  split
  · omega
  · split <;> omega

private theorem lap_apply {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (x : V → ℝ) (i : V) :
    (G.lapMatrix ℝ *ᵥ x) i = (G.degree i : ℝ) * x i -
      ∑ j : V, if G.Adj i j then x j else 0 := by
  rw [SimpleGraph.lapMatrix, sub_mulVec, Pi.sub_apply,
    SimpleGraph.degMatrix_mulVec_apply]
  simp [mulVec, dotProduct, SimpleGraph.adjMatrix_apply]

private theorem lap_step_old {k : ℕ} (x : Fin (k+1) → ℝ)
    (hs : ∑ j : Fin k, x j.castSucc = 0) (hz : x (Fin.last k) = 0) (i : Fin k) :
    ((antiregular (k+1)).lapMatrix ℝ *ᵥ x) i.castSucc =
      ((k : ℝ)+1) * x i.castSucc -
        ((antiregular k).lapMatrix ℝ *ᵥ (fun j => x j.castSucc)) i := by
  rw [lap_apply, lap_apply, Fin.sum_univ_castSucc, degree_old]
  simp only [adj_last, ite_true, hz, add_zero]
  have hd := (antiregular k).degree_lt_card_verts i
  simp only [Fintype.card_fin] at hd
  rw [Nat.cast_sub hd.le]
  have h : (∑ j : Fin k, if (antiregular (k+1)).Adj i.castSucc j.castSucc
      then x j.castSucc else 0) +
      (∑ j : Fin k, if (antiregular k).Adj i j then x j.castSucc else 0) +
      x i.castSucc = 0 := by
    calc
      _ = ∑ j : Fin k, ((if (antiregular (k+1)).Adj i.castSucc j.castSucc then x j.castSucc else 0) +
                  (if (antiregular k).Adj i j then x j.castSucc else 0) +
                  (if j = i then x j.castSucc else 0)) := by
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      _ = ∑ j : Fin k, x j.castSucc := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases e : i = j
        · subst j
          simp
        · by_cases a : (antiregular k).Adj i j
          · have hn : ¬(antiregular (k+1)).Adj i.castSucc j.castSucc :=
              fun h => ((SimpleGraph.compl_adj _ _ _).mp ((adj_old i j).mp h)).2 a
            simp [hn, a, Ne.symm e]
          · have ha := (adj_old i j).mpr ((SimpleGraph.compl_adj _ _ _).mpr ⟨e, a⟩)
            simp [ha, a, Ne.symm e]
      _ = 0 := hs
  linarith

private theorem lap_step_last {k : ℕ} (x : Fin (k+1) → ℝ) :
    ((antiregular (k+1)).lapMatrix ℝ *ᵥ x) (Fin.last k) =
      (k : ℝ) * x (Fin.last k) - ∑ j : Fin k, x j.castSucc := by
  rw [lap_apply, degree_last, Fin.sum_univ_castSucc]
  simp [SimpleGraph.adj_comm _ (Fin.last k), adj_last]

private theorem lap_mode {k : ℕ} (j : Fin k) :
    (antiregular k).lapMatrix ℝ *ᵥ mode j = (eigenvalue j : ℝ) • mode j := by
  induction k with
  | zero => exact Fin.elim0 j
  | succ k ih =>
    by_cases hj : j.val = 0
    · have hm : mode j = 1 := by
        funext i
        simp [mode, hj]
      rw [hm]
      simpa [eigenvalue, hj] using
        (antiregular (k+1)).lapMatrix_mulVec_one_eq_zero ℝ
    · induction j using Fin.lastCases with
      | last =>
        have hk : k ≠ 0 := hj
        rw [eigenvalue_last hk]
        funext i
        simp only [Pi.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_one]
        induction i using Fin.lastCases with
        | last =>
          rw [lap_step_last, mode_last_last hk]
          simp [mode_last_cast hk]
          ring
        | cast i =>
          rw [lap_apply, Fin.sum_univ_castSucc]
          simp only [mode_last_cast hk, mode_last_last hk, adj_last, ite_true, mul_one]
          have hd := degree_sum (antiregular (k+1)) i.castSucc
          rw [Fin.sum_univ_castSucc] at hd
          simp only [adj_last, ite_true] at hd
          rw [hd, Nat.cast_add, Nat.cast_one]
          push_cast
          ring
      | cast j =>
        have hz := mode_at_last j hj
        have hs : ∑ i : Fin k, mode j.castSucc i.castSucc = 0 := by
          simpa only [mode_cast] using mode_sum j hj
        rw [eigenvalue_old j hj, Nat.cast_sub (Nat.le_succ_of_le (eigenvalue_le j))]
        funext i
        simp only [Pi.smul_apply, smul_eq_mul, Nat.cast_succ]
        induction i using Fin.lastCases with
        | last => rw [lap_step_last, hs, hz]; simp
        | cast i =>
          rw [lap_step_old _ hs hz]
          simp only [mode_cast, ih j, Pi.smul_apply, smul_eq_mul]
          ring

private theorem eigenvalue_injective (k : ℕ) : Function.Injective (@eigenvalue k) := by
  intro i j h
  apply Fin.ext
  unfold eigenvalue at h
  have hi := i.isLt
  have hj := j.isLt
  all_goals repeat' first | omega | split at h

/-- The integer labels of the eigenbasis are precisely the integers between
zero and k except for the ceiling of k/2. -/
private theorem eigenvalue_range (k : ℕ) (hk : 2 ≤ k) (d : ℕ) :
    (∃ j : Fin k, eigenvalue j = d) ↔ d ≤ k ∧ d ≠ (k+1)/2 := by
  constructor
  · rintro ⟨j, rfl⟩
    have hj := j.isLt
    unfold eigenvalue
    split
    · omega
    · split <;> omega
  · rintro ⟨hd, hn⟩
    by_cases h0 : d = 0
    · refine ⟨⟨0, by omega⟩, ?_⟩
      simp [eigenvalue, h0]
    · by_cases h : d < (k+1)/2
      · refine ⟨⟨k-2*d, by omega⟩, ?_⟩
        unfold eigenvalue
        dsimp only
        split
        · omega
        · split <;> omega
      · refine ⟨⟨2*d-k-1, by omega⟩, ?_⟩
        unfold eigenvalue
        dsimp only
        split
        · omega
        · split <;> omega

private theorem mode_ne_zero {k : ℕ} (j : Fin k) : mode j ≠ 0 := by
  intro h
  cases k with
  | zero => exact Fin.elim0 j
  | succ k =>
    have hh := congrFun h 0
    rw [mode_root] at hh
    norm_num at hh

private theorem mode_orthogonal {k : ℕ} (i j : Fin k) (h : i ≠ j) :
    mode i ⬝ᵥ mode j = 0 := by
  have hh := ((antiregular k).isSymm_lapMatrix ℝ).dotProduct_mulVec_comm
    (x := mode i) (y := mode j)
  rw [lap_mode, lap_mode, dotProduct_smul, dotProduct_smul,
    dotProduct_comm (mode j) (mode i)] at hh
  have hne : (eigenvalue j : ℝ) ≠ (eigenvalue i : ℝ) := by
    exact_mod_cast fun eq => h ((eigenvalue_injective k eq).symm)
  have hz : ((eigenvalue j : ℝ) - (eigenvalue i : ℝ)) *
      (mode i ⬝ᵥ mode j) = 0 := by
    simpa [sub_mul, sub_eq_zero, smul_eq_mul] using hh
  exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hne)

private theorem mode_linearIndependent (k : ℕ) : LinearIndependent ℝ (@mode k) := by
  apply Module.End.eigenvectors_linearIndependent' ((antiregular k).lapMatrix ℝ).toLin'
    (fun j => (eigenvalue j : ℝ))
  · intro i j h
    change (eigenvalue i : ℝ) = (eigenvalue j : ℝ) at h
    exact eigenvalue_injective k (by exact_mod_cast h)
  · intro i
    exact ⟨Module.End.mem_eigenspace_iff.mpr (lap_mode i), mode_ne_zero i⟩

private noncomputable def modeBasis (k : ℕ) : Module.Basis (Fin k) ℝ (Fin k → ℝ) :=
  basisOfLinearIndependentOfCardEqFinrank' mode (mode_linearIndependent k)
    (Module.finrank_fintype_fun_eq_card ℝ).symm

private theorem modeBasis_apply (k : ℕ) (j : Fin k) : modeBasis k j = mode j := by
  simp [modeBasis]

private theorem lap_toMatrix_modeBasis (k : ℕ) :
    ((antiregular k).lapMatrix ℝ).toLin'.toMatrix (modeBasis k) (modeBasis k) =
      Matrix.diagonal (fun j : Fin k => (eigenvalue j : ℝ)) := by
  ext i j
  rw [LinearMap.toMatrix_apply]
  have h : ((antiregular k).lapMatrix ℝ).toLin' (modeBasis k j) =
      (eigenvalue j : ℝ) • modeBasis k j := by
    simpa only [modeBasis_apply, Matrix.toLin'_apply] using lap_mode j
  rw [h]
  by_cases hij : i = j
  · subst j
    simp
  · simp [hij]

theorem spectrum_exact (k : ℕ) (hk : 2 ≤ k) :
    spectrum ℝ ((antiregular k).lapMatrix ℝ) =
      {t : ℝ | ∃ d : ℕ, d ≤ k ∧ d ≠ (k+1)/2 ∧ t = d} := by
  rw [← Matrix.spectrum_toLin', ← LinearMap.spectrum_toMatrix _ (modeBasis k),
    lap_toMatrix_modeBasis, spectrum_diagonal]
  ext t
  constructor
  · rintro ⟨j, rfl⟩
    have hh := (eigenvalue_range k hk (eigenvalue j)).mp ⟨j, rfl⟩
    exact ⟨_, hh.1, hh.2, rfl⟩
  · rintro ⟨d, hd, hn, rfl⟩
    obtain ⟨j, hj⟩ := (eigenvalue_range k hk d).mpr ⟨hd, hn⟩
    exact ⟨j, congrArg (fun a : ℕ => (a : ℝ)) hj⟩

/-- Every nonzero Laplacian eigenvector has a nonzero retained-root coordinate. -/
theorem eigenvector_root_ne_zero {k : ℕ} {x : Fin (k+1) → ℝ} {t : ℝ}
    (hx : x ≠ 0) (he : (antiregular (k+1)).lapMatrix ℝ *ᵥ x = t • x) :
    x 0 ≠ 0 := by
  let b := modeBasis (k+1)
  let A := ((antiregular (k+1)).lapMatrix ℝ).toLin'
  have he' : A x = t • x := he
  have hA : A = (Matrix.diagonal (fun j : Fin (k+1) => (eigenvalue j : ℝ))).toLin b b := by
    rw [← lap_toMatrix_modeBasis (k+1), Matrix.toLin_toMatrix]
  have hc (j : Fin (k+1)) :
      (eigenvalue j : ℝ) * b.repr x j = t * b.repr x j := by
    have h := congrArg (fun v => b.repr v j) he'
    rw [hA, Matrix.repr_toLin, Matrix.mulVec_diagonal] at h
    simpa using h
  have hn : ∃ i, b.repr x i ≠ 0 := by
    by_contra! h
    apply hx
    rw [← b.sum_repr x]
    simp [h]
  obtain ⟨i, hi⟩ := hn
  have ht : (eigenvalue i : ℝ) = t := mul_right_cancel₀ hi (hc i)
  have hz (j : Fin (k+1)) (hij : j ≠ i) : b.repr x j = 0 := by
    by_contra hh
    have h := (mul_right_cancel₀ hh (hc j)).trans ht.symm
    exact hij (eigenvalue_injective (k+1) (by exact_mod_cast h))
  have hx' : x = b.repr x i • b i := by
    conv_lhs => rw [← b.sum_repr x]
    apply Finset.sum_eq_single i
    · intro j _ hj
      simp [hz j hj]
    · simp
  have hroot := congrFun hx' 0
  have hb : b i 0 = 1 := by
    change modeBasis (k+1) i 0 = 1
    rw [modeBasis_apply, mode_root]
  rw [Pi.smul_apply, hb, smul_eq_mul, mul_one] at hroot
  exact hroot.symm ▸ hi

end D5.S3.Combinatorics.SpectralGraph.Aguilar
