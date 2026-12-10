/- GID: D5/S3/Combinatorics/SpectralGraph/Cographs/MannaMandalTuraEccentricityDensity
   generality: I
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/Cographs/MannaMandalTuraEccentricityDensity
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Connected cographs have common max and min eccentricity eigenvalues dense in (-4,-2). -/

import D5.S3.Combinatorics.SpectralGraph.MannaMandalTuraCographDistanceGapRefutation
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.Combinatorics.SimpleGraph.Diam
import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Topology.Instances.Real.Lemmas

/-! # Eccentricity eigenvalue density for connected cographs

The maximum rule in Manna–Mandal–Tura §2 and the minimum rule in the
usual eccentricity matrix have a common eigenvector on the doubled cone.
This settles the connected-cograph band branch of Open Problem 14.3.
-/

set_option autoImplicit false

namespace D5.S3.Combinatorics.SpectralGraph.Cographs.MannaMandalTuraEccentricityDensity

open Matrix
open D5.S3.Combinatorics.SpectralGraph.MannaMandalTuraCographDistanceGapRefutation
open scoped ENat

variable {V W : Type}

private def f (r s : ℕ) (x : ℝ) : ℝ :=
  x^2 * (x - 1) + (s : ℝ) * (1 - x) - 2 * (r : ℝ) * x

private theorem strictRoot {c d : ℝ} (hcd : c < d) {g : ℝ → ℝ}
    (hg : Continuous g) (hc : 0 < g c) (hd : g d < 0) :
    ∃ x, c < x ∧ x < d ∧ g x = 0 := by
  have h0 : (0 : ℝ) ∈ Set.Icc (g d) (g c) := ⟨hd.le, hc.le⟩
  obtain ⟨x, hx, hroot⟩ := intermediate_value_Icc' hcd.le hg.continuousOn h0
  refine ⟨x, lt_of_le_of_ne hx.1 ?_, lt_of_le_of_ne hx.2 ?_, hroot⟩
  · rintro rfl
    exact hc.ne' hroot
  · rintro rfl
    exact hd.ne hroot

private theorem interpolation {c d : ℝ} (hc : 0 < c) (hcd : c < d) (hd : d < 1) :
    ∃ r s : ℕ, 0 < r ∧ 0 < s ∧ ∃ x, c < x ∧ x < d ∧ f r s x = 0 := by
  let A := 2*c/(1-c)
  let B := 2*d/(1-d)
  have hc' : 0 < 1-c := by linarith
  have hd' : 0 < 1-d := sub_pos.mpr hd
  have hA : 0 < A := by dsimp [A]; positivity
  have hAB : A < B := by
    dsimp [A, B]
    apply (div_lt_div_iff₀ hc' hd').mpr
    nlinarith
  obtain ⟨r, hr⟩ := exists_nat_gt (2/(B-A))
  have hr₀ : 0 < (r : ℝ) :=
    (div_pos (by norm_num) (sub_pos.mpr hAB)).trans hr
  have hrn : 0 < r := by exact_mod_cast hr₀
  have hgap := (div_lt_iff₀ (sub_pos.mpr hAB)).mp hr
  let y := (r : ℝ)*A + 1
  let s := ⌊y⌋₊ + 1
  have hy : 0 ≤ y := by dsimp [y]; positivity
  have hslo : y < (s : ℝ) := by
    simpa only [s, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one y
  have hshi : (s : ℝ) ≤ y + 1 := by
    simpa only [s, Nat.cast_add, Nat.cast_one] using
      add_le_add (Nat.floor_le hy) (le_refl (1 : ℝ))
  have hspos : 0 < s := Nat.succ_pos _
  have hcSq : c^2 < 1 := by nlinarith [mul_pos hc hc']
  have hsc : (r : ℝ)*A + c^2 < (s : ℝ) := by dsimp [y] at hslo; linarith
  have hsd : (s : ℝ) < (r : ℝ)*B := by dsimp [y] at hshi; nlinarith
  have hca : A * (1-c) = 2*c := by dsimp [A]; field_simp
  have hdb : B * (1-d) = 2*d := by dsimp [B]; field_simp
  have hleft : 0 < f r s c := by
    have h := mul_lt_mul_of_pos_right hsc hc'
    unfold f
    calc
      0 < (s - ((r : ℝ)*A + c^2)) * (1-c) := by linarith
      _ = _ := by
        calc
          _ = (s - c^2)*(1-c) - (r : ℝ)*(A*(1-c)) := by ring
          _ = _ := by rw [hca]; ring
  have hright : f r s d < 0 := by
    have h := mul_lt_mul_of_pos_right hsd hd'
    have hb : (r : ℝ)*B*(1-d) = 2*(r : ℝ)*d := by
      rw [mul_assoc, hdb]
      ring
    rw [hb] at h
    unfold f
    linarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg d) (sub_nonpos.mpr hd.le)]
  have hcont : Continuous (f r s) := by unfold f; fun_prop
  exact ⟨r, s, hrn, hspos, strictRoot hcd hcont hleft hright⟩

private def coneAdj (H : SimpleGraph V) : Unit ⊕ V → Unit ⊕ V → Prop
  | .inl _, .inl _ => False
  | .inl _, .inr _ | .inr _, .inl _ => True
  | .inr u, .inr v => H.Adj u v

private def cone (H : SimpleGraph V) : SimpleGraph (Unit ⊕ V) where
  Adj := coneAdj H
  symm := ⟨by rintro (u | u) (v | v) <;> simp [coneAdj, H.adj_comm]⟩
  loopless := ⟨by rintro (u | u) <;> simp [coneAdj]⟩

@[simp] private theorem coneAdjBase (H : SimpleGraph V) (u v : V) :
    (cone H).Adj (.inr u) (.inr v) ↔ H.Adj u v := Iff.rfl

private def apex : Unit ⊕ V := .inl ()

private theorem apexAdj (H : SimpleGraph V) {u : Unit ⊕ V} (hu : u ≠ apex) :
    (cone H).Adj apex u := by
  rcases u with (⟨⟩ | u)
  · exact (hu rfl).elim
  · trivial

private theorem coneConnected (H : SimpleGraph V) : (cone H).Connected := by
  refine (SimpleGraph.connected_iff_exists_forall_reachable (G := cone H)).mpr ⟨apex, fun u => ?_⟩
  by_cases h : u = apex
  · subst u
    exact SimpleGraph.Reachable.rfl
  · exact (apexAdj H h).reachable

private theorem coneEdist (H : SimpleGraph V) (u v : Unit ⊕ V) :
    (cone H).edist u v =
      (by classical exact if u = v then 0 else if (cone H).Adj u v then 1 else 2) := by
  classical
  split_ifs with he ha
  · subst v
    simp
  · exact SimpleGraph.edist_eq_one_iff_adj.mpr ha
  · have hu : u ≠ apex := by
      rintro rfl
      exact ha (apexAdj H (Ne.symm he))
    have hv : v ≠ apex := by
      rintro rfl
      exact ha (apexAdj H hu).symm
    exact SimpleGraph.edist_eq_two_iff.mpr ⟨he, ha, apex,
      (cone H).mem_commonNeighbors.mpr ⟨(apexAdj H hu).symm, (apexAdj H hv).symm⟩⟩

private theorem coneDist (H : SimpleGraph V) (u v : Unit ⊕ V) :
    (cone H).dist u v =
      (by classical exact if u = v then 0 else if (cone H).Adj u v then 1 else 2) := by
  classical
  rw [SimpleGraph.dist, coneEdist]
  split_ifs <;> rfl

private def duplicateCone (H : SimpleGraph V) : SimpleGraph (Unit ⊕ (V ⊕ V)) :=
  cone (H ⊕g H)

private theorem apexEccent (H : SimpleGraph V) (u : V) :
    (duplicateCone H).eccent apex = 1 := by
  apply le_antisymm
  · exact ((duplicateCone H).eccent_le_one_iff apex).mpr (fun _ h => apexAdj _ (Ne.symm h))
  · have hd := (duplicateCone H).edist_le_eccent (u := apex) (v := .inr (.inl u))
    rw [SimpleGraph.edist_eq_one_iff_adj.mpr (by trivial)] at hd
    exact hd

private theorem copyEccent (H : SimpleGraph V) (u : V ⊕ V) :
    (duplicateCone H).eccent (.inr u) = 2 := by
  classical
  change (cone (H ⊕g H)).eccent (.inr u) = 2
  apply le_antisymm
  · apply ((cone (H ⊕g H)).eccent_le_iff (.inr u) 2).mpr
    intro v
    rw [coneEdist]
    split_ifs <;> decide
  · cases u with
    | inl u =>
      have h := (cone (H ⊕g H)).edist_le_eccent (u := .inr (.inl u)) (v := .inr (.inr u))
      simpa [coneEdist] using h
    | inr u =>
      have h := (cone (H ⊕g H)).edist_le_eccent (u := .inr (.inr u)) (v := .inr (.inl u))
      simpa [coneEdist] using h

noncomputable def eccentricityMatrix (useMin : Bool) (G : SimpleGraph V) : Matrix V V ℝ := by
  classical
  exact fun u v =>
    if (G.dist u v : ℕ∞) =
      (if useMin then min else max) (G.eccent u) (G.eccent v) then distanceMatrix G u v else 0

private noncomputable def within (H : SimpleGraph V) : Matrix V V ℝ := by
  classical
  exact fun u v => if u = v then 0 else if H.Adj u v then 0 else 2

private noncomputable def adjacency (H : SimpleGraph V) : Matrix V V ℝ := by
  classical
  exact H.adjMatrix ℝ

private theorem withinFormula (H : SimpleGraph V) (u v : V) :
    within H u v = 2 * (1 - (by classical exact if u = v then (1 : ℝ) else 0) - adjacency H u v) := by
  classical
  by_cases he : u = v
  · subst v
    simp [within, adjacency]
  · by_cases ha : H.Adj u v <;> simp [within, adjacency, he, ha]

private theorem matrixBlocks (m : Bool) (H : SimpleGraph V) :
    (∀ u v, eccentricityMatrix m (duplicateCone H) (.inr (.inl u)) (.inr (.inl v)) = within H u v) ∧
    (∀ u v, eccentricityMatrix m (duplicateCone H) (.inr (.inr u)) (.inr (.inr v)) = within H u v) ∧
    (∀ u v, eccentricityMatrix m (duplicateCone H) (.inr (.inl u)) (.inr (.inr v)) = 2) ∧
    (∀ u v, eccentricityMatrix m (duplicateCone H) (.inr (.inr u)) (.inr (.inl v)) = 2) ∧
    (∀ u, eccentricityMatrix m (duplicateCone H) apex (.inr u) = if m then 1 else 0) ∧
    (∀ u, eccentricityMatrix m (duplicateCone H) (.inr u) apex = if m then 1 else 0) ∧
    eccentricityMatrix m (duplicateCone H) apex apex = 0 := by
  classical
  have hd (u : V ⊕ V) : (duplicateCone H).dist apex (.inr u) = 1 :=
    SimpleGraph.dist_eq_one_iff_adj.mpr (by trivial)
  have hd' (u : V ⊕ V) : (duplicateCone H).dist (.inr u) apex = 1 := by
    rw [SimpleGraph.dist_comm, hd]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u v
    simp only [eccentricityMatrix, distanceMatrix, copyEccent]
    cases m <;> by_cases he : u = v <;> by_cases ha : H.Adj u v <;>
      norm_num [duplicateCone, coneDist, within, he, ha]
  · intro u v
    simp only [eccentricityMatrix, distanceMatrix, copyEccent]
    cases m <;> by_cases he : u = v <;> by_cases ha : H.Adj u v <;>
      norm_num [duplicateCone, coneDist, within, he, ha]
  · intro u v
    simp only [eccentricityMatrix, distanceMatrix, copyEccent]
    cases m <;> norm_num [duplicateCone, coneDist]
  · intro u v
    simp only [eccentricityMatrix, distanceMatrix, copyEccent]
    cases m <;> norm_num [duplicateCone, coneDist]
  · rintro (u | u) <;> cases m <;>
      norm_num [eccentricityMatrix, distanceMatrix, copyEccent, apexEccent H u, hd]
  · rintro (u | u) <;> cases m <;>
      norm_num [eccentricityMatrix, distanceMatrix, copyEccent, apexEccent H u, hd']
  · unfold eccentricityMatrix
    split_ifs <;> simp [distanceMatrix]

private theorem coneP4Free {H : SimpleGraph V} (hH : P4Free H) : P4Free (cone H) := by
  constructor
  intro e
  have houtside (i : Fin 4) : e i ≠ apex := by
    let j : Fin 4 := ![2, 3, 0, 1] i
    have hj : i ≠ j ∧ ¬ (SimpleGraph.pathGraph 4).Adj i j := by
      fin_cases i <;> norm_num [j, SimpleGraph.pathGraph_adj]
    intro he
    have hne : e j ≠ apex := fun he' => hj.1 (e.injective (he.trans he'.symm))
    have hadj : (cone H).Adj (e i) (e j) := he ▸ apexAdj H hne
    exact hj.2 (e.map_rel_iff.mp hadj)
  have hex (i : Fin 4) : ∃ v, e i = .inr v := by
    rcases he : e i with (⟨⟩ | v)
    · exact (houtside i he).elim
    · exact ⟨v, rfl⟩
  choose g hg using hex
  apply hH.false
  refine ⟨⟨g, ?_⟩, ?_⟩
  · intro i j h
    exact e.injective ((hg i).trans ((congrArg Sum.inr h).trans (hg j).symm))
  · intro i j
    change H.Adj (g i) (g j) ↔ (SimpleGraph.pathGraph 4).Adj i j
    simpa only [hg i, hg j, coneAdjBase] using e.map_rel_iff (a := i) (b := j)

private def antisym (w : V → ℝ) : Unit ⊕ (V ⊕ V) → ℝ
  | .inl _ => 0
  | .inr (.inl u) => w u
  | .inr (.inr u) => -w u

private theorem antisymmetricAction [Fintype V] (m : Bool) (H : SimpleGraph V) (w : V → ℝ) :
    eccentricityMatrix m (duplicateCone H) *ᵥ antisym w =
      antisym (fun u => -2 * (w u + (adjacency H *ᵥ w) u)) := by
  classical
  obtain ⟨hl, hr, hlr, hrl, hal, _, _⟩ := matrixBlocks m H
  have hrow (u : V) : (∑ v, (within H u v - 2) * w v) =
      -2 * (w u + (adjacency H *ᵥ w) u) := by
    calc
      _ = ∑ v, -2 * ((if v = u then w v else 0) + adjacency H u v * w v) := by
        apply Finset.sum_congr rfl
        intro v _
        rw [withinFormula]
        by_cases h : v = u
        · subst v
          simp
          ring
        · simp only [h, Ne.symm h, ite_false, zero_add]
          ring
      _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
        simp [Matrix.mulVec, dotProduct]
  funext v
  rcases v with (⟨⟩ | (u | u))
  · change (eccentricityMatrix m (duplicateCone H) *ᵥ antisym w) apex = 0
    simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, antisym, hal,
      Finset.sum_neg_distrib]
  · change (eccentricityMatrix m (duplicateCone H) *ᵥ antisym w) (.inr (.inl u)) =
      -2 * (w u + (adjacency H *ᵥ w) u)
    rw [← hrow]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
      antisym, mul_zero, zero_add, hl, hlr, mul_neg, Finset.sum_neg_distrib,
      ← sub_eq_add_neg, ← Finset.sum_sub_distrib, sub_mul]
  · change (eccentricityMatrix m (duplicateCone H) *ᵥ antisym w) (.inr (.inr u)) =
      -(-2 * (w u + (adjacency H *ᵥ w) u))
    rw [← hrow]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_unique,
      antisym, mul_zero, zero_add, hr, hrl, mul_neg, Finset.sum_neg_distrib,
      ← sub_eq_add_neg, ← Finset.sum_sub_distrib, sub_mul]
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring

private theorem antisymmetricEigenvector [Fintype V] (m : Bool) (H : SimpleGraph V)
    (w : V → ℝ) (hw : w ≠ 0) (x : ℝ) (h : adjacency H *ᵥ w = x • w) :
    antisym w ≠ 0 ∧
      eccentricityMatrix m (duplicateCone H) *ᵥ antisym w = (-2 - 2*x) • antisym w := by
  constructor
  · intro he
    apply hw
    funext u
    exact congrFun he (.inr (.inl u))
  · rw [antisymmetricAction, h]
    funext v
    rcases v with (⟨⟩ | (u | u)) <;>
      simp [antisym, Pi.smul_apply, smul_eq_mul] <;> ring

private theorem sumP4Free {G : SimpleGraph V} {H : SimpleGraph W} (hG : P4Free G) (hH : P4Free H) :
    P4Free (G ⊕g H) := by
  constructor
  intro e
  have step {i j : Fin 4} (hij : (SimpleGraph.pathGraph 4).Adj i j) :
      (e i).isLeft = (e j).isLeft := by
    have h := e.map_rel_iff.mpr hij
    rcases hi : e i with (u | u) <;> rcases hj : e j with (v | v) <;> simp_all
  have htag (i : Fin 4) : (e i).isLeft = (e 0).isLeft := by
    have h10 := step (i := 1) (j := 0) (by norm_num [SimpleGraph.pathGraph_adj])
    have h21 := step (i := 2) (j := 1) (by norm_num [SimpleGraph.pathGraph_adj])
    have h32 := step (i := 3) (j := 2) (by norm_num [SimpleGraph.pathGraph_adj])
    fin_cases i
    · rfl
    · exact h10
    · exact h21.trans h10
    · exact h32.trans (h21.trans h10)
  rcases h0 : e 0 with (u | u)
  · have hex (i : Fin 4) : ∃ v, e i = .inl v := by
      have hi := htag i
      rcases he : e i with (v | v)
      · exact ⟨v, rfl⟩
      · simp [h0, he] at hi
    choose g hg using hex
    apply hG.false
    refine ⟨⟨g, ?_⟩, ?_⟩
    · intro i j h
      exact e.injective ((hg i).trans ((congrArg Sum.inl h).trans (hg j).symm))
    · intro i j
      change G.Adj (g i) (g j) ↔ (SimpleGraph.pathGraph 4).Adj i j
      simpa only [hg i, hg j, SimpleGraph.sum_adj_inl] using e.map_rel_iff (a := i) (b := j)
  · have hex (i : Fin 4) : ∃ v, e i = .inr v := by
      have hi := htag i
      rcases he : e i with (v | v)
      · simp [h0, he] at hi
      · exact ⟨v, rfl⟩
    choose g hg using hex
    apply hH.false
    refine ⟨⟨g, ?_⟩, ?_⟩
    · intro i j h
      exact e.injective ((hg i).trans ((congrArg Sum.inr h).trans (hg j).symm))
    · intro i j
      change H.Adj (g i) (g j) ↔ (SimpleGraph.pathGraph 4).Adj i j
      simpa only [hg i, hg j, SimpleGraph.sum_adj_inr] using e.map_rel_iff (a := i) (b := j)

private def matching (r : ℕ) : SimpleGraph (Fin r × Bool) where
  Adj u v := u.1 = v.1 ∧ u.2 ≠ v.2
  symm := ⟨by intro u v h; exact ⟨h.1.symm, Ne.symm h.2⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

private theorem matchingDegree {r : ℕ} {u v w : Fin r × Bool}
    (hv : (matching r).Adj u v) (hw : (matching r).Adj u w) : v = w := by
  rcases u with ⟨i, a⟩
  rcases v with ⟨j, b⟩
  rcases w with ⟨k, c⟩
  have ⟨hij, hab⟩ := hv
  have ⟨hik, hac⟩ := hw
  change i = j at hij
  change i = k at hik
  change a ≠ b at hab
  change a ≠ c at hac
  subst j
  subst k
  cases a <;> cases b <;> cases c <;> simp_all

private theorem botP4Free {V : Type} : P4Free (⊥ : SimpleGraph V) := by
  constructor
  intro e
  exact e.map_rel_iff.mpr
    (show (SimpleGraph.pathGraph 4).Adj 0 1 by norm_num [SimpleGraph.pathGraph_adj])

private theorem matchingP4Free (r : ℕ) : P4Free (matching r) := by
  constructor
  intro e
  have h10 : (matching r).Adj (e 1) (e 0) :=
    e.map_rel_iff.mpr (by norm_num [SimpleGraph.pathGraph_adj])
  have h12 : (matching r).Adj (e 1) (e 2) :=
    e.map_rel_iff.mpr (by norm_num [SimpleGraph.pathGraph_adj])
  exact (by decide : (0 : Fin 4) ≠ 2) (e.injective (matchingDegree h10 h12))

private def copyGraph (r s : ℕ) : SimpleGraph ((Unit ⊕ (Fin s ⊕ (Fin r × Bool)))) :=
  cone ((⊥ : SimpleGraph (Fin s)) ⊕g matching r)

private def bothCopies (r s : ℕ) : SimpleGraph (Unit ⊕ ((Unit ⊕ (Fin s ⊕ (Fin r × Bool))) ⊕ (Unit ⊕ (Fin s ⊕ (Fin r × Bool))))) :=
  duplicateCone (copyGraph r s)

private theorem bothP4Free (r s : ℕ) : P4Free (bothCopies r s) := by
  have h : P4Free (copyGraph r s) := coneP4Free (sumP4Free botP4Free (matchingP4Free r))
  exact coneP4Free (sumP4Free h h)

private def quotientLift {r s : ℕ} (x : ℝ) : (Unit ⊕ (Fin s ⊕ (Fin r × Bool))) → ℝ
  | .inl _ => x*(x-1)
  | .inr (.inl _) => x-1
  | .inr (.inr _) => x

private theorem quotientLiftEigenvector {r s : ℕ} {x : ℝ} (hroot : f r s x = 0) :
    adjacency (copyGraph r s) *ᵥ quotientLift x = x • quotientLift x := by
  classical
  have hmatch (i : Fin r) (a : Bool) :
      (∑ j : Fin r, ((if i = j ∧ a = false then x else 0) +
        if i = j ∧ a = true then x else 0)) = x := by
    calc
      _ = ∑ j : Fin r, if j = i then x else 0 := by
        apply Finset.sum_congr rfl
        intro j _
        by_cases h : i = j
        · subst j
          cases a <;> simp
        · simp [h, Ne.symm h]
      _ = _ := by simp
  funext u
  rcases u with (⟨⟩ | (i | ⟨i, a⟩))
  · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      adjacency, SimpleGraph.adjMatrix, copyGraph, cone, coneAdj, quotientLift, smul_eq_mul]
    unfold f at hroot
    nlinarith only [hroot]
  · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
      adjacency, SimpleGraph.adjMatrix, copyGraph, cone, coneAdj, quotientLift, smul_eq_mul]
  · simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
      adjacency, SimpleGraph.adjMatrix, copyGraph, cone, coneAdj, quotientLift, smul_eq_mul, matching]
    rw [hmatch]
    ring

private theorem familyEigenvector (r s : ℕ) {x : ℝ} (hx₀ : 0 < x) (hx₁ : x < 1)
    (hroot : f r s x = 0) :
    ∃ v : Unit ⊕ ((Unit ⊕ (Fin s ⊕ (Fin r × Bool))) ⊕ (Unit ⊕ (Fin s ⊕ (Fin r × Bool)))) → ℝ, v ≠ 0 ∧
      ∀ m : Bool, eccentricityMatrix m (bothCopies r s) *ᵥ v = (-2-2*x) • v := by
  let u : (Unit ⊕ (Fin s ⊕ (Fin r × Bool))) → ℝ := quotientLift x
  have hu : u ≠ 0 := by
    intro h
    have hzero : x * (x - 1) = 0 := congrFun h (.inl ())
    exact (mul_ne_zero hx₀.ne' (sub_ne_zero.mpr hx₁.ne)) hzero
  refine ⟨antisym u, ?_, fun m => ?_⟩
  · exact (antisymmetricEigenvector true (copyGraph r s) u hu x
      (quotientLiftEigenvector hroot)).1
  · exact (antisymmetricEigenvector m (copyGraph r s) u hu x
      (quotientLiftEigenvector hroot)).2

/-- Every strict subinterval of (-4,-2) contains a common eigenvalue
of the two eccentricity matrices of a finite connected cograph. -/
def claim : Prop :=
  ∀ a b : ℝ, -4 < a → a < b → b < -2 →
    ∃ (V : Type) (finite : Fintype V) (G : SimpleGraph V) (lam : ℝ) (v : V → ℝ),
      G.Connected ∧ P4Free G ∧ a < lam ∧ lam < b ∧ v ≠ 0 ∧
        (letI := finite
         eccentricityMatrix false G *ᵥ v = lam • v ∧
         eccentricityMatrix true G *ᵥ v = lam • v)

/-- One graph, eigenvalue and nonzero vector suffice for both rules. -/
theorem result : claim := by
  intro a b ha hab hb
  let c := (-2-b)/2
  let d := (-2-a)/2
  have hc : 0 < c := by dsimp [c]; linarith
  have hcd : c < d := by dsimp [c, d]; linarith
  have hd : d < 1 := by dsimp [d]; linarith
  obtain ⟨r, s, _, _, x, hcx, hxd, hroot⟩ := interpolation hc hcd hd
  obtain ⟨v, hv, he⟩ := familyEigenvector r s (hc.trans hcx) (hxd.trans hd) hroot
  have hlo : a < -2 - 2*x := by dsimp [d] at hxd; linarith
  have hhi : -2 - 2*x < b := by dsimp [c] at hcx; linarith
  exact ⟨_, inferInstance, bothCopies r s, -2-2*x, v, coneConnected _,
    bothP4Free r s, hlo, hhi, hv, he false, he true⟩

end D5.S3.Combinatorics.SpectralGraph.Cographs.MannaMandalTuraEccentricityDensity
