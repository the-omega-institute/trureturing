/- GID: D5/S3/Combinatorics/Geometry/HyperplaneArrangements/KoizumiLiuCyclotomicRefutation
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Geometry/HyperplaneArrangements/KoizumiLiuCyclotomicRefutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/Geometry/HyperplaneArrangements/KoizumiLiuCyclotomicRefutation.claim; result=D5/S3/Combinatorics/Geometry/HyperplaneArrangements/KoizumiLiuCyclotomicRefutation.result; claim=D5/S3/Combinatorics/Geometry/HyperplaneArrangements/KoizumiLiuCyclotomicRefutation.claim
   digest: Real central arrangements refuting both Koizumi–Liu cyclotomic equivalences. -/

/-
KoizumiLiu.result
proof_shape: content
escape_witness: distinct real central kernels, their chamber graph, and the
explicit inverse-weighting and cyclotomic obstruction for both ranks.
admission_basis: open-problem-resolution (#45729, Refuted)
Direct frozen dependencies: none.
-/

import Mathlib.Combinatorics.SimpleGraph.Prod
import Mathlib.InformationTheory.Hamming
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

/-! Counterexamples to the two cyclotomic equivalences for real central arrangements. -/

open scoped BigOperators
open Set Finset Matrix Polynomial SimpleGraph

namespace KoizumiLiu

/-- The positive slots in the four dependent coordinates. -/
def Base := {s : Finset (Fin 4) // 0 < s.card ∧ s.card < 4}

instance : DecidableEq Base := inferInstanceAs (DecidableEq {s : Finset (Fin 4) // _})
instance : Fintype Base := inferInstanceAs (Fintype {s : Finset (Fin 4) // _})

abbrev Cube (t : ℕ) := Fin t → Bool

def baseSign (s : Base) (i : Fin 4) : Bool := decide (i ∈ s.val)

private theorem baseSign_injective : Function.Injective baseSign := by
  intro s u h
  apply Subtype.ext
  ext i
  have hi := congrFun h i
  simpa [baseSign, decide_eq_decide] using hi

def hammingGraph {α ι : Type} [Fintype ι] [DecidableEq α] (sign : α → ι → Bool) :
    SimpleGraph α where
  Adj x y := hammingDist (sign x) (sign y) = 1
  symm.symm x y := hammingDist_comm (sign x) (sign y) ▸ id
  loopless.irrefl x := by simp

instance {α ι : Type} [Fintype ι] [DecidableEq α] (sign : α → ι → Bool) :
    DecidableRel (hammingGraph sign).Adj := fun _ _ => inferInstanceAs (Decidable (_ = (1 : ℕ)))

abbrev baseGraph : SimpleGraph Base := hammingGraph baseSign
abbrev cubeGraph (t : ℕ) : SimpleGraph (Cube t) := hammingGraph id
abbrev modelGraph (t : ℕ) : SimpleGraph (Base × Cube t) := baseGraph □ cubeGraph t

private theorem hammingGraph_edist {α ι : Type} [Fintype ι] [DecidableEq α]
    (sign : α → ι → Bool) (hinj : Function.Injective sign)
    (step : ∀ x y, 0 < hammingDist (sign x) (sign y) →
      ∃ z, (hammingGraph sign).Adj x z ∧
        hammingDist (sign z) (sign y) + 1 = hammingDist (sign x) (sign y))
    (x y : α) :
    (hammingGraph sign).edist x y = (hammingDist (sign x) (sign y) : ℕ∞) := by
  have lower {u v : α} (p : (hammingGraph sign).Walk u v) :
      hammingDist (sign u) (sign v) ≤ p.length := by
    induction p with
    | nil => simp
    | @cons u w v huw p ih =>
      have h := hammingDist_triangle (sign u) (sign w) (sign v)
      have hadj : hammingDist (sign u) (sign w) = 1 := huw
      simp only [Walk.length_cons]
      omega
  have upper (n : ℕ) (u : α) (hn : hammingDist (sign u) (sign y) = n) :
      ∃ p : (hammingGraph sign).Walk u y, p.length = n := by
    induction n generalizing u with
    | zero =>
      have he := hinj (hammingDist_eq_zero.mp hn)
      subst u
      exact ⟨.nil, rfl⟩
    | succ n ih =>
      obtain ⟨z, huz, hz⟩ := step u y (by omega)
      obtain ⟨p, hp⟩ := ih z (by omega)
      exact ⟨.cons huz p, by simp [hp]⟩
  obtain ⟨p, hp⟩ := upper _ x rfl
  obtain ⟨w, hw⟩ := p.reachable.exists_walk_length_eq_edist
  apply le_antisymm
  · exact hp ▸ edist_le p
  · rw [← hw]
    exact_mod_cast lower w

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
-- Kernel reduction enumerates the finite pairs, including the complement pairs.
private theorem baseStep : ∀ x y : Base, 0 < hammingDist (baseSign x) (baseSign y) →
    ∃ z : Base, baseGraph.Adj x z ∧
      hammingDist (baseSign z) (baseSign y) + 1 = hammingDist (baseSign x) (baseSign y) := by
  decide

private theorem cubeStep (t : ℕ) (x y : Cube t) (h : 0 < hammingDist x y) :
    ∃ z : Cube t, (cubeGraph t).Adj x z ∧ hammingDist z y + 1 = hammingDist x y := by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (hammingDist_pos.mp h)
  let z := Function.update x i (y i)
  refine ⟨z, ?_, ?_⟩
  · change hammingDist x z = 1
    have he : (univ.filter fun j => x j ≠ z j) = {i} := by
      ext j
      by_cases hj : j = i
      · subst j
        simp [z, hi]
      · simp [z, hj]
    simp [hammingDist, he]
  · have he : (univ.filter fun j => z j ≠ y j) =
        (univ.filter fun j => x j ≠ y j).erase i := by
      ext j
      by_cases hj : j = i
      · subst j
        simp [z]
      · simp [z, hj]
    unfold hammingDist
    rw [he]
    exact card_erase_add_one (by simp [hi])

/-- The graph metric counts sign disagreements in each of the independent factors. -/
private theorem modelGraph_dist (t : ℕ) (x y : Base × Cube t) :
    (modelGraph t).dist x y =
      hammingDist (baseSign x.1) (baseSign y.1) + hammingDist x.2 y.2 := by
  rw [SimpleGraph.dist, edist_boxProd,
    hammingGraph_edist baseSign baseSign_injective baseStep,
    hammingGraph_edist id Function.injective_id (cubeStep t), ]
  rw [ENat.toNat_add (by simp) (by simp)]
  simp

/-- The size-one and size-two vertices in the punctured cube have unequal degree. -/
private theorem modelGraph_nontransitive (t : ℕ) :
    ¬ ∀ x y : Base × Cube t, ∃ e : modelGraph t ≃g modelGraph t, e x = y := by
  let s : Base := ⟨{0}, by decide⟩
  let u : Base := ⟨{0, 1}, by decide⟩
  let z : Cube t := fun _ => false
  have hs : baseGraph.degree s = 3 := by decide
  have hu : baseGraph.degree u = 4 := by decide
  intro h
  obtain ⟨e, he⟩ := h (s, z) (u, z)
  have hd := e.degree_eq (s, z)
  rw [he, degree_boxProd, degree_boxProd, hs, hu] at hd
  change 4 + (cubeGraph t).degree z = 3 + (cubeGraph t).degree z at hd
  omega

/-- The two rows of the compressed similarity matrix, with the size-two class second. -/
def middle (s : Base) : Bool := decide (s.val.card = 2)

private def countAt (s : Base) (b : Bool) (k : Fin 5) : ℕ :=
  (univ.filter fun u : Base => middle u = b ∧ hammingDist (baseSign s) (baseSign u) = k).card

private def rowCoefficients (a b : Bool) : Fin 5 → ℕ :=
  if a then
    if b then ![1, 0, 4, 0, 1] else ![0, 4, 0, 4, 0]
  else
    if b then ![0, 3, 0, 3, 0] else ![1, 0, 6, 0, 1]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
-- Kernel reduction computes every coefficient in the fourteen rows.
private theorem countAt_eq : ∀ (s : Base) (b : Bool) (k : Fin 5),
    countAt s b k = rowCoefficients (middle s) b k := by decide

private theorem base_row {R : Type*} [CommSemiring R] (q : R) (s : Base) (b : Bool) :
    (∑ u : Base, if middle u = b then q ^ hammingDist (baseSign s) (baseSign u) else 0) =
      if middle s then
        if b then 1 + 4 * q ^ 2 + q ^ 4 else 4 * q + 4 * q ^ 3
      else
        if b then 3 * q + 3 * q ^ 3 else 1 + 6 * q ^ 2 + q ^ 4 := by
  calc
    _ = (∑ k : Fin 5, ∑ u : Base,
          if middle u = b ∧ hammingDist (baseSign s) (baseSign u) = k then q ^ (k : ℕ)
          else 0) := by
      rw [sum_comm]
      apply sum_congr rfl
      intro u _
      let d : Fin 5 := ⟨hammingDist (baseSign s) (baseSign u),
        Nat.lt_succ_of_le (hammingDist_le_card_fintype)⟩
      by_cases h : middle u = b
      · simp only [h, ↓reduceIte]
        rw [sum_eq_single d]
        · simp [d]
        · intro k _ hk
          have hne : hammingDist (baseSign s) (baseSign u) ≠ (k : ℕ) :=
            fun he => hk (Fin.ext he.symm)
          simp [hne]
        · simp
      · simp [h]
    _ = (∑ k : Fin 5, (countAt s b k : R) * q ^ (k : ℕ)) := by
      apply sum_congr rfl
      intro k _
      rw [countAt, ← sum_filter, sum_const, nsmul_eq_mul]
    _ = _ := by
      simp_rw [countAt_eq]
      cases middle s <;> cases b <;> simp [rowCoefficients, Fin.sum_univ_succ, ← add_assoc]

private theorem base_class_count (b : Bool) :
    (univ.filter fun s : Base => middle s = b).card = if b then 6 else 8 := by
  cases b <;> decide

private theorem cube_row {R : Type*} [CommSemiring R] (q : R) (t : ℕ) (x : Cube t) :
    ∑ y : Cube t, q ^ hammingDist x y = (1 + q) ^ t := by
  classical
  have factor (y : Cube t) : q ^ hammingDist x y =
      ∏ i, if x i = y i then 1 else q := by
    unfold hammingDist
    rw [← prod_const, prod_filter]
    apply prod_congr rfl
    intro i _
    by_cases h : x i = y i <;> simp [h]
  simp_rw [factor]
  rw [← Fintype.prod_sum (κ := fun _ : Fin t => Bool)
    (fun i b => if x i = b then (1 : R) else q)]
  have bit (i : Fin t) : (∑ b : Bool, if x i = b then 1 else q) = 1 + q := by
    cases x i <;> simp [add_comm]
  simp only [bit, prod_const, card_univ, Fintype.card_fin]

/-- A finite indexed family of genuine distinct real central hyperplanes in coordinate space. -/
structure CentralArrangement (κ ι : Type) where
  form : ι → (κ → ℝ) →L[ℝ] ℝ
  nonzero : ∀ i, form i ≠ 0
  distinct : Function.Injective (fun i => (form i).toLinearMap.ker)

namespace CentralArrangement

variable {κ ι : Type} [Fintype κ] [Fintype ι] (A : CentralArrangement κ ι)

noncomputable def rank : ℕ := Module.finrank ℝ (LinearMap.pi fun i => (A.form i).toLinearMap).range

def complement : Set (κ → ℝ) := {x | ∀ i, A.form i x ≠ 0}

def signed (s : ι → Bool) (i : ι) : (κ → ℝ) →L[ℝ] ℝ :=
  if s i then A.form i else -A.form i

def cell (s : ι → Bool) : Set (κ → ℝ) := {x | ∀ i, 0 < A.signed s i x}

private def weakCell (s : ι → Bool) : Set (κ → ℝ) := {x | ∀ i, 0 ≤ A.signed s i x}

/-- Finite sign labels, with a certificate that the actual cell is nonempty. -/
def Chamber := {s : ι → Bool // (A.cell s).Nonempty}

noncomputable instance : Fintype A.Chamber := by
  classical
  unfold Chamber
  infer_instance

private theorem cell_subset_complement (s : ι → Bool) : A.cell s ⊆ A.complement := by
  intro x hx i hi
  have h := hx i
  cases hs : s i <;> simp [signed, hs, hi] at h

private theorem cell_convex (s : ι → Bool) : Convex ℝ (A.cell s) := by
  intro x hx y hy a b ha hb hab i
  change 0 < A.signed s i (a • x + b • y)
  simp only [map_add, map_smul, smul_eq_mul]
  by_cases hz : a = 0
  · have : b = 1 := by linarith
    simpa [hz, this] using hy i
  · exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne ha (Ne.symm hz)) (hx i))
      (mul_nonneg hb (hy i).le)

private theorem cell_component {s : ι → Bool} {x : κ → ℝ} (hx : x ∈ A.cell s) :
    connectedComponentIn A.complement x = A.cell s := by
  apply Set.Subset.antisymm
  · intro y hy i
    let f := A.signed s i
    have hpre : IsPreconnected (f '' connectedComponentIn A.complement x) :=
      isPreconnected_connectedComponentIn.image f f.continuous.continuousOn
    by_contra! hn
    have hx' := mem_connectedComponentIn (A.cell_subset_complement s hx)
    have hz : (0 : ℝ) ∈ f '' connectedComponentIn A.complement x :=
      hpre.ordConnected.out (mem_image_of_mem f hy) (mem_image_of_mem f hx')
        ⟨hn, (hx i).le⟩
    obtain ⟨z, hz, hz0⟩ := hz
    have hz' := connectedComponentIn_subset A.complement x hz i
    exact hz' (by cases hs : s i <;> simpa [f, signed, hs] using hz0)
  · exact ((A.cell_convex s).isPathConnected ⟨x, hx⟩).isConnected.isPreconnected
      |>.subset_connectedComponentIn hx (A.cell_subset_complement s)

private noncomputable def region (c : A.Chamber) : Set (κ → ℝ) :=
  connectedComponentIn A.complement c.property.choose

private theorem region_eq_cell (c : A.Chamber) : A.region c = A.cell c.val :=
  A.cell_component c.property.choose_spec

private theorem chamber_of_point {x : κ → ℝ} (hx : x ∈ A.complement) :
    ∃! c : A.Chamber, connectedComponentIn A.complement x = A.cell c.val := by
  classical
  let s : ι → Bool := fun i => decide (0 < A.form i x)
  have hs : x ∈ A.cell s := by
    intro i
    by_cases h : 0 < A.form i x
    · simpa [signed, s, h] using h
    · have hn : A.form i x < 0 := lt_of_le_of_ne (le_of_not_gt h) (hx i)
      simpa [signed, s, h] using hn
  refine ⟨⟨s, x, hs⟩, A.cell_component hs, ?_⟩
  intro c hc
  have hxc : x ∈ A.cell c.val := hc ▸ mem_connectedComponentIn hx
  apply Subtype.ext
  funext i
  have h₁ := hs i
  have h₂ := hxc i
  cases hsi : s i <;> cases hci : c.val i <;> simp [signed, hsi, hci] at h₁ h₂ ⊢ <;> linarith

private theorem closure_cell (c : A.Chamber) : closure (A.cell c.val) = A.weakCell c.val := by
  apply Set.Subset.antisymm
  · have hclosed : IsClosed (A.weakCell c.val) := by
      have he : A.weakCell c.val = ⋂ i, {x | 0 ≤ A.signed c.val i x} := by
        ext x
        simp [weakCell]
      rw [he]
      exact isClosed_iInter fun i => isClosed_le continuous_const (A.signed c.val i).continuous
    exact closure_minimal (fun _ hx i => (hx i).le) hclosed
  · intro y hy
    obtain ⟨x, hx⟩ := c.property
    have hseg : openSegment ℝ y x ⊆ A.cell c.val := by
      rintro _ ⟨a, b, ha, hb, _, rfl⟩ i
      change 0 < A.signed c.val i (a • y + b • x)
      simp only [map_add, map_smul, smul_eq_mul]
      exact add_pos_of_nonneg_of_pos (mul_nonneg ha.le (hy i)) (mul_pos hb (hx i))
    exact closure_mono hseg (segment_subset_closure_openSegment (left_mem_segment ℝ y x))

private theorem signed_neg {s u : ι → Bool} {i : ι} (h : s i ≠ u i) :
    A.signed s i = -A.signed u i := by
  cases hs : s i <;> cases hu : u i <;> simp_all [signed]

private theorem zero_of_signed_zero {s : ι → Bool} {i : ι} {x : κ → ℝ}
    (h : A.signed s i x = 0) : A.form i x = 0 := by
  cases hs : s i <;> simpa [signed, hs] using h

/-- Common facets are measured by nonempty relative interior inside a supporting hyperplane. -/
def topeGraph : SimpleGraph A.Chamber where
  Adj c d := c ≠ d ∧ ∃ i : ι,
    (interior ((fun x : (A.form i).toLinearMap.ker => (x : κ → ℝ)) ⁻¹'
      (closure (A.region c) ∩ closure (A.region d)))).Nonempty
  symm.symm c d h := ⟨h.1.symm, by simpa only [inter_comm] using h.2⟩

private theorem form_surjective (i : ι) : Function.Surjective (A.form i).toLinearMap := by
  apply LinearMap.surjective_iff_ne_zero.mpr
  exact fun h => A.nonzero i (ContinuousLinearMap.coe_injective h)

private theorem ker_not_le {i j : ι} (h : i ≠ j) :
    ¬ (A.form i).toLinearMap.ker ≤ (A.form j).toLinearMap.ker := by
  intro hle
  have hc (k : ι) : Module.finrank ℝ (A.form k).toLinearMap.ker =
      Module.finrank ℝ (κ → ℝ) - 1 := by
    have hdim := (A.form k).toLinearMap.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr (A.form_surjective k), finrank_top, Module.finrank_self] at hdim
    omega
  exact h (A.distinct (Submodule.eq_of_le_of_finrank_le hle (by rw [hc i, hc j])))

private theorem facet_iff_one_flip (c d : A.Chamber) : A.topeGraph.Adj c d ↔
    ∃ i, c.val i ≠ d.val i ∧ ∀ j, j ≠ i → c.val j = d.val j := by
  classical
  constructor
  · rintro ⟨hne, i, hint⟩
    have agree (j : ι) (hji : j ≠ i) : c.val j = d.val j := by
      by_contra hj
      let K := (A.form i).toLinearMap.ker
      let L := ((A.form j).toLinearMap.domRestrict K).ker
      have hsub : ((fun x : K => (x : κ → ℝ)) ⁻¹'
          (closure (A.region c) ∩ closure (A.region d))) ⊆ (L : Set K) := by
        intro x hx
        change (x : κ → ℝ) ∈ closure (A.region c) ∩ closure (A.region d) at hx
        rw [A.region_eq_cell, A.region_eq_cell, A.closure_cell, A.closure_cell] at hx
        have ha := hx.1 j
        have hb := hx.2 j
        change 0 ≤ A.signed c.val j x.val at ha
        change 0 ≤ A.signed d.val j x.val at hb
        rw [A.signed_neg hj, ContinuousLinearMap.neg_apply] at ha
        exact A.zero_of_signed_zero (le_antisymm (neg_nonneg.mp ha) hb)
      have htop := L.eq_top_of_nonempty_interior' (hint.mono (interior_mono hsub))
      apply A.ker_not_le hji.symm
      intro x hx
      have hz : (⟨x, hx⟩ : K) ∈ L := by simp [htop]
      exact hz
    refine ⟨i, ?_, agree⟩
    intro he
    apply hne
    apply Subtype.ext
    funext j
    by_cases hj : j = i
    · simpa [hj] using he
    · exact agree j hj
  · rintro ⟨i, hi, hagree⟩
    refine ⟨fun h => hi (congrArg (fun u : A.Chamber => u.val i) h), i, ?_⟩
    obtain ⟨x, hx⟩ := c.property
    obtain ⟨y, hy⟩ := d.property
    let p := A.signed c.val i x
    let m := -(A.signed c.val i y)
    have hp : 0 < p := hx i
    have hm : 0 < m := by simpa [m, A.signed_neg hi] using hy i
    let z := m • x + p • y
    have hz : A.signed c.val i z = 0 := by
      simp only [z, map_add, map_smul, smul_eq_mul]
      dsimp only [m, p]
      ring
    let K := (A.form i).toLinearMap.ker
    let U : Set K := ⋂ j : {j : ι // j ≠ i}, {v | 0 < A.signed c.val j.val v.val}
    have hopen : IsOpen U := isOpen_iInter_of_finite fun j =>
      isOpen_lt continuous_const ((A.signed c.val j.val).continuous.comp continuous_subtype_val)
    have hpos (j : ι) (hj : j ≠ i) : 0 < A.signed c.val j z := by
      have hyj := hy j
      change 0 < A.signed d.val j y at hyj
      have e : A.signed c.val j = A.signed d.val j := by simp only [signed, hagree j hj]
      rw [← e] at hyj
      simpa only [z, map_add, map_smul, smul_eq_mul] using
        add_pos (mul_pos hm (hx j)) (mul_pos hp hyj)
    have hzU : (⟨z, A.zero_of_signed_zero hz⟩ : K) ∈ U :=
      mem_iInter.mpr fun j => hpos j.val j.property
    refine ⟨_, interior_maximal ?_ hopen hzU⟩
    intro v hv
    change v.val ∈ closure (A.region c) ∩ closure (A.region d)
    rw [A.region_eq_cell, A.region_eq_cell, A.closure_cell, A.closure_cell]
    have hzero : A.form i v.val = 0 := v.property
    have hweak (s : ι → Bool) (hs : ∀ j, j ≠ i → s j = c.val j) :
        v.val ∈ A.weakCell s := by
      intro j
      by_cases hj : j = i
      · subst j
        cases h : s i <;> simp [signed, h, hzero]
      · have hh := (mem_iInter.mp hv ⟨j, hj⟩ : 0 < A.signed c.val j v.val)
        simpa only [signed, hs j hj] using hh.le
    exact ⟨hweak c.val (fun _ _ => rfl), hweak d.val (fun j hj => (hagree j hj).symm)⟩

private theorem tope_adj_iff_hamming (c d : A.Chamber) :
    A.topeGraph.Adj c d ↔ hammingDist c.val d.val = 1 := by
  classical
  rw [A.facet_iff_one_flip, hammingDist, Finset.card_eq_one]
  constructor
  · rintro ⟨i, hi, ha⟩
    refine ⟨i, ?_⟩
    ext j
    by_cases hj : j = i
    · subst j
      simp [hi]
    · simp [hj, ha _ hj]
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_, fun j hj => ?_⟩
    · have h := congrArg (fun s : Finset ι => i ∈ s) hi
      simpa using h
    · have h := congrArg (fun s : Finset ι => j ∈ s) hi
      simpa [hj] using h

end CentralArrangement

abbrev Ambient (t : ℕ) := Fin 3 ⊕ Fin t → ℝ
abbrev Walls (t : ℕ) := Fin 4 ⊕ Fin t

private def coord (t : ℕ) (i : Fin 3 ⊕ Fin t) : Ambient t →L[ℝ] ℝ :=
  ContinuousLinearMap.proj i

private def forms (t : ℕ) : Walls t → Ambient t →L[ℝ] ℝ :=
  Sum.elim (Fin.lastCases (-∑ i : Fin 3, coord t (.inl i))
    (fun i => coord t (.inl i))) (fun i => coord t (.inr i))

private theorem forms_left (t : ℕ) (i : Fin 3) (x : Ambient t) :
    forms t (.inl i.castSucc) x = x (.inl i) := by simp [forms, coord]

private theorem forms_right (t : ℕ) (i : Fin t) (x : Ambient t) :
    forms t (.inr i) x = x (.inr i) := rfl

private theorem forms_sum (t : ℕ) (x : Ambient t) :
    (∑ i : Fin 4, forms t (.inl i) x) = 0 := by
  rw [Fin.sum_univ_castSucc]
  simp only [forms_left]
  change (∑ i : Fin 3, x (.inl i)) + (forms t (.inl (Fin.last 3))) x = 0
  simp only [forms, Sum.elim_inl, Fin.lastCases_last]
  rw [ContinuousLinearMap.neg_apply, ContinuousLinearMap.sum_apply]
  simp [coord]

private def point {t : ℕ} (a : Fin 4 → ℝ) (b : Fin t → ℝ) : Ambient t :=
  Sum.elim (fun i => a i.castSucc) b

private theorem forms_point {t : ℕ} (a : Fin 4 → ℝ) (b : Fin t → ℝ)
    (ha : ∑ i, a i = 0) (i : Walls t) :
    forms t i (point a b) = Sum.elim a b i := by
  cases i with
  | inr j => rfl
  | inl j =>
    induction j using Fin.lastCases with
    | cast i => exact forms_left t i _
    | last =>
      have h := forms_sum t (point a b)
      rw [Fin.sum_univ_castSucc] at h ha
      simp only [forms_left] at h
      change (∑ i : Fin 3, a i.castSucc) +
        (forms t (.inl (Fin.last 3))) (point a b) = 0 at h
      change forms t (.inl (Fin.last 3)) (point a b) = a (Fin.last 3)
      linarith

private theorem distinguishForms {t : ℕ} (i j : Walls t) (h : i ≠ j) :
    ∃ x, forms t i x = 0 ∧ forms t j x = 1 := by
  classical
  cases j with
  | inr j =>
    let b : Fin t → ℝ := Pi.single j 1
    have hp := forms_point (0 : Fin 4 → ℝ) b (by simp)
    refine ⟨point 0 b, ?_, ?_⟩
    · cases i with
      | inl k => simp [hp]
      | inr k =>
        have hk : k ≠ j := fun e => h (congrArg Sum.inr e)
        simp [hp, b, Pi.single_eq_of_ne hk]
    · simp [hp, b]
  | inl j =>
    have hn : ∀ i j : Fin 4, ∃ k : Fin 4, k ≠ i ∧ k ≠ j := by decide
    let m := Sum.elim id (fun _ : Fin t => j) i
    obtain ⟨k, hkm, hkj⟩ := hn m j
    let a : Fin 4 → ℝ := Pi.single j 1 - Pi.single k 1
    have ha : ∑ l, a l = 0 := by simp [a, sum_sub_distrib, Pi.single_apply]
    have hp := forms_point a (0 : Fin t → ℝ) ha
    refine ⟨point a 0, ?_, ?_⟩
    · cases i with
      | inr l => simp [hp]
      | inl l =>
        have hlj : l ≠ j := fun e => h (congrArg Sum.inl e)
        have hlk : l ≠ k := hkm.symm
        simp [hp, a, Pi.single_eq_of_ne hlj, Pi.single_eq_of_ne hlk]
    · simp [hp, a, Pi.single_eq_of_ne hkj.symm]

def coordinateArrangement (t : ℕ) : CentralArrangement (Fin 3 ⊕ Fin t) (Walls t) where
  form := forms t
  nonzero j := by
    have hn : ∀ j : Fin 4, ∃ i : Fin 4, i ≠ j := by decide
    have other : ∃ i : Walls t, i ≠ j := by
      cases j with
      | inr j => exact ⟨.inl 0, by simp⟩
      | inl j =>
        obtain ⟨i, hi⟩ := hn j
        exact ⟨.inl i, by simpa using hi⟩
    obtain ⟨i, hi⟩ := other
    obtain ⟨x, _, hx⟩ := distinguishForms i j hi
    intro h
    rw [h, ContinuousLinearMap.zero_apply] at hx
    norm_num at hx
  distinct := by
    intro i j he
    by_contra h
    obtain ⟨x, hi, hj⟩ := distinguishForms i j h
    change (forms t i).toLinearMap.ker = (forms t j).toLinearMap.ker at he
    have hx : x ∈ (forms t j).toLinearMap.ker := he ▸ hi
    change forms t j x = 0 at hx
    rw [hj] at hx
    norm_num at hx

private theorem coordinate_rank (t : ℕ) : (coordinateArrangement t).rank = 3 + t := by
  unfold CentralArrangement.rank
  rw [LinearMap.finrank_range_of_inj]
  · simp [Module.finrank_pi]
  · intro x y h
    funext i
    cases i with
    | inl j =>
      have hj := congrFun h (Sum.inl j.castSucc)
      simpa [coordinateArrangement, forms_left] using hj
    | inr j =>
      have hj := congrFun h (Sum.inr j)
      simpa [coordinateArrangement, forms_right] using hj

private def signLabel {t : ℕ} (s : Base × Cube t) : Walls t → Bool :=
  Sum.elim (baseSign s.1) s.2

private theorem strict_pattern {t : ℕ} (s : Base × Cube t) :
    ((coordinateArrangement t).cell (signLabel s)).Nonempty := by
  classical
  let S := s.1.val
  let p : ℝ := S.card
  let a : Fin 4 → ℝ := fun i => if i ∈ S then 4 - p else -p
  let b : Fin t → ℝ := fun i => if s.2 i then 1 else -1
  have hp : 0 < p := by
    dsimp [p, S]
    exact_mod_cast s.1.property.1
  have hp4 : p < 4 := by
    dsimp [p, S]
    exact_mod_cast s.1.property.2
  have hcard : ((Sᶜ).card : ℝ) = 4 - p := by
    rw [Finset.card_compl, Fintype.card_fin, Nat.cast_sub s.1.property.2.le]
    norm_num [p, S]
  have ha : ∑ i, a i = 0 := by
    change (∑ i : Fin 4, if i ∈ S then 4 - p else -p) = 0
    have hS : univ.filter (fun i : Fin 4 => i ∈ S) = S := by ext i; simp
    have hSc : univ.filter (fun i : Fin 4 => i ∉ S) = Sᶜ := by ext i; simp
    rw [sum_ite, hS, hSc, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, hcard]
    change p * (4 - p) + (4 - p) * -p = 0
    ring
  refine ⟨point a b, ?_⟩
  intro i
  cases i with
  | inl j =>
    by_cases h : j ∈ S
    · simpa [CentralArrangement.signed, coordinateArrangement, forms_point a b ha,
        signLabel, baseSign, a, S, h] using sub_pos.mpr hp4
    · simpa [CentralArrangement.signed, coordinateArrangement, forms_point a b ha,
        signLabel, baseSign, a, S, h] using hp
  | inr j =>
    cases h : s.2 j <;>
      norm_num [CentralArrangement.signed, coordinateArrangement, forms_point a b ha,
        signLabel, b, h]

private theorem nonconstant {t : ℕ} (c : (coordinateArrangement t).Chamber) :
    0 < (univ.filter fun i : Fin 4 => c.val (.inl i) = true).card ∧
    (univ.filter fun i : Fin 4 => c.val (.inl i) = true).card < 4 := by
  classical
  obtain ⟨x, hx⟩ := c.property
  have hsum := forms_sum t x
  have hnpos : ∃ i : Fin 4, c.val (.inl i) = true := by
    by_contra! h
    have hn (i : Fin 4) : forms t (.inl i) x < 0 := by
      have hi := hx (.inl i)
      have hb : c.val (.inl i) = false := by simpa using h i
      simpa [CentralArrangement.signed, coordinateArrangement, hb] using hi
    have hs := sum_neg (s := univ) (fun i _ => hn i) (by simp)
    linarith
  have hnneg : ∃ i : Fin 4, c.val (.inl i) ≠ true := by
    by_contra! h
    have hp (i : Fin 4) : 0 < forms t (.inl i) x := by
      have hi := hx (.inl i)
      simpa [CentralArrangement.signed, coordinateArrangement, h i] using hi
    have hs := sum_pos (s := univ) (fun i _ => hp i) (by simp)
    linarith
  obtain ⟨ip, hip⟩ := hnpos
  obtain ⟨im, him⟩ := hnneg
  let S := univ.filter fun i : Fin 4 => c.val (.inl i) = true
  have hproper : S ⊂ (univ : Finset (Fin 4)) := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _, ?_⟩
    intro he
    have hm : im ∈ S := he ▸ mem_univ im
    exact him (mem_filter.mp hm).2
  exact ⟨card_pos.mpr ⟨ip, by simp [S, hip]⟩, by simpa using Finset.card_lt_card hproper⟩

private noncomputable def chamberEquiv (t : ℕ) :
    Base × Cube t ≃ (coordinateArrangement t).Chamber where
  toFun v := ⟨signLabel v, strict_pattern v⟩
  invFun c := (⟨univ.filter fun i => c.val (.inl i) = true, nonconstant c⟩, fun j => c.val (.inr j))
  left_inv v := by
    apply Prod.ext
    · apply Subtype.ext
      ext i
      simp [signLabel, baseSign]
    · rfl
  right_inv c := by
    apply Subtype.ext
    funext i
    cases i with
    | inl j => simp [signLabel, baseSign]
    | inr j => rfl

private theorem hamming_sum {ι κ : Type} [Fintype ι] [Fintype κ]
    (a b : ι → Bool) (c d : κ → Bool) :
    hammingDist (Sum.elim a c) (Sum.elim b d) = hammingDist a b + hammingDist c d := by
  classical
  simp only [hammingDist, card_filter]
  rw [Fintype.sum_sum_type]
  rfl

noncomputable def coordinateTopeIso (t : ℕ) :
    modelGraph t ≃g (coordinateArrangement t).topeGraph where
  toEquiv := chamberEquiv t
  map_rel_iff' := by
    intro x y
    rw [(coordinateArrangement t).tope_adj_iff_hamming]
    change (hammingDist (signLabel x) (signLabel y) = 1) ↔
      (baseGraph.Adj x.1 y.1 ∧ x.2 = y.2 ∨ (cubeGraph t).Adj x.2 y.2 ∧ x.1 = y.1)
    rw [signLabel, signLabel, hamming_sum]
    change _ ↔ (hammingDist (baseSign x.1) (baseSign y.1) = 1 ∧ x.2 = y.2 ∨
      hammingDist x.2 y.2 = 1 ∧ x.1 = y.1)
    have h₁ : hammingDist (baseSign x.1) (baseSign y.1) = 0 ↔ x.1 = y.1 := by
      simp [hammingDist_eq_zero, baseSign_injective.eq_iff]
    have h₂ : hammingDist x.2 y.2 = 0 ↔ x.2 = y.2 := hammingDist_eq_zero
    rw [← h₁, ← h₂]
    omega

noncomputable section

open scoped Classical
abbrev QPoly := Polynomial ℚ
abbrev QFunc := RatFunc ℚ

private abbrev embed : QPoly →+* QFunc := algebraMap _ _

private def similarityPolynomial {V : Type} [Fintype V] (G : SimpleGraph V) :
    Matrix V V QPoly :=
  .of fun u v => if G.Reachable u v then X ^ G.dist u v else 0

def similarity {V : Type} [Fintype V] (G : SimpleGraph V) : Matrix V V QFunc :=
  embed.mapMatrix (similarityPolynomial G)

private theorem similarityPolynomial_at_zero {V : Type} [Fintype V] (G : SimpleGraph V) :
    (evalRingHom (0 : ℚ)).mapMatrix (similarityPolynomial G) = 1 := by
  ext u v
  by_cases h : u = v
  · subst v
    simp [similarityPolynomial, one_apply]
  · by_cases hr : G.Reachable u v
    · have hd := (G.dist_ne_zero_iff_ne_and_reachable (u := u) (v := v)).mpr ⟨h, hr⟩
      simp [similarityPolynomial, one_apply, h, hr, hd]
    · simp [similarityPolynomial, one_apply, h, hr]

private theorem similarity_det_ne_zero {V : Type} [Fintype V] (G : SimpleGraph V) :
    (similarity G).det ≠ 0 := by
  have hpoly : (similarityPolynomial G).det ≠ 0 := by
    intro h
    have he := (evalRingHom (0 : ℚ)).map_det (similarityPolynomial G)
    rw [h, map_zero, similarityPolynomial_at_zero, det_one] at he
    norm_num at he
  rw [similarity, ← RingHom.map_det]
  exact fun h => hpoly ((RatFunc.algebraMap_injective ℚ) (h.trans embed.map_zero.symm))

/-- Graph magnitude is the sum of the entries of the inverse of its similarity matrix. -/
def magnitude {V : Type} [Fintype V] (G : SimpleGraph V) : QFunc :=
  ∑ v, ((similarity G)⁻¹ *ᵥ fun _ => 1) v

private theorem magnitude_eq_weighting {V : Type} [Fintype V] (G : SimpleGraph V)
    (w : V → QFunc) (hw : similarity G *ᵥ w = fun _ => 1) : magnitude G = ∑ v, w v := by
  have he : (similarity G)⁻¹ *ᵥ (fun _ => 1) = w := by
    rw [← hw, mulVec_mulVec, nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr
      (similarity_det_ne_zero G)), one_mulVec]
  simp [magnitude, he]

def VertexTransitive {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ u v, ∃ e : G ≃g G, e u = v

private theorem iso_dist {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : G ≃g H) (u v : V) : H.dist (e u) (e v) = G.dist u v := by
  have le_of_reachable {A B : Type} {F : SimpleGraph A} {K : SimpleGraph B}
      (f : F →g K) {x y : A} (hr : F.Reachable x y) :
      K.dist (f x) (f y) ≤ F.dist x y := by
    obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
    calc
      K.dist (f x) (f y) ≤ (p.map f).length := dist_le _
      _ = F.dist x y := by simpa using hp
  by_cases hr : G.Reachable u v
  · have hf := le_of_reachable e.toHom hr
    have hg := le_of_reachable e.symm.toHom
      ((Iso.reachable_iff (φ := e)).mpr hr)
    exact le_antisymm hf (by simpa using hg)
  · have hn : ¬ H.Reachable (e u) (e v) := mt (Iso.reachable_iff (φ := e)).mp hr
    rw [dist_eq_zero_of_not_reachable hr, dist_eq_zero_of_not_reachable hn]

private def denominator (t : ℕ) : QPoly := (1 + X) ^ (t + 2) * (1 + X ^ 4)

private def numerator (t : ℕ) : QPoly := 2 ^ t * (14 - 20 * X + 14 * X ^ 2)

private def weightNumerator {R : Type*} [Ring R] (q : R) (s : Base) : R :=
  if middle s then 1 - 2 * q + q ^ 2 else 1 - q + q ^ 2

private theorem weighted_base_row {R : Type*} [CommRing R] (q : R) (s : Base) :
    (∑ u : Base, q ^ hammingDist (baseSign s) (baseSign u) * weightNumerator q u) =
      (1 + q) ^ 2 * (1 + q ^ 4) := by
  have hs : (∑ u : Base, q ^ hammingDist (baseSign s) (baseSign u) * weightNumerator q u) =
      (∑ u : Base, if middle u = false then q ^ hammingDist (baseSign s) (baseSign u) else 0) *
        (1 - q + q ^ 2) +
      (∑ u : Base, if middle u = true then q ^ hammingDist (baseSign s) (baseSign u) else 0) *
        (1 - 2 * q + q ^ 2) := by
    simp only [sum_mul, ← sum_add_distrib]
    apply sum_congr rfl
    intro u _
    cases h : middle u <;> simp [weightNumerator, h]
  rw [hs, base_row, base_row]
  cases middle s <;> simp only [Bool.false_eq_true, Bool.true_eq, ↓reduceIte] <;> ring

private theorem total_base_weight {R : Type*} [CommRing R] (q : R) :
    (∑ u : Base, weightNumerator q u) = 14 - 20 * q + 14 * q ^ 2 := by
  have h : (∑ u : Base, weightNumerator q u) = 8 * (1 - q + q ^ 2) + 6 * (1 - 2 * q + q ^ 2) := by
    rw [← sum_filter_add_sum_filter_not univ (fun u : Base => middle u = true)]
    have hf : (univ.filter fun u : Base => ¬ middle u = true) =
        (univ.filter fun u : Base => middle u = false) := by
      ext u
      cases h : middle u <;> simp [h]
    rw [hf]
    have hs (b : Bool) : (∑ u ∈ univ.filter (fun u : Base => middle u = b),
        weightNumerator q u) =
        ((univ.filter fun u : Base => middle u = b).card : R) *
          (if b then 1 - 2 * q + q ^ 2 else 1 - q + q ^ 2) := by
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl fun u hu => by rw [weightNumerator, (mem_filter.mp hu).2]
    rw [hs true, hs false, base_class_count, base_class_count]
    simp [add_comm]
  rw [h]
  ring

private theorem denominator_ne_zero (t : ℕ) : embed (denominator t) ≠ 0 := by
  intro h
  have hp := (RatFunc.algebraMap_injective ℚ) (h.trans embed.map_zero.symm)
  have he := congrArg (evalRingHom (0 : ℚ)) hp
  simp [denominator] at he

private theorem model_reachable (t : ℕ) (u v : Base × Cube t) : (modelGraph t).Reachable u v := by
  by_cases h : u = v
  · subst v
    exact Reachable.refl _
  · apply Reachable.of_dist_ne_zero
    rw [modelGraph_dist]
    intro hz
    apply h
    have h₁ : hammingDist (baseSign u.1) (baseSign v.1) = 0 := by omega
    have h₂ : hammingDist u.2 v.2 = 0 := by omega
    exact Prod.ext (baseSign_injective (hammingDist_eq_zero.mp h₁)) (hammingDist_eq_zero.mp h₂)

private theorem model_weight_rows (q : QFunc) (t : ℕ) (x : Base × Cube t) :
    (∑ y : Base × Cube t,
       q ^ (modelGraph t).dist x y * weightNumerator q y.1) =
      (1 + q) ^ (t + 2) * (1 + q ^ 4) := by
  simp only [Fintype.sum_prod_type, modelGraph_dist, pow_add]
  have hrow (u : Base) :
      (∑ v : Cube t, q ^ hammingDist (baseSign x.1) (baseSign u) * q ^ hammingDist x.2 v *
          weightNumerator q u) =
      (q ^ hammingDist (baseSign x.1) (baseSign u) * weightNumerator q u) * (1 + q) ^ t := by
    rw [← cube_row q t x.2, mul_sum]
    apply sum_congr rfl
    intro v _
    ring
  simp_rw [hrow]
  rw [← sum_mul, weighted_base_row]
  ring

private theorem coordinate_magnitude (t : ℕ) :
    magnitude (coordinateArrangement t).topeGraph = embed (numerator t) / embed (denominator t) := by
  let e := coordinateTopeIso t
  let q : QFunc := embed X
  let D := embed (denominator t)
  let w := fun u : (coordinateArrangement t).Chamber => weightNumerator q (e.symm u).1 / D
  have hD : D ≠ 0 := denominator_ne_zero t
  have hDp : D = (1 + q) ^ (t + 2) * (1 + q ^ 4) := by simp [D, denominator, q]
  have hr (x y : Base × Cube t) :
      (coordinateArrangement t).topeGraph.Reachable (e x) (e y) :=
    (Iso.reachable_iff (φ := e)).mpr (model_reachable t x y)
  have hsim (x y : Base × Cube t) :
      similarity (coordinateArrangement t).topeGraph (e x) (e y) =
        q ^ (modelGraph t).dist x y := by
    simp [similarity, similarityPolynomial, hr, iso_dist e, q]
  have hw : similarity (coordinateArrangement t).topeGraph *ᵥ w = fun _ => 1 := by
    funext u
    obtain ⟨x, rfl⟩ := e.surjective u
    change (∑ v, similarity (coordinateArrangement t).topeGraph (e x) v * w v) = 1
    rw [← e.toEquiv.sum_comp (fun v => similarity _ (e x) v * w v)]
    change (∑ y, similarity (coordinateArrangement t).topeGraph (e x) (e y) * w (e y)) = 1
    simp_rw [hsim, w, RelIso.symm_apply_apply, ← mul_div_assoc, ← sum_div,
      model_weight_rows, ← hDp, div_self hD]
  rw [magnitude_eq_weighting _ w hw, ← e.toEquiv.sum_comp w]
  change (∑ y : Base × Cube t, w (e y)) = _
  simp only [w, RelIso.symm_apply_apply, ← sum_div]
  congr 1
  rw [Fintype.sum_prod_type]
  simp only [sum_const, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul,
    ← mul_sum, total_base_weight]
  simp [numerator, q, map_ofNat]

private theorem pole_exclusion (t m : ℕ) (hm : m ≠ 0) (h8 : ¬ m ∣ 8) :
    ¬ cyclotomic m ℚ ∣ (magnitude (coordinateArrangement t).topeGraph).denom := by
  rw [coordinate_magnitude]
  intro h
  have hd := h.trans (RatFunc.denom_div_dvd (numerator t) (denominator t))
  let ζ := Complex.exp (2 * Real.pi * Complex.I / m)
  have hp : IsPrimitiveRoot ζ m := Complex.isPrimitiveRoot_exp m hm
  have hz : (cyclotomic m ℚ).eval₂ (algebraMap ℚ ℂ) ζ = 0 := by
    rw [← eval_map, map_cyclotomic]
    exact (isRoot_cyclotomic_iff_charZero (Nat.pos_of_ne_zero hm)).mpr hp
  have he := eval₂_eq_zero_of_dvd_of_eval₂_eq_zero (algebraMap ℚ ℂ) ζ hd hz
  have hzero : (1 + ζ) ^ (t + 2) * (1 + ζ ^ 4) = 0 := by
    simpa [denominator] using he
  apply h8
  apply (hp.pow_eq_one_iff_dvd 8).mp
  rcases mul_eq_zero.mp hzero with h₂ | h₈
  · have hneg : ζ = -1 := by linear_combination eq_zero_of_pow_eq_zero h₂
    rw [hneg]
    norm_num
  · have hneg : ζ ^ 4 = -1 := by linear_combination h₈
    rw [show 8 = 4 * 2 by decide, pow_mul, hneg]
    norm_num

private theorem coordinate_nontransitive (t : ℕ) :
    ¬ VertexTransitive (coordinateArrangement t).topeGraph := by
  intro h
  let e := coordinateTopeIso t
  apply modelGraph_nontransitive t
  intro u v
  obtain ⟨f, hf⟩ := h (e u) (e v)
  exact ⟨(e.trans f).trans e.symm, by simpa using congrArg e.symm hf⟩

private theorem coordinate_no_odd_pole (t : ℕ) (ht : 0 < t) (hr : Odd (3 + t)) :
    ¬ cyclotomic (2 * Fintype.card (Walls t)) ℚ ∣
      (magnitude (coordinateArrangement t).topeGraph).denom := by
  simp only [Fintype.card_sum, Fintype.card_fin]
  have ht₂ : 2 ≤ t := by
    rw [Nat.odd_iff] at hr
    omega
  apply pole_exclusion _ _ (by omega)
  intro hd
  have hle := Nat.le_of_dvd (by decide : 0 < 8) hd
  omega

private theorem coordinate_no_even_pole (t : ℕ) (ht : 0 < t) (hr : Even (3 + t)) :
    ¬ cyclotomic (Fintype.card (Walls t)) ℚ ∣
      (magnitude (coordinateArrangement t).topeGraph).denom := by
  simp only [Fintype.card_sum, Fintype.card_fin]
  apply pole_exclusion _ _ (by omega)
  intro hd
  have hle := Nat.le_of_dvd (by decide : 0 < 8) hd
  have ht₄ : t ≤ 4 := by omega
  rw [Nat.even_iff] at hr
  have hcases : t = 1 ∨ t = 3 := by omega
  rcases hcases with rfl | rfl
  · exact (by decide : ¬ (4 + 1) ∣ 8) hd
  · exact (by decide : ¬ (4 + 3) ∣ 8) hd

/-- Koizumi–Liu Conjecture 7.1(1), also Liu Conjecture 5.1(1). -/
def oddClaim : Prop :=
  ∀ (κ ι : Type) [Fintype κ] [Fintype ι] (A : CentralArrangement κ ι),
    3 ≤ A.rank → Odd A.rank →
    (¬ VertexTransitive A.topeGraph ↔
      cyclotomic (2 * Fintype.card ι) ℚ ∣ (magnitude A.topeGraph).denom)

/-- Koizumi–Liu Conjecture 7.1(2), also Liu Conjecture 5.1(2). -/
def evenClaim : Prop :=
  ∀ (κ ι : Type) [Fintype κ] [Fintype ι] (A : CentralArrangement κ ι),
    4 ≤ A.rank → Even A.rank →
    (¬ VertexTransitive A.topeGraph ↔
      cyclotomic (Fintype.card ι) ℚ ∣ (magnitude A.topeGraph).denom)

private theorem refutesOdd : ¬ oddClaim := by
  intro h
  have hh := h _ _ (coordinateArrangement 2)
    (by simpa only [coordinate_rank] using (by decide : 3 ≤ 3 + 2))
    (by simpa only [coordinate_rank] using (by decide : Odd (3 + 2)))
  have hdiv := hh.mp (coordinate_nontransitive 2)
  exact coordinate_no_odd_pole 2 (by decide) (by decide) hdiv

private theorem refutesEven : ¬ evenClaim := by
  intro h
  have hh := h _ _ (coordinateArrangement 1) (by rw [coordinate_rank])
    (by simpa only [coordinate_rank] using (by decide : Even (3 + 1)))
  have hdiv := hh.mp (coordinate_nontransitive 1)
  exact coordinate_no_even_pole 1 (by decide) (by decide) hdiv

/-- The disjunction says that at least one of the two published equivalences holds universally. -/
def claim : Prop := oddClaim ∨ evenClaim

/-- Both published equivalences fail, at ranks five and four respectively. -/
theorem result : ¬ claim := fun h => h.elim refutesOdd refutesEven

end

end KoizumiLiu
