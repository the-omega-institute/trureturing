/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/Q5SmallIncidenceShape
   generality: G
   mirror-B: none(waiver:covered-by-q9-inactive-contact-fibre-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Data.Fintype.EquivFin]
   utility: none
   digest: Sparse bipartite incidence forces at least ten vertices at Gram eigenvalue five. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.Q5SmallCriticalComponent
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic

/-! Incidence bridge for the ordinary Gram obstruction. The imported module is
the prepared draft in ../five-cube-capacity/Q5SmallCriticalComponent.lean. -/

set_option autoImplicit false

namespace Q5SmallIncidenceShape

open scoped BigOperators Matrix
open Q5SmallCriticalComponent

section Incidence

variable {L R : Type*} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
variable (N : L → Finset R)

/-- Two rows cannot share two different columns. -/
def NoFour : Prop :=
  ∀ ⦃a b : L⦄, a ≠ b → ∀ ⦃r s : R⦄,
    r ∈ N a → r ∈ N b → s ∈ N a → s ∈ N b → r = s

/-- Three distinct rows cannot form a six-cycle through distinct columns. -/
def NoSix : Prop :=
  ∀ ⦃a b c : L⦄, a ≠ b → a ≠ c → b ≠ c → ∀ ⦃r s t : R⦄,
    r ∈ N a → r ∈ N b → s ∈ N b → s ∈ N c →
    t ∈ N c → t ∈ N a → r = s ∨ r = t ∨ s = t

def Meet (a b : L) : Prop := ∃ r, r ∈ N a ∧ r ∈ N b

theorem meet_symm {a b : L} (h : Meet N a b) : Meet N b a := by
  obtain ⟨r, ha, hb⟩ := h
  exact ⟨r, hb, ha⟩

def column (r : R) : Finset L := Finset.univ.filter (fun a => r ∈ N a)

@[simp] theorem mem_column {a : L} {r : R} :
    a ∈ column N r ↔ r ∈ N a := by simp [column]

noncomputable def off (a : L) : Finset L := by
  classical
  exact (Finset.univ.erase a).filter (fun b => Meet N a b)

@[simp] theorem mem_off {a b : L} :
    b ∈ off N a ↔ b ≠ a ∧ Meet N a b := by
  classical
  simp [off]

theorem off_card_bound (a : L) : (off N a).card ≤ Fintype.card L - 1 := by
  classical
  unfold off
  simpa [Finset.card_erase_of_mem (Finset.mem_univ a)] using
    Finset.card_filter_le (Finset.univ.erase a) (fun b => Meet N a b)

theorem inter_card_le_one (h4 : NoFour N) {a b : L} (hab : a ≠ b) :
    (N a ∩ N b).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro r hr s hs
  exact h4 hab (Finset.mem_inter.mp hr).1 (Finset.mem_inter.mp hr).2
    (Finset.mem_inter.mp hs).1 (Finset.mem_inter.mp hs).2

/-- A triangle in the projected graph is supported by exactly one column. -/
theorem triangle_column (h4 : NoFour N) (h6 : NoSix N)
    {a b c : L} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hab' : Meet N a b) (hbc' : Meet N b c) (hac' : Meet N a c) :
    ∃! r, r ∈ N a ∧ r ∈ N b ∧ r ∈ N c := by
  obtain ⟨r, ra, rb⟩ := hab'
  obtain ⟨s, sb, sc⟩ := hbc'
  obtain ⟨t, ta, tc⟩ := hac'
  have hrs : r = s := by
    rcases h6 hab hac hbc ra rb sb sc tc ta with h | h | h
    · exact h
    · subst t
      exact h4 hbc rb tc sb sc
    · subst t
      exact h4 hab ra rb ta sb
  subst s
  exact ⟨r, ⟨ra, rb, sc⟩, fun u hu => h4 hab hu.1 hu.2.1 ra rb⟩

/-- Two triangles sharing the pair a,b would require four rows in a column. -/
theorem no_two_triangles (h4 : NoFour N) (h6 : NoSix N)
    (hcol : ∀ r, (column N r).card ≤ 3)
    {a b c d : L}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (ab : Meet N a b) (ac : Meet N a c) (ad : Meet N a d)
    (bc : Meet N b c) (bd : Meet N b d) : False := by
  obtain ⟨r, hr, _⟩ := triangle_column N h4 h6 hab hac hbc ab bc ac
  obtain ⟨s, hs, _⟩ := triangle_column N h4 h6 hab had hbd ab bd ad
  have he : r = s := h4 hab hr.1 hr.2.1 hs.1 hs.2.1
  subst s
  have hc : 3 < (column N r).card :=
    Finset.three_lt_card_iff.mpr
      ⟨a, b, c, d, (mem_column N).mpr hr.1, (mem_column N).mpr hr.2.1,
        (mem_column N).mpr hr.2.2, (mem_column N).mpr hs.2.2,
        hab, hac, had, hbc, hbd, hcd⟩
  have := hcol r
  omega

/-- The central row's three neighbours can be ordered with at most the first
two adjacent. All its neighbours are distinct, and there are exactly four rows. -/
theorem three_off_neighbours_shape (h4 : NoFour N) (h6 : NoSix N)
    (hcol : ∀ r, (column N r).card ≤ 3)
    (hsmall : Fintype.card L ≤ 4) {a : L} (ha : 3 ≤ (off N a).card) :
    Fintype.card L = 4 ∧
    ∃ b c d, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      Meet N a b ∧ Meet N a c ∧ Meet N a d ∧
      ¬ Meet N b d ∧ ¬ Meet N c d := by
  have hbnd := off_card_bound N a
  have hc4 : Fintype.card L = 4 := by omega
  have hc3 : (off N a).card = 3 := by omega
  obtain ⟨b, c, d, hbc, hbd, hcd, hs⟩ := Finset.card_eq_three.mp hc3
  have hb : b ∈ off N a := by rw [hs]; simp
  have hc : c ∈ off N a := by rw [hs]; simp
  have hd : d ∈ off N a := by rw [hs]; simp
  obtain ⟨hba, ab⟩ := (mem_off N).mp hb
  obtain ⟨hca, ac⟩ := (mem_off N).mp hc
  obtain ⟨hda, ad⟩ := (mem_off N).mp hd
  have hab := Ne.symm hba
  have hac := Ne.symm hca
  have had := Ne.symm hda
  refine ⟨hc4, ?_⟩
  by_cases bc : Meet N b c
  · have nbd : ¬ Meet N b d := fun bd =>
      no_two_triangles N h4 h6 hcol hab hac had hbc hbd hcd ab ac ad bc bd
    have ncd : ¬ Meet N c d := fun cd =>
      no_two_triangles N h4 h6 hcol hac hab had hbc.symm hcd hbd ac ab ad
        (meet_symm N bc) cd
    exact ⟨b, c, d, hab, hac, had, hbc, hbd, hcd, ab, ac, ad, nbd, ncd⟩
  · by_cases bd : Meet N b d
    · have ndc : ¬ Meet N d c := fun dc =>
        no_two_triangles N h4 h6 hcol had hab hac hbd.symm hcd.symm hbc
          ad ab ac (meet_symm N bd) dc
      exact ⟨b, d, c, hab, had, hac, hbd, hbc, hcd.symm, ab, ad, ac, bc, ndc⟩
    · exact ⟨c, d, b, hac, had, hab, hcd, hbc.symm, hbd.symm, ac, ad, ab,
        fun cb => bc (meet_symm N cb), fun db => bd (meet_symm N db)⟩

/-- In a triangle with a pendant, at least one noncentral triangle row has
degree at most two if the right shore has at most five vertices. -/
theorem triangle_pendant_low_degree (h4 : NoFour N)
    (hrow : ∀ a, (N a).card ≤ 3) (hright : Fintype.card R ≤ 5)
    {a b c d : L} (hbc : b ≠ c) (ad : Meet N a d)
    (nbd : ¬ Meet N b d) (ncd : ¬ Meet N c d) :
    (N b).card ≤ 2 ∨ (N c).card ≤ 2 := by
  by_contra h
  push_neg at h
  obtain ⟨hbmin, hcmin⟩ := h
  have hb : (N b).card = 3 := by have := hrow b; omega
  have hc : (N c).card = 3 := by have := hrow c; omega
  have hi := inter_card_le_one N h4 hbc
  have hu := Finset.card_union_add_card_inter (N b) (N c)
  obtain ⟨s, _, sd⟩ := ad
  have hs : s ∉ N b ∪ N c := by
    intro hm
    rcases Finset.mem_union.mp hm with hm | hm
    · exact nbd ⟨s, hm, sd⟩
    · exact ncd ⟨s, hm, sd⟩
  have hcap := (insert s (N b ∪ N c)).card_le_univ
  rw [Finset.card_insert_of_notMem hs] at hcap
  omega

/-- The ordinary Gram entry is the number of common columns. -/
noncomputable def gram : Matrix L L ℝ := Matrix.of fun a b => ((N a ∩ N b).card : ℝ)

theorem gram_symm : (gram N).IsSymm := by
  apply Matrix.IsSymm.ext
  intro a b
  change ((N b ∩ N a).card : ℝ) = ((N a ∩ N b).card : ℝ)
  rw [Finset.inter_comm]

@[simp] theorem gram_diag (a : L) : gram N a a = ((N a).card : ℝ) := by
  simp [gram]

theorem gram_off_le_one (h4 : NoFour N) {a b : L} (hab : a ≠ b) :
    gram N a b ≤ 1 := by
  change ((N a ∩ N b).card : ℝ) ≤ 1
  exact_mod_cast inter_card_le_one N h4 hab

theorem gram_off_zero {a b : L} (h : ¬ Meet N a b) :
    gram N a b = 0 := by
  have he : N a ∩ N b = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro r hr
    exact h ⟨r, (Finset.mem_inter.mp hr).1, (Finset.mem_inter.mp hr).2⟩
  simp [gram, he]

theorem gram_off_one (h4 : NoFour N) {a b : L} (hab : a ≠ b)
    (h : Meet N a b) : gram N a b = 1 := by
  obtain ⟨r, ha, hb⟩ := h
  have hp : 0 < (N a ∩ N b).card :=
    Finset.card_pos.mpr ⟨r, Finset.mem_inter.mpr ⟨ha, hb⟩⟩
  have hl := inter_card_le_one N h4 hab
  have he : (N a ∩ N b).card = 1 := by omega
  simp [gram, he]

theorem gram_off_sum (h4 : NoFour N) (a : L) :
    (∑ b ∈ Finset.univ.erase a, gram N a b) = ((off N a).card : ℝ) := by
  classical
  rw [off, Finset.natCast_card_filter]
  apply Finset.sum_congr rfl
  intro b hb
  have hba := (Finset.mem_erase.mp hb).1
  by_cases h : Meet N a b
  · simp [h, gram_off_one N h4 hba.symm h]
  · simp [h, gram_off_zero N h]

/-- Count incidences on the two shores. -/
theorem incidence_count : (∑ a, (N a).card) = ∑ r, (column N r).card := by
  classical
  calc
    (∑ a, (N a).card) = ∑ a : L, ∑ r : R, if r ∈ N a then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro a _
      exact Finset.card_eq_sum_ite (Finset.subset_univ (N a))
    _ = ∑ r : R, ∑ a : L, if r ∈ N a then 1 else 0 := Finset.sum_comm
    _ = ∑ r, (column N r).card := by
      apply Finset.sum_congr rfl
      intro r _
      simp [column]

/-- If all projected degrees are two, the row equality forces too many
incidences for the available columns. -/
theorem no_regular_two (h4 : NoFour N) (h6 : NoSix N)
    (hsmall : Fintype.card L ≤ 4) (htotal : Fintype.card L + Fintype.card R ≤ 9)
    [Nonempty L] (hrow : ∀ a, (N a).card = 3) (hoff : ∀ a, (off N a).card = 2) :
    False := by
  classical
  let a₀ : L := Classical.choice inferInstance
  have hbound := off_card_bound N a₀
  have hn : 3 ≤ Fintype.card L := by have := hoff a₀; omega
  have hcount : (∑ r, (column N r).card) = 3 * Fintype.card L := by
    rw [← incidence_count N]
    simp [hrow, Nat.mul_comm]
  by_cases htri : ∃ r, 2 < (column N r).card
  · obtain ⟨r, hr⟩ := htri
    obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp hr
    have ra := (mem_column N).mp ha
    have rb := (mem_column N).mp hb
    have rc := (mem_column N).mp hc
    have hpair {x y z : L} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
        (rx : r ∈ N x) (ry : r ∈ N y) (rz : r ∈ N z) :
        off N x = {y, z} := by
      symm
      apply Finset.eq_of_subset_of_card_le
      · intro k hk
        simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl
        · exact (mem_off N).mpr ⟨hxy.symm, r, rx, ry⟩
        · exact (mem_off N).mpr ⟨hxz.symm, r, rx, rz⟩
      · simp [hoff, hyz]
    have oa := hpair hab hac hbc ra rb rc
    have ob := hpair hab.symm hbc hac rb ra rc
    have oc := hpair hac.symm hbc.symm hab rc ra rb
    have hall : ∀ d : L, d = a ∨ d = b ∨ d = c := by
      intro d
      by_contra hd
      push_neg at hd
      have hsub : off N d ⊆ Finset.univ \ ({a,b,c} : Finset L) := by
        intro e he
        obtain ⟨hed, de⟩ := (mem_off N).mp he
        have nd : d ∈ off N e := (mem_off N).mpr ⟨hed.symm, meet_symm N de⟩
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        rintro (rfl | rfl | rfl)
        · simpa [oa, hd.2.1, hd.2.2] using nd
        · simpa [ob, hd.1, hd.2.2] using nd
        · simpa [oc, hd.1, hd.2.1] using nd
      have hcard := Finset.card_le_card hsub
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ] at hcard
      simp [hoff, hab, hac, hbc] at hcard
      omega
    have huniv : (Finset.univ : Finset L) = {a,b,c} := by
      ext d
      simpa using hall d
    have hn3 : Fintype.card L = 3 := by
      rw [← Finset.card_univ, huniv]
      simp [hab, hac, hbc]
    have hcol1 (s : R) (hs : s ≠ r) : (column N s).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro x hx y hy
      by_contra hxy
      have rx : r ∈ N x := by rcases hall x with rfl | rfl | rfl <;> assumption
      have ry : r ∈ N y := by rcases hall y with rfl | rfl | rfl <;> assumption
      exact hs (h4 hxy ((mem_column N).mp hx) ((mem_column N).mp hy) rx ry)
    have hsum := Finset.sum_le_sum (s := Finset.univ.erase r)
      (f := fun s => (column N s).card) (g := fun _ => 1)
      (fun s hs => hcol1 s (Finset.mem_erase.mp hs).1)
    have hsplit := Finset.sum_erase_add Finset.univ (fun s => (column N s).card)
      (Finset.mem_univ r)
    have hcap := (column N r).card_le_univ
    simp [Finset.card_erase_of_mem (Finset.mem_univ r)] at hsum
    rw [hcount] at hsplit
    omega
  · push_neg at htri
    have hn4 : Fintype.card L = 4 := by
      by_contra hn4
      have hn3 : Fintype.card L = 3 := by omega
      have hoffAll (a : L) : off N a = Finset.univ.erase a := by
        apply Finset.eq_of_subset_of_card_le
        · intro b hb
          exact Finset.mem_erase.mpr ⟨((mem_off N).mp hb).1, Finset.mem_univ b⟩
        · simp [Finset.card_erase_of_mem (Finset.mem_univ a), hn3, hoff]
      obtain ⟨b, c, hbc, hset⟩ := Finset.card_eq_two.mp (hoff a₀)
      have hb : b ∈ off N a₀ := by rw [hset]; simp
      have hc : c ∈ off N a₀ := by rw [hset]; simp
      have hcb : c ∈ off N b := by rw [hoffAll]; simp [hbc.symm]
      obtain ⟨r, ⟨ra, rb, rc⟩, _⟩ :=
        triangle_column N h4 h6 ((mem_off N).mp hb).1.symm ((mem_off N).mp hc).1.symm
          hbc ((mem_off N).mp hb).2 ((mem_off N).mp hcb).2 ((mem_off N).mp hc).2
      have hr : 2 < (column N r).card := Finset.two_lt_card_iff.mpr
        ⟨a₀, b, c, (mem_column N).mpr ra, (mem_column N).mpr rb,
          (mem_column N).mpr rc, ((mem_off N).mp hb).1.symm, ((mem_off N).mp hc).1.symm, hbc⟩
      exact (not_lt_of_ge (htri r)) hr
    have hsum := Finset.sum_le_sum (s := Finset.univ)
      (f := fun r => (column N r).card) (g := fun _ => 2)
      (fun r _ => htri r)
    simp [hcount, Nat.mul_comm] at hsum
    omega

/-- Carry the positive eigen-equation to a chosen ordering of four rows. -/
private theorem relabel_eigen {v : L → ℝ}
    (hv : gram N *ᵥ v = (5 : ℝ) • v)
    (hcard : Fintype.card L = 4) (f : Fin 4 → L) (hf : Function.Injective f) :
    (Matrix.of (fun i j : Fin 4 => gram N (f i) (f j))).IsSymm ∧
      (Matrix.of (fun i j : Fin 4 => gram N (f i) (f j))) *ᵥ
        (fun i => v (f i)) = (5 : ℝ) • (fun i => v (f i)) := by
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, by simp [hcard]⟩
  constructor
  · apply Matrix.IsSymm.ext
    intro i j
    exact (gram_symm N).apply (f i) (f j)
  · funext i
    rw [Matrix.mulVec_apply_eq_sum]
    change (∑ j, gram N (f i) (f j) * v (f j)) = 5 * v (f i)
    rw [hbij.sum_comp (fun j => gram N (f i) j * v j)]
    have hi := congrFun hv (f i)
    rw [Matrix.mulVec_apply_eq_sum] at hi
    exact hi

private theorem four_order_injective {a b c d : L}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    Function.Injective (![a,b,c,d] : Fin 4 → L) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;>
    first
    | rfl
    | exact (hab hij).elim
    | exact (hab.symm hij).elim
    | exact (hac hij).elim
    | exact (hac.symm hij).elim
    | exact (had hij).elim
    | exact (had.symm hij).elim
    | exact (hbc hij).elim
    | exact (hbc.symm hij).elim
    | exact (hbd hij).elim
    | exact (hbd.symm hij).elim
    | exact (hcd hij).elim
    | exact (hcd.symm hij).elim

private theorem ordered_star_false (h4 : NoFour N)
    (hrow : ∀ a, (N a).card ≤ 3) (hcard : Fintype.card L = 4)
    {v : L → ℝ} (hpos : ∀ a, 0 < v a) (hv : gram N *ᵥ v = (5 : ℝ) • v)
    {a b c d : L} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (nbc : ¬ Meet N b c) (nbd : ¬ Meet N b d) (ncd : ¬ Meet N c d) :
    False := by
  let f : Fin 4 → L := ![a,b,c,d]
  have hf : Function.Injective f := four_order_injective hab hac had hbc hbd hcd
  obtain ⟨hs, he⟩ := relabel_eigen N hv hcard f hf
  have hdg (x : L) : gram N x x ≤ 3 := by
    rw [gram_diag]
    exact_mod_cast hrow x
  have hcb : ¬ Meet N c b := fun h => nbc (meet_symm N h)
  have hdb : ¬ Meet N d b := fun h => nbd (meet_symm N h)
  have hdc : ¬ Meet N d c := fun h => ncd (meet_symm N h)
  apply no_positive_eigenvector_star hs (fun i => hpos (f i)) he
  intro i j
  fin_cases i <;> fin_cases j
  · exact hdg a
  · exact gram_off_le_one N h4 hab
  · exact gram_off_le_one N h4 hac
  · exact gram_off_le_one N h4 had
  · exact gram_off_le_one N h4 hab.symm
  · exact hdg b
  · exact le_of_eq (gram_off_zero N nbc)
  · exact le_of_eq (gram_off_zero N nbd)
  · exact gram_off_le_one N h4 hac.symm
  · exact le_of_eq (gram_off_zero N hcb)
  · exact hdg c
  · exact le_of_eq (gram_off_zero N ncd)
  · exact gram_off_le_one N h4 had.symm
  · exact le_of_eq (gram_off_zero N hdb)
  · exact le_of_eq (gram_off_zero N hdc)
  · exact hdg d

private theorem ordered_pendant_false (h4 : NoFour N)
    (hrow : ∀ a, (N a).card ≤ 3) (hcard : Fintype.card L = 4)
    {v : L → ℝ} (hpos : ∀ a, 0 < v a) (hv : gram N *ᵥ v = (5 : ℝ) • v)
    {a b c d : L} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d)
    (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d)
    (hclow : (N c).card ≤ 2)
    (nbd : ¬ Meet N b d) (ncd : ¬ Meet N c d) :
    False := by
  let f : Fin 4 → L := ![a,b,c,d]
  have hf : Function.Injective f := four_order_injective hab hac had hbc hbd hcd
  obtain ⟨hs, he⟩ := relabel_eigen N hv hcard f hf
  have hdg (x : L) : gram N x x ≤ 3 := by
    rw [gram_diag]
    exact_mod_cast hrow x
  have hlow : gram N c c ≤ 2 := by
    rw [gram_diag]
    exact_mod_cast hclow
  have hdb : ¬ Meet N d b := fun h => nbd (meet_symm N h)
  have hdc : ¬ Meet N d c := fun h => ncd (meet_symm N h)
  apply no_positive_eigenvector_triangle_pendant hs (fun i => hpos (f i)) he
  intro i j
  fin_cases i <;> fin_cases j
  · exact hdg a
  · exact gram_off_le_one N h4 hab
  · exact gram_off_le_one N h4 hac
  · exact gram_off_le_one N h4 had
  · exact gram_off_le_one N h4 hab.symm
  · exact hdg b
  · exact gram_off_le_one N h4 hbc
  · exact le_of_eq (gram_off_zero N nbd)
  · exact gram_off_le_one N h4 hac.symm
  · exact gram_off_le_one N h4 hbc.symm
  · exact hlow
  · exact le_of_eq (gram_off_zero N ncd)
  · exact gram_off_le_one N h4 had.symm
  · exact le_of_eq (gram_off_zero N hdb)
  · exact le_of_eq (gram_off_zero N hdc)
  · exact hdg d

/-- The Gram of a nonempty small incidence shore has no strictly positive
eigenvector at five. This uses only the two girth exclusions and degree bounds. -/
theorem no_positive_eigenvector_incidence [Nonempty L]
    (hsmall : Fintype.card L ≤ 4)
    (htotal : Fintype.card L + Fintype.card R ≤ 9)
    (hrow : ∀ a, (N a).card ≤ 3) (hcol : ∀ r, (column N r).card ≤ 3)
    (h4 : NoFour N) (h6 : NoSix N)
    {v : L → ℝ} (hpos : ∀ a, 0 < v a) (hv : gram N *ᵥ v = (5 : ℝ) • v) :
    False := by
  classical
  by_cases hbig : ∃ a, 3 ≤ (off N a).card
  · obtain ⟨a, ha⟩ := hbig
    obtain ⟨hcard, b, c, d, hab, hac, had, hbc, hbd, hcd,
      ab, ac, ad, nbd, ncd⟩ :=
      three_off_neighbours_shape N h4 h6 hcol hsmall ha
    by_cases bc : Meet N b c
    · have hright : Fintype.card R ≤ 5 := by omega
      rcases triangle_pendant_low_degree N h4 hrow hright hbc ad nbd ncd with hb | hc
      · exact ordered_pendant_false N h4 hrow hcard hpos hv hac hab had
          hbc.symm hcd hbd hb ncd nbd
      · exact ordered_pendant_false N h4 hrow hcard hpos hv hab hac had
          hbc hbd hcd hc nbd ncd
    · exact ordered_star_false N h4 hrow hcard hpos hv hab hac had hbc hbd hcd bc nbd ncd
  · push_neg at hbig
    have hdiag (a : L) : gram N a a ≤ 3 := by
      rw [gram_diag]
      exact_mod_cast hrow a
    have hoffbound (a : L) : (∑ b ∈ Finset.univ.erase a, gram N a b) ≤ 2 := by
      rw [gram_off_sum N h4]
      have hn : (off N a).card ≤ 2 := by have := hbig a; omega
      exact_mod_cast hn
    have heq (a : L) : (N a).card = 3 ∧ (off N a).card = 2 := by
      obtain ⟨hd, ho⟩ := diag_eq_three_and_offDiag_sum_eq_two
        (gram_symm N) hpos hv hdiag hoffbound a
      rw [gram_diag] at hd
      rw [gram_off_sum N h4] at ho
      constructor
      · exact_mod_cast hd
      · exact_mod_cast ho
    exact no_regular_two N h4 h6 hsmall htotal (fun a => (heq a).1) (fun a => (heq a).2)

end Incidence

section Matrix

variable {L R : Type*} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]

/-- Convert a real incidence matrix with entries zero or one to its row sets. -/
noncomputable def rows (B : Matrix L R ℝ) (a : L) : Finset R := by
  classical
  exact Finset.univ.filter (fun r => B a r = 1)

@[simp] theorem mem_rows (B : Matrix L R ℝ) {a : L} {r : R} :
    r ∈ rows B a ↔ B a r = 1 := by
  classical
  simp [rows]

theorem gram_eq_mul_transpose (B : Matrix L R ℝ)
    (h01 : ∀ a r, B a r = 0 ∨ B a r = 1) :
    gram (rows B) = B * Bᵀ := by
  classical
  ext a b
  rw [Matrix.mul_apply]
  simp only [Matrix.transpose_apply, gram]
  calc
    ((rows B a ∩ rows B b).card : ℝ) =
        ∑ r : R, if r ∈ rows B a ∩ rows B b then (1 : ℝ) else 0 := by
      rw [Finset.sum_boole, Finset.filter_univ_mem]
    _ = ∑ r : R, B a r * B b r := by
      apply Finset.sum_congr rfl
      intro r _
      rcases h01 a r with h | h <;> rcases h01 b r with k | k <;>
        simp [Finset.mem_inter, h, k]

/-- Ordinary bipartite Gram obstruction for at most nine vertices. The left
shore is the chosen nonempty shore of size at most four. -/
theorem no_positive_eigenvector_ordinary_gram [Nonempty L]
    (B : Matrix L R ℝ) (h01 : ∀ a r, B a r = 0 ∨ B a r = 1)
    (hsmall : Fintype.card L ≤ 4)
    (htotal : Fintype.card L + Fintype.card R ≤ 9)
    (hrow : ∀ a, (rows B a).card ≤ 3)
    (hcol : ∀ r, (column (rows B) r).card ≤ 3)
    (h4 : NoFour (rows B)) (h6 : NoSix (rows B))
    {v : L → ℝ} (hpos : ∀ a, 0 < v a) (hv : (B * Bᵀ) *ᵥ v = (5 : ℝ) • v) :
    False := by
  exact no_positive_eigenvector_incidence (rows B) hsmall htotal hrow hcol h4 h6
    hpos (by simpa [gram_eq_mul_transpose B h01] using hv)

end Matrix

end Q5SmallIncidenceShape
