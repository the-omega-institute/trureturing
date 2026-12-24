/- GID: D5/S3/Combinatorics/Graph/DaillyReconstruction/SpiderIncidence
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/DaillyReconstruction/SpiderIncidence
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected, mathlib/module/Mathlib.Order.Interval.Finset.Fin, mathlib/module/Mathlib.Data.Fin.VecNotation, mathlib/module/Mathlib.Algebra.BigOperators.Group.Finset.Sigma, mathlib/module/Mathlib.Algebra.Polynomial.Basic, mathlib/module/Mathlib.Algebra.BigOperators.Ring.Finset, mathlib/module/Mathlib.Data.Fintype.BigOperators]
   utility: none
   digest: Connected induced vertex sets give explicit rooted incidence polynomials for spiders. -/

import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators

/-! Subdivided stars and the incidence polynomial of connected induced vertex sets.
A rooted set is enumerated by an interval on one arm or by a prefix on every arm. -/

namespace D5.S3.Combinatorics.Graph.DaillyReconstruction

section
open SimpleGraph
open scoped BigOperators

variable {ι : Type*} {L : ι → ℕ}

/-- A center and disjoint arms, indexed by distance from the center minus one. -/
abbrev Vertex (L : ι → ℕ) := Option (Σ a, Fin (L a))

def arm (a : ι) (j : Fin (L a)) : Vertex L := some ⟨a, j⟩

/-- The paper's subdivided star with one arm of length `L a` for each `a`. -/
def spider (L : ι → ℕ) : SimpleGraph (Vertex L) where
  Adj u v := match u, v with
    | none, none => False
    | none, some q => q.2.val = 0
    | some p, none => p.2.val = 0
    | some p, some q => p.1 = q.1 ∧
        (p.2.val + 1 = q.2.val ∨ q.2.val + 1 = p.2.val)
  symm := by
    constructor
    intro u v h
    cases u <;> cases v
    · exact h
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩
  loopless := by
    constructor
    intro u h
    obtain _ | ⟨a, j⟩ := u
    · exact h
    · change a = a ∧ (j.val + 1 = j.val ∨ j.val + 1 = j.val) at h
      omega

variable [DecidableEq ι]

private def depth (a : ι) : Vertex L → ℕ
  | none => 0
  | some p => if p.1 = a then p.2.val + 1 else 0

private theorem depth_at_arm (a : ι) (j : Fin (L a)) :
    depth a (arm a j) = j.val + 1 := by
  simp [depth, arm]

private theorem depth_eq_of_pos {a : ι} {j : Fin (L a)} {v : Vertex L}
    (h : depth a v = j.val + 1) : v = arm a j := by
  cases v with
  | none => change 0 = j.val + 1 at h; omega
  | some v =>
    obtain ⟨b, k⟩ := v
    by_cases hb : b = a
    · subst b
      simp only [depth, ↓reduceIte, add_left_inj] at h
      have : k = j := Fin.ext h
      subst k
      rfl
    · simp [depth, hb] at h

private theorem depth_step (a : ι) {u v : Vertex L} (h : (spider L).Adj u v) :
    depth a u ≤ depth a v + 1 ∧ depth a v ≤ depth a u + 1 := by
  cases u with
  | none =>
    cases v with
    | none => simp [depth]
    | some v =>
      change v.2.val = 0 at h
      simp [depth, h]
      split <;> omega
  | some u =>
    cases v with
    | none =>
      change u.2.val = 0 at h
      simp [depth, h]
      split <;> omega
    | some v =>
      change u.1 = v.1 ∧
        (u.2.val + 1 = v.2.val ∨ v.2.val + 1 = u.2.val) at h
      rcases h with ⟨hab, hstep⟩
      simp only [depth, hab]
      split <;> omega

private theorem walk_preserves {V : Type*} {G : SimpleGraph V} {u v : V}
    (w : G.Walk u v) {P : V → Prop} (step : ∀ {x y}, G.Adj x y → P x → P y)
    (hu : P u) : P v := by
  induction w with
  | nil => exact hu
  | cons h _ ih => exact ih (step h hu)

/-- Any walk that crosses the given depth must visit its unique vertex on that arm. -/
private theorem mem_of_crossing {s : Finset (Vertex L)} {u v : (↑s : Set (Vertex L))}
    (walk : ((spider L).induce ↑s).Reachable u v) {a : ι} {j : Fin (L a)}
    (hu : depth a u.val < j.val + 1) (hv : j.val + 1 ≤ depth a v.val) :
    arm a j ∈ s := by
  by_contra missing
  obtain ⟨w⟩ := walk
  have step {x y : (↑s : Set (Vertex L))} (hxy : ((spider L).induce ↑s).Adj x y)
      (hx : depth a x.val < j.val + 1) : depth a y.val < j.val + 1 := by
    have hb := (depth_step a (induce_adj.mp hxy)).2
    by_contra hy
    have hd : depth a y.val = j.val + 1 := by omega
    apply missing
    have hm : y.val ∈ s := y.property
    rwa [depth_eq_of_pos hd] at hm
  have hit := walk_preserves w step hu
  omega

private def armIndex : Vertex L → Option ι
  | none => none
  | some p => some p.1

omit [DecidableEq ι] in
private theorem armIndex_step {u v : Vertex L} (hu : u ≠ none) (hv : v ≠ none)
    (h : (spider L).Adj u v) : armIndex u = armIndex v := by
  cases u with
  | none => exact (hu rfl).elim
  | some u =>
    cases v with
    | none => exact (hv rfl).elim
    | some v => exact congrArg some h.1

omit [DecidableEq ι] in
private theorem armIndex_reachable {s : Finset (Vertex L)} (hc : none ∉ s)
    {u v : (↑s : Set (Vertex L))} (w : ((spider L).induce ↑s).Reachable u v) :
    armIndex u.val = armIndex v.val := by
  obtain ⟨w⟩ := w
  apply walk_preserves w (P := fun z => armIndex u.val = armIndex z.val) _ rfl
  intro x y h hx
  exact hx.trans (armIndex_step
    (fun e => hc (e ▸ x.property)) (fun e => hc (e ▸ y.property)) (induce_adj.mp h))

omit [DecidableEq ι] in
private theorem reachable_up_arm {s : Finset (Vertex L)} {a : ι}
    (lo hi : Fin (L a)) (hle : lo ≤ hi)
    (inside : ∀ j : Fin (L a), lo ≤ j → j ≤ hi → arm a j ∈ s) :
    ((spider L).induce ↑s).Reachable
      ⟨arm a lo, inside lo le_rfl hle⟩ ⟨arm a hi, inside hi hle le_rfl⟩ := by
  by_cases he : lo = hi
  · subst hi
    rfl
  · have hlt : lo.val < hi.val := lt_of_le_of_ne hle (fun h => he (Fin.ext h))
    let next : Fin (L a) := ⟨lo.val + 1, by omega⟩
    have hlo : lo ≤ next := Nat.le_succ _
    have hnext : next ≤ hi := hlt
    have hstep : ((spider L).induce ↑s).Adj
        ⟨arm a lo, inside lo le_rfl hle⟩ ⟨arm a next, inside next hlo hnext⟩ :=
      ⟨rfl, Or.inl rfl⟩
    exact hstep.reachable.trans
      (reachable_up_arm next hi hnext (fun j hj hk => inside j (hlo.trans hj) hk))
termination_by hi.val - lo.val
decreasing_by omega

private theorem mem_between {s : Finset (Vertex L)}
    {a : ι} {lo j hi : Fin (L a)}
    (hc : ((spider L).induce ↑s).Connected)
    (hlo : arm a lo ∈ s) (hhi : arm a hi ∈ s)
    (hl : lo ≤ j) (hr : j ≤ hi) : arm a j ∈ s := by
  by_cases he : lo = j
  · exact he ▸ hlo
  · have hl' : lo.val < j.val := lt_of_le_of_ne hl (fun e => he (Fin.ext e))
    exact mem_of_crossing (a := a) (j := j) (hc ⟨arm a lo, hlo⟩ ⟨arm a hi, hhi⟩)
      (by simpa only [depth_at_arm] using Nat.succ_lt_succ hl')
      (by simpa only [depth_at_arm] using Nat.succ_le_succ hr)

private theorem mem_up_to {s : Finset (Vertex L)} {a : ι} {j hi : Fin (L a)}
    (hc : ((spider L).induce ↑s).Connected) (hcenter : none ∈ s)
    (hhi : arm a hi ∈ s) (hj : j ≤ hi) : arm a j ∈ s := by
  exact mem_of_crossing (a := a) (j := j) (hc ⟨none, hcenter⟩ ⟨arm a hi, hhi⟩)
    (Nat.succ_pos _) (by simpa only [depth_at_arm] using Nat.succ_le_succ hj)


/-- A connected induced vertex set through the specified vertex. -/
abbrev Rooted (r : Vertex L) :=
  {s : Finset (Vertex L) // r ∈ s ∧ ((spider L).induce ↑s).Connected}

private def armEmbedding (a : ι) : Fin (L a) ↪ Vertex L :=
  ⟨arm a, by intro i j h; simpa [arm] using h⟩

private def interval (a : ι) (lo hi : Fin (L a)) : Finset (Vertex L) :=
  (Finset.Icc lo hi).map (armEmbedding a)

omit [DecidableEq ι] in
private theorem mem_interval {a : ι} {lo hi : Fin (L a)} {v : Vertex L} :
    v ∈ interval a lo hi ↔ ∃ j, v = arm a j ∧ lo ≤ j ∧ j ≤ hi := by
  simp only [interval, Finset.mem_map, Finset.mem_Icc]
  exact ⟨fun ⟨j, hb, he⟩ => ⟨j, he.symm, hb⟩,
    fun ⟨j, he, hb⟩ => ⟨j, hb, he.symm⟩⟩

omit [DecidableEq ι] in
private theorem arm_mem_interval {a : ι} {lo hi j : Fin (L a)} :
    arm a j ∈ interval a lo hi ↔ lo ≤ j ∧ j ≤ hi := by
  change (armEmbedding a j) ∈ (Finset.Icc lo hi).map (armEmbedding a) ↔ _
  rw [Finset.mem_map', Finset.mem_Icc]

omit [DecidableEq ι] in
private theorem center_not_mem_interval {a : ι} {lo hi : Fin (L a)} :
    none ∉ interval a lo hi := by
  simp [mem_interval, arm]

omit [DecidableEq ι] in
private theorem card_interval (a : ι) (lo hi : Fin (L a)) :
    (interval a lo hi).card = hi.val + 1 - lo.val := by
  rw [interval, Finset.card_map, Fin.card_Icc]

omit [DecidableEq ι] in
private theorem interval_connected {a : ι} {lo hi : Fin (L a)} (hle : lo ≤ hi) :
    ((spider L).induce ↑(interval a lo hi)).Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨⟨arm a lo, arm_mem_interval.mpr ⟨le_rfl, hle⟩⟩, ?_⟩
  rintro ⟨v, hv⟩
  obtain ⟨j, rfl, hlj, hjh⟩ := mem_interval.mp hv
  exact reachable_up_arm lo j hlj
    (fun k hl hk => arm_mem_interval.mpr ⟨hl, hk.trans hjh⟩)

variable [Fintype ι]

private def prefixOn (a : ι) (p : Fin (L a + 1)) : Finset (Fin (L a)) :=
  Finset.univ.map (Fin.castLEEmb (show p.val ≤ L a from Nat.le_of_lt_succ p.isLt))

omit [DecidableEq ι] [Fintype ι] in
private theorem mem_prefixOn {a : ι} {p : Fin (L a + 1)} {j : Fin (L a)} :
    j ∈ prefixOn a p ↔ j.val < p.val := by
  simp only [prefixOn, Finset.mem_map, Finset.mem_univ, true_and, Fin.coe_castLEEmb]
  exact ⟨fun ⟨k, e⟩ => e ▸ k.isLt,
    fun hk => ⟨⟨j.val, hk⟩, Fin.ext rfl⟩⟩

private def someEmbedding : (Σ a, Fin (L a)) ↪ Vertex L :=
  ⟨some, Option.some_injective _⟩

def centered (p : ∀ a, Fin (L a + 1)) : Finset (Vertex L) :=
  insert none ((Finset.univ.sigma fun a => prefixOn a (p a)).map someEmbedding)

@[simp] theorem center_mem_centered (p : ∀ a, Fin (L a + 1)) : none ∈ centered p :=
  Finset.mem_insert_self _ _

theorem arm_mem_centered {p : ∀ a, Fin (L a + 1)} {a : ι} {j : Fin (L a)} :
    arm a j ∈ centered p ↔ j.val < (p a).val := by
  simp only [centered, Finset.mem_insert, arm, Option.some_ne_none, false_or]
  change someEmbedding ⟨a, j⟩ ∈ _ ↔ _
  simp [Finset.mem_map', Finset.mem_sigma, mem_prefixOn]

private theorem card_centered (p : ∀ a, Fin (L a + 1)) :
    (centered p).card = 1 + ∑ a, (p a).val := by
  rw [centered, Finset.card_insert_of_notMem, Finset.card_map, Finset.card_sigma]
  · simp [prefixOn, Nat.add_comm]
  · simp [Finset.mem_map, someEmbedding]

theorem connected_centered (p : ∀ a, Fin (L a + 1)) :
    ((spider L).induce ↑(centered p)).Connected := by
  rw [connected_iff_exists_forall_reachable]
  refine ⟨⟨none, center_mem_centered p⟩, ?_⟩
  rintro ⟨_ | ⟨a, j⟩, hj⟩
  · rfl
  have hjp := arm_mem_centered.mp hj
  let first : Fin (L a) := ⟨0, Nat.zero_lt_of_lt j.isLt⟩
  have hfirst : first ≤ j := Nat.zero_le j.val
  have hstep : ((spider L).induce ↑(centered p)).Adj
      ⟨none, center_mem_centered p⟩ ⟨arm a first, arm_mem_centered.mpr (Nat.lt_of_le_of_lt hfirst hjp)⟩ := rfl
  exact hstep.reachable.trans
    (reachable_up_arm first j hfirst (fun _ _ hk => arm_mem_centered.mpr (Nat.lt_of_le_of_lt hk hjp)))

private def armSlice (s : Finset (Vertex L)) (a : ι) : Finset (Fin (L a)) :=
  Finset.univ.filter fun j => arm a j ∈ s

omit [Fintype ι] in
private theorem mem_armSlice {s : Finset (Vertex L)} {a : ι} {j : Fin (L a)} :
    j ∈ armSlice s a ↔ arm a j ∈ s := by
  simp [armSlice]

private def prefixLength (s : Finset (Vertex L)) (a : ι) : Fin (L a + 1) :=
  ⟨(armSlice s a).sup (fun j => j.val + 1),
    Nat.lt_succ_of_le (Finset.sup_le fun j _ => Nat.succ_le_of_lt j.isLt)⟩

omit [Fintype ι] in
private theorem arm_mem_iff_lt_prefixLength {s : Finset (Vertex L)}
    (hconn : ((spider L).induce ↑s).Connected) (hc : none ∈ s) {a : ι} {j : Fin (L a)} :
    arm a j ∈ s ↔ j.val < (prefixLength s a).val := by
  change arm a j ∈ s ↔ j.val < (armSlice s a).sup (fun k => k.val + 1)
  rw [Nat.lt_iff_add_one_le]
  constructor
  · intro hj
    exact Finset.le_sup (f := fun k => k.val + 1) (mem_armSlice.mpr hj)
  · intro hj
    obtain ⟨k, hk, hle⟩ := (Finset.le_sup_iff (Nat.succ_pos j.val)).mp hj
    exact mem_up_to hconn hc (mem_armSlice.mp hk) (Nat.le_of_succ_le_succ hle)

private theorem centered_injective :
    Function.Injective (centered (L := L)) := by
  intro p q h
  funext a
  apply Fin.ext
  have same (j : Fin (L a)) : j.val < (p a).val ↔ j.val < (q a).val := by
    rw [← arm_mem_centered (a := a) (j := j), h, arm_mem_centered]
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact Nat.lt_irrefl _ ((same ⟨(p a).val, by have := (q a).isLt; omega⟩).mpr hlt)
  · exact Nat.lt_irrefl _ ((same ⟨(q a).val, by have := (p a).isLt; omega⟩).mp hgt)

omit [DecidableEq ι] [Fintype ι] in
private theorem interval_endpoints {a : ι} {lo hi lo' hi' : Fin (L a)}
    (hle : lo ≤ hi) (hle' : lo' ≤ hi') (h : interval a lo hi = interval a lo' hi') :
    lo = lo' ∧ hi = hi' := by
  have same (j : Fin (L a)) :
      (lo ≤ j ∧ j ≤ hi) ↔ (lo' ≤ j ∧ j ≤ hi') := by
    rw [← arm_mem_interval, h, arm_mem_interval]
  exact ⟨le_antisymm ((same lo').mpr ⟨le_rfl, hle'⟩).1
      ((same lo).mp ⟨le_rfl, hle⟩).1,
    le_antisymm ((same hi).mp ⟨hle, le_rfl⟩).2 ((same hi').mpr ⟨hle', le_rfl⟩).2⟩

/-- Inclusive interval endpoints around the root, or one prefix length for each arm. -/
private abbrev RootedShape (a : ι) (i : Fin (L a)) :=
  ({lo : Fin (L a) // lo ≤ i} × {hi : Fin (L a) // i ≤ hi}) ⊕
    {p : ∀ b, Fin (L b + 1) // i.val < (p a).val}

private def realize {a : ι} {i : Fin (L a)} : RootedShape a i → Rooted (arm a i)
  | .inl (lo, hi) =>
    ⟨interval a lo.val hi.val, arm_mem_interval.mpr ⟨lo.property, hi.property⟩,
      interval_connected (lo.property.trans hi.property)⟩
  | .inr p =>
    ⟨centered p.val, arm_mem_centered.mpr p.property, connected_centered p.val⟩

private theorem realize_injective {a : ι} {i : Fin (L a)} :
    Function.Injective (realize (a := a) (i := i)) := by
  rintro (⟨lo, hi⟩ | p) (⟨lo', hi'⟩ | q) h
  · have he := interval_endpoints (lo.property.trans hi.property)
      (lo'.property.trans hi'.property) (congrArg Subtype.val h)
    exact congrArg Sum.inl (Prod.ext (Subtype.ext he.1) (Subtype.ext he.2))
  · have he : interval a lo.val hi.val = centered q.val := congrArg Subtype.val h
    exact (center_not_mem_interval (he ▸ center_mem_centered q.val)).elim
  · have he : centered p.val = interval a lo'.val hi'.val := congrArg Subtype.val h
    exact (center_not_mem_interval (he ▸ center_mem_centered p.val)).elim
  · exact congrArg Sum.inr (Subtype.ext (centered_injective (congrArg Subtype.val h)))

private theorem realize_surjective {a : ι} {i : Fin (L a)} :
    Function.Surjective (realize (a := a) (i := i)) := by
  rintro ⟨s, hi, hs⟩
  by_cases hcenter : none ∈ s
  · let p := prefixLength s
    have same {b : ι} {j : Fin (L b)} : arm b j ∈ s ↔ j.val < (p b).val :=
      arm_mem_iff_lt_prefixLength hs hcenter
    refine ⟨.inr ⟨p, same.mp hi⟩, Subtype.ext ?_⟩
    change centered p = s
    ext v
    obtain _ | ⟨b, j⟩ := v
    · exact iff_of_true (center_mem_centered p) hcenter
    · exact arm_mem_centered.trans same.symm
  · have hne : (armSlice s a).Nonempty := ⟨i, mem_armSlice.mpr hi⟩
    let lo := (armSlice s a).min' hne
    let hi' := (armSlice s a).max' hne
    have hlo : lo ≤ i := Finset.min'_le _ _ (mem_armSlice.mpr hi)
    have hhi : i ≤ hi' := Finset.le_max' _ _ (mem_armSlice.mpr hi)
    refine ⟨.inl (⟨lo, hlo⟩, ⟨hi', hhi⟩), Subtype.ext ?_⟩
    change interval a lo hi' = s
    ext v
    constructor
    · intro hv
      obtain ⟨j, rfl, hl, hr⟩ := mem_interval.mp hv
      exact mem_between hs (mem_armSlice.mp (Finset.min'_mem _ _))
        (mem_armSlice.mp (Finset.max'_mem _ _)) hl hr
    · intro hv
      obtain _ | ⟨b, j⟩ := v
      · exact (hcenter hv).elim
      · have same : some a = some b :=
          armIndex_reachable hcenter (hs ⟨arm a i, hi⟩ ⟨some ⟨b, j⟩, hv⟩)
        have hab := Option.some.inj same
        subst b
        have hj := mem_armSlice.mpr (show arm a j ∈ s from hv)
        exact arm_mem_interval.mpr ⟨Finset.min'_le _ _ hj, Finset.le_max' _ _ hj⟩

/-- The interval/prefix parametrization is a bijection onto actual connected induced
vertex sets containing the chosen arm vertex. -/
private noncomputable def rootedEquiv (a : ι) (i : Fin (L a)) :
    RootedShape a i ≃ Rooted (arm a i) :=
  Equiv.ofBijective realize ⟨realize_injective, realize_surjective⟩

/-- The bijection realizes the exact vertex set and preserves the size in both cases. -/
private theorem rootedEquiv_spec (a : ι) (i : Fin (L a)) (q : RootedShape a i) :
    match q with
    | .inl (lo, hi) =>
      (rootedEquiv a i q).val = interval a lo.val hi.val ∧
      (rootedEquiv a i q).val.card = hi.val.val + 1 - lo.val.val
    | .inr p =>
      (rootedEquiv a i q).val = centered p.val ∧
      (rootedEquiv a i q).val.card = 1 + ∑ b, (p.val b).val := by
  rcases q with ⟨lo, hi⟩ | p
  · exact ⟨rfl, card_interval a lo.val hi.val⟩
  · exact ⟨rfl, card_centered p.val⟩
end

/-- The arm lengths of the Dailly–Lehtilä family. -/
def daillyLengths (m : ℕ) : Fin 3 → ℕ := ![1, 4, 20 * m + 7]

section
open scoped BigOperators
open Polynomial

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {L : ι → ℕ}

/-- The sum of the first `n` powers, starting with power zero. -/
def geometricSum {R : Type*} [Semiring R] (x : R) (n : ℕ) : R :=
  ∑ j : Fin n, x ^ j.val

/-- The coefficient of `X^k` counts connected induced `k`-vertex sets through `r`. -/
noncomputable def incidencePolynomial (r : Vertex L) : Polynomial ℤ := by
  classical
  letI : Fintype (Rooted r) := Fintype.ofFinite _
  exact ∑ s : Rooted r, X ^ s.val.card

private def leftEndpointEquiv {a : ι} (i : Fin (L a)) :
    Fin (i.val + 1) ≃ {lo : Fin (L a) // lo ≤ i} where
  toFun d := ⟨⟨i.val - d.val, (Nat.sub_le ..).trans_lt i.isLt⟩,
    Nat.sub_le ..⟩
  invFun lo := ⟨i.val - lo.val.val, Nat.lt_succ_of_le (Nat.sub_le ..)⟩
  left_inv d := Fin.ext (by
    have := d.isLt
    change i.val - (i.val - d.val) = d.val
    omega)
  right_inv lo := Subtype.ext (Fin.ext (by
    have h : lo.val.val ≤ i.val := lo.property
    change i.val - (i.val - lo.val.val) = lo.val.val
    omega))

private def tailEquiv (n start : ℕ) :
    Fin (n - start) ≃ {j : Fin n // start ≤ j.val} where
  toFun k := ⟨⟨start + k.val, by have := k.isLt; omega⟩, Nat.le_add_right ..⟩
  invFun j := ⟨j.val.val - start, by have := j.val.isLt; omega⟩
  left_inv k := Fin.ext (by change start + k.val - start = k.val; omega)
  right_inv j := Subtype.ext (Fin.ext (by
    have := j.property
    change start + (j.val.val - start) = j.val.val
    omega))

omit [Fintype ι] [DecidableEq ι] in
private theorem interval_factor {R : Type*} [CommSemiring R] (x : R)
    {a : ι} (i : Fin (L a)) :
    (∑ lo : {lo : Fin (L a) // lo ≤ i}, ∑ hi : {hi : Fin (L a) // i ≤ hi},
      x ^ (hi.val.val + 1 - lo.val.val)) =
    x * geometricSum x (i.val + 1) * geometricSum x (L a - i.val) := by
  classical
  rw [geometricSum, geometricSum, Finset.mul_sum _ _ x, Finset.sum_mul]
  apply Fintype.sum_equiv (leftEndpointEquiv i).symm
  intro lo
  rw [Finset.mul_sum]
  apply Fintype.sum_equiv (tailEquiv (L a) i.val).symm
  intro hi
  change x ^ (hi.val.val + 1 - lo.val.val) =
    x * x ^ (i.val - lo.val.val) * x ^ (hi.val.val - i.val)
  have hlo : lo.val.val ≤ i.val := lo.property
  have hhi : i.val ≤ hi.val.val := hi.property
  rw [← pow_succ', ← pow_add]
  congr 1
  omega

private def splitPrefixes {a : ι} (i : Fin (L a)) :
    {p : ∀ b, Fin (L b + 1) // i.val < (p a).val} ≃
      ({j : Fin (L a + 1) // i.val + 1 ≤ j.val} ×
        (∀ b : {b : ι // b ≠ a}, Fin (L b.val + 1))) := by
  let split := Equiv.piSplitAt a (fun b => Fin (L b + 1))
  refine
    { toFun := fun p => (⟨p.val a, p.property⟩, fun b => p.val b.val)
      invFun := fun q => ⟨split.symm (q.1.val, q.2), ?_⟩
      left_inv := ?_
      right_inv := ?_ }
  · change i.val + 1 ≤ ((split (split.symm (q.1.val, q.2))).1).val
    rw [split.apply_symm_apply]
    exact q.1.property
  · intro p
    apply Subtype.ext
    exact split.symm_apply_apply p.val
  · intro q
    apply Prod.ext
    · apply Subtype.ext
      change (split (split.symm (q.1.val, q.2))).1 = q.1.val
      rw [split.apply_symm_apply]
    · funext b
      change (split (split.symm (q.1.val, q.2))).2 b = q.2 b
      rw [split.apply_symm_apply]

private theorem prefix_factor {R : Type*} [CommSemiring R] (x : R)
    {a : ι} (i : Fin (L a)) :
    (∑ p : {p : ∀ b, Fin (L b + 1) // i.val < (p a).val},
      x ^ (1 + ∑ b, (p.val b).val)) =
    x ^ (i.val + 2) * geometricSum x (L a - i.val) *
      ∏ b ∈ Finset.univ.erase a, geometricSum x (L b + 1) := by
  classical
  have prefixLength : L a + 1 - (i.val + 1) = L a - i.val := by omega
  rw [Finset.prod_subtype _ (fun b => Finset.mem_erase.trans
    (and_iff_left (Finset.mem_univ b)))]
  simp only [geometricSum]
  rw [Fintype.prod_sum, Finset.mul_sum _ _ (x ^ (i.val + 2)), Finset.sum_mul]
  simp only [Finset.mul_sum, Finset.prod_pow_eq_pow_sum]
  rw [← Fintype.sum_prod_type (fun q : Fin (L a - i.val) ×
    (∀ b : {b : ι // b ≠ a}, Fin (L b.val + 1)) =>
      x ^ (i.val + 2) * x ^ q.1.val * x ^ (∑ b, (q.2 b).val))]
  let tail := (tailEquiv (L a + 1) (i.val + 1)).symm.trans
    (finCongr prefixLength)
  apply Fintype.sum_equiv ((splitPrefixes i).trans (Equiv.prodCongr tail (Equiv.refl _)))
  intro p
  change x ^ (1 + ∑ b, (p.val b).val) =
    x ^ (i.val + 2) * x ^ ((p.val a).val - (i.val + 1)) *
      x ^ (∑ b : {b : ι // b ≠ a}, (p.val b.val).val)
  rw [← pow_add, ← pow_add]
  congr 1
  rw [← Finset.sum_subtype _ (fun b => Finset.mem_erase.trans
    (and_iff_left (Finset.mem_univ b))) (fun b => (p.val b).val),
    ← Finset.sum_erase_add Finset.univ (fun b => (p.val b).val) (Finset.mem_univ a)]
  have h := p.property
  omega

/-- Incidence at an arm vertex, with the two terms indexed by whether the center
belongs to the connected vertex set. Arm positions are zero-based. -/
theorem incidencePolynomial_arm {a : ι} (i : Fin (L a)) :
    incidencePolynomial (arm a i) =
      X * geometricSum X (i.val + 1) * geometricSum X (L a - i.val) +
      X ^ (i.val + 2) * geometricSum X (L a - i.val) *
        ∏ b ∈ Finset.univ.erase a, geometricSum X (L b + 1) := by
  classical
  let _ : Fintype (Rooted (arm a i)) := Fintype.ofFinite _
  unfold incidencePolynomial
  rw [← (rootedEquiv a i).sum_comp (fun s => (X : Polynomial ℤ) ^ s.val.card),
    Fintype.sum_sum_type]
  have hInterval :
      (∑ q : {lo : Fin (L a) // lo ≤ i} × {hi : Fin (L a) // i ≤ hi},
        (X : Polynomial ℤ) ^ (rootedEquiv a i (.inl q)).val.card) =
      X * geometricSum X (i.val + 1) * geometricSum X (L a - i.val) := by
    rw [Fintype.sum_prod_type, ← interval_factor]
    simp only [(rootedEquiv_spec a i (.inl (_, _))).2]
  have hCentered :
      (∑ p : {p : ∀ b, Fin (L b + 1) // i.val < (p a).val},
        (X : Polynomial ℤ) ^ (rootedEquiv a i (.inr p)).val.card) =
      X ^ (i.val + 2) * geometricSum X (L a - i.val) *
        ∏ b ∈ Finset.univ.erase a, geometricSum X (L b + 1) := by
    rw [← prefix_factor]
    simp only [(rootedEquiv_spec a i (.inr _)).2]
  rw [hInterval, hCentered]

private theorem exists_centered_of_connected {s : Finset (Vertex L)} (hc : none ∈ s)
    (hs : ((spider L).induce ↑s).Connected) :
    ∃ p : ∀ a, Fin (L a + 1), centered p = s := by
  classical
  by_cases h : ∃ q : Σ a, Fin (L a), some q ∈ s
  · obtain ⟨⟨a, j⟩, hj⟩ := h
    obtain ⟨q, hq⟩ := (rootedEquiv a j).surjective ⟨s, hj, hs⟩
    have hv : (rootedEquiv a j q).val = s := congrArg Subtype.val hq
    rcases q with q | p
    · have hi := (rootedEquiv_spec a j (.inl (q.1, q.2))).1
      change (rootedEquiv a j (Sum.inl q)).val = _ at hi
      have hmem := mem_interval.mp ((hi ▸ hv.symm ▸ hc))
      obtain ⟨k, hk, _⟩ := hmem
      simp [arm] at hk
    · exact ⟨p.val, (rootedEquiv_spec a j (.inr p)).1.symm.trans hv⟩
  · refine ⟨fun _ => 0, ?_⟩
    ext v
    obtain _ | ⟨a, j⟩ := v
    · exact iff_of_true (center_mem_centered _) hc
    · change arm a j ∈ centered _ ↔ some ⟨a, j⟩ ∈ s
      rw [arm_mem_centered]
      exact iff_of_false (Nat.not_lt_zero _) (fun hj => h ⟨⟨a, j⟩, hj⟩)

/-- Incidence at the center, where every arm independently contributes a prefix. -/
theorem incidencePolynomial_center :
    incidencePolynomial (L := L) none = X * ∏ b, geometricSum X (L b + 1) := by
  classical
  let _ : Fintype (Rooted (L := L) none) := Fintype.ofFinite _
  let realize : (∀ b, Fin (L b + 1)) → Rooted (L := L) none :=
    fun p => ⟨centered p, center_mem_centered p, connected_centered p⟩
  let e := Equiv.ofBijective realize
    ⟨fun _ _ h => centered_injective (congrArg Subtype.val h), by
      rintro ⟨s, hc, hs⟩
      obtain ⟨p, hp⟩ := exists_centered_of_connected hc hs
      exact ⟨p, Subtype.ext hp⟩⟩
  unfold incidencePolynomial
  rw [← e.sum_comp (fun s => (X : Polynomial ℤ) ^ s.val.card)]
  change (∑ p : ∀ b, Fin (L b + 1), (X : Polynomial ℤ) ^ (centered p).card) = _
  simp only [geometricSum, card_centered, Fintype.prod_sum,
    Finset.prod_pow_eq_pow_sum, Finset.mul_sum, pow_add, pow_one]
end

section

open scoped Classical

variable {L : Fin 3 → ℕ}

/-- The last vertex of a nonempty arm. -/
def IsTip : Vertex L → Prop
  | none => False
  | some ⟨a, j⟩ => j.val + 1 = L a

/-- Deletion preserves connectivity exactly at the tips of a positive three-arm spider. -/
theorem connected_erase_iff_tip (positive : ∀ a, 0 < L a) (v : Vertex L) :
    ((spider L).induce ↑(Finset.univ.erase v)).Connected ↔ IsTip v := by
  classical
  obtain _ | ⟨a, j⟩ := v
  · change ((spider L).induce (↑(Finset.univ.erase (none : Vertex L)) : Set (Vertex L))).Connected ↔ False
    refine iff_false_intro (fun hc => ?_)
    let x : Fin (L 0) := ⟨0, positive 0⟩
    let y : Fin (L 1) := ⟨0, positive 1⟩
    let r : Rooted (arm 0 x) := ⟨Finset.univ.erase none, by simp [arm], hc⟩
    obtain ⟨q, hq⟩ := (rootedEquiv 0 x).surjective r
    have hv : (rootedEquiv 0 x q).val = Finset.univ.erase none := congrArg Subtype.val hq
    rcases q with q | p
    · have hi : interval 0 q.1.val q.2.val = Finset.univ.erase none :=
        (rootedEquiv_spec 0 x (.inl (q.1, q.2))).1.symm.trans hv
      have hy : arm 1 y ∈ interval 0 q.1.val q.2.val := by rw [hi]; simp [arm]
      obtain ⟨k, hk, _, _⟩ := mem_interval.mp hy
      exact (show (1 : Fin 3) ≠ 0 by decide) (congrArg Sigma.fst (Option.some.inj hk))
    · have he : centered p.val = Finset.univ.erase none :=
        (rootedEquiv_spec 0 x (.inr p)).1.symm.trans hv
      simpa [he] using center_mem_centered p.val
  · change ((spider L).induce ↑(Finset.univ.erase (arm a j))).Connected ↔
      j.val + 1 = L a
    constructor
    · intro hc
      obtain ⟨p, hp⟩ := exists_centered_of_connected (by simp [arm]) hc
      by_contra h
      let k : Fin (L a) := ⟨j.val + 1, by have := j.isLt; omega⟩
      have hk : arm a k ∈ centered p := by
        rw [hp]
        simp [arm, Fin.ext_iff, k]
      have hj : arm a j ∈ centered p :=
        arm_mem_centered.mpr (Nat.lt_trans (Nat.lt_succ_self _) (arm_mem_centered.mp hk))
      simp [hp] at hj
    · intro hj
      let p (b : Fin 3) : Fin (L b + 1) :=
        if h : b = a then ⟨j.val, by subst b; exact Nat.lt_succ_of_lt j.isLt⟩
        else ⟨L b, Nat.lt_succ_self _⟩
      have hp : centered p = Finset.univ.erase (arm a j) := by
        ext v
        obtain _ | ⟨b, k⟩ := v
        · simp [arm]
        · change arm b k ∈ centered p ↔ arm b k ∈ Finset.univ.erase (arm a j)
          rw [arm_mem_centered]
          by_cases h : b = a
          · subst b
            have eqVal : arm a k = arm a j ↔ k.val = j.val := by simp [arm, Fin.ext_iff]
            simp only [p, ↓reduceDIte, Finset.mem_erase, Finset.mem_univ, and_true, ne_eq, eqVal]
            have := k.isLt
            omega
          · simp [p, h, k.isLt, arm]
      rw [← hp]
      exact connected_centered p

end

end D5.S3.Combinatorics.Graph.DaillyReconstruction
