/- GID: D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1
   generality: I
   mirror-B: D5/B/S0/Certificates/Hypergraphs/CuiWanDongProblem1
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.problem1Claim; result=D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.problem1_refutation; claim=D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.problem1Claim
   digest: The expanded theta hypergraph has Berge girth four and equal DP and ordinary coloring counts for every k ≥ 2. -/

/-
admission_basis: escape-witness (#44742).
Historical pre-probe tier and literature evidence remains unverified.
proof_shape: content (edgewise matching completion, path transfer counts,
  and row minimization for arbitrary palette size).
escape_witness: DPGirth.fourCycle and the exclusions of lengths two and three
  on the girth path, and DPCount.row_minimum on the counting path.
Both paths feed problem1_refutation. The only imports are pinned Mathlib modules.
-/

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.VecNotation
import Mathlib.Logic.Equiv.Set
import Mathlib.Order.Lattice.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Fin

open scoped BigOperators

namespace DPCount

abbrev Color (k : ℕ) := Fin k

inductive Vertex
  | s | t | u | v | w | z | ua | ub | va | vb
  deriving DecidableEq

instance : Fintype Vertex :=
  ⟨{.s, .t, .u, .v, .w, .z, .ua, .ub, .va, .vb}, by intro x; cases x <;> decide⟩

inductive Edge
  | su | ut | sv | vt | sw | wz | zt
  deriving DecidableEq

instance : Fintype Edge :=
  ⟨{.su, .ut, .sv, .vt, .sw, .wz, .zt}, by intro e; cases e <;> decide⟩

abbrev Edge.arity : Edge → ℕ
  | .su | .ut | .sv | .vt => 3
  | .sw | .wz | .zt => 2

def Edge.vertex : (e : Edge) → Fin e.arity → Vertex
  | .su => ![.s, .u, .ua]
  | .ut => ![.u, .t, .ub]
  | .sv => ![.s, .v, .va]
  | .vt => ![.v, .t, .vb]
  | .sw => ![.s, .w]
  | .wz => ![.w, .z]
  | .zt => ![.z, .t]

def Edge.vertices (e : Edge) : Finset Vertex := Finset.univ.image e.vertex

private def hyperedges : Finset (Finset Vertex) := Finset.univ.image Edge.vertices

private theorem vertex_injective (e : Edge) : Function.Injective e.vertex := by
  cases e <;> decide

/-- The ordered slots are in bijection with the vertices of the corresponding edge. -/
noncomputable def Edge.slotEquiv (e : Edge) : Fin e.arity ≃ ↥e.vertices :=
  Equiv.ofBijective (fun i => ⟨e.vertex i, Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)
    ⟨fun _ _ h => vertex_injective e (congrArg Subtype.val h), by
      rintro ⟨vertex, hvertex⟩
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hvertex
      exact ⟨i, Subtype.ext hi⟩⟩

/-- A family of forbidden tuples with disjoint graphs in every coordinate. -/
structure Matching (k n : ℕ) where
  forbidden : Finset (Fin n → Color k)
  disjoint : ∀ ⦃f g⦄, f ∈ forbidden → g ∈ forbidden → ∀ i, f i = g i → f = g

abbrev Cover (k : ℕ) := (e : Edge) → Matching k e.arity
abbrev PerfectMatching (k n : ℕ) := Fin n → Equiv.Perm (Color k)
abbrev PerfectCover (k : ℕ) := (e : Edge) → PerfectMatching k e.arity

/-- Each coordinate of a perfect matching lists the colors in a different order. -/
noncomputable def PerfectMatching.toMatching {k n : ℕ} (P : PerfectMatching k n) :
    Matching k n where
  forbidden := Finset.univ.image fun a i => P i a
  disjoint := by
    intro f g hf hg i hi
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hg
    cases (P i).injective hi
    rfl

def Fits {k n : ℕ} (P : PerfectMatching k n) (f : Fin n → Color k) : Prop :=
  ∃ a, ∀ i, f i = P i a

private theorem fits_iff_mem {k n : ℕ} (P : PerfectMatching k n) (f : Fin n → Color k) :
    Fits P f ↔ f ∈ P.toMatching.forbidden := by
  constructor
  · rintro ⟨a, ha⟩
    exact Finset.mem_image.mpr ⟨a, Finset.mem_univ _, (funext ha).symm⟩
  · intro hf
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hf
    exact ⟨a, fun _ => rfl⟩

/-- A finite matching can be completed by bijecting the unused colors. -/
private theorem Matching.exists_completion {k n : ℕ} (M : Matching k n) (anchor : Fin n) :
    ∃ P : PerfectMatching k n, M.forbidden ⊆ P.toMatching.forbidden := by
  classical
  let eval (i : Fin n) (f : M.forbidden) : Color k := f.val i
  have hinj (i : Fin n) : Function.Injective (eval i) := by
    intro f g h
    exact Subtype.ext (M.disjoint f.property g.property i h)
  let image (i : Fin n) : Set (Color k) := Set.range (eval i)
  let onto (i : Fin n) : M.forbidden ≃ image i := Equiv.ofInjective (eval i) (hinj i)
  have hcard (i : Fin n) : Fintype.card (image i) = Fintype.card (image anchor) :=
    Fintype.card_congr ((onto i).symm.trans (onto anchor))
  let unused (i : Fin n) : ↥((image anchor)ᶜ) ≃ ↥((image i)ᶜ) :=
    Fintype.equivOfCardEq (by
      change Fintype.card {a : Color k // a ∉ image anchor} =
        Fintype.card {a : Color k // a ∉ image i}
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, hcard i])
  let extension (i : Fin n) :=
    (Equiv.Set.compl ((onto anchor).symm.trans (onto i))).symm (unused i)
  refine ⟨fun i => (extension i).val, ?_⟩
  intro f hf
  apply (fits_iff_mem _ _).mp
  refine ⟨eval anchor ⟨f, hf⟩, fun i => ?_⟩
  have h := (extension i).property (onto anchor ⟨f, hf⟩)
  change (extension i).val (eval anchor ⟨f, hf⟩) =
    eval i ((onto anchor).symm (onto anchor ⟨f, hf⟩)) at h
  rw [Equiv.symm_apply_apply] at h
  exact h.symm

private theorem cover_completion {k : ℕ} (M : Cover k) :
    ∃ P : PerfectCover k, ∀ e, (M e).forbidden ⊆ (P e).toMatching.forbidden := by
  have h (e : Edge) := (M e).exists_completion
    ⟨0, by cases e <;> decide⟩
  exact ⟨fun e => (h e).choose, fun e => (h e).choose_spec⟩

def natural (k : ℕ) : PerfectCover k := fun _ _ => Equiv.refl _

abbrev Coloring (k : ℕ) := Vertex → Color k

def Allowed {k : ℕ} (M : Cover k) (f : Coloring k) : Prop :=
  ∀ e, (fun i => f (e.vertex i)) ∉ (M e).forbidden

/-- A coloring avoids the forbidden tuples on every edge of a perfect cover. -/
def PerfectAllowed {k : ℕ} (P : PerfectCover k) (f : Coloring k) : Prop :=
  ∀ e, ¬ Fits (P e) (fun i => f (e.vertex i))

private theorem perfectAllowed_iff {k : ℕ} (P : PerfectCover k) (f : Coloring k) :
    PerfectAllowed P f ↔ Allowed (fun e => (P e).toMatching) f := by
  simp only [PerfectAllowed, Allowed, fits_iff_mem]

/-- Integer-valued finite cardinalities. -/
noncomputable def count {α : Type*} (p : α → Prop) : ℤ :=
  Nat.card {a // p a}

private theorem count_congr {α β : Type*} {p : α → Prop} {q : β → Prop}
    (e : {a // p a} ≃ {b // q b}) : count p = count q := by
  exact congrArg (fun n : ℕ => (n : ℤ)) (Nat.card_congr e)

private theorem count_card {α : Type*} (p : α → Prop) [Fintype {a // p a}] :
    count p = (Fintype.card {a // p a} : ℤ) := by
  rw [count, Nat.card_eq_fintype_card]

private theorem count_mono {α : Type*} [Fintype α] {p q : α → Prop}
    (h : ∀ a, p a → q a) : count p ≤ count q := by
  classical
  rw [count_card, count_card]
  exact_mod_cast Fintype.card_subtype_mono p q h

private theorem count_prod {α β : Type*} [Fintype α] [Fintype β] (p : α → Prop) (q : β → Prop) :
    count (fun ab : α × β => p ab.1 ∧ q ab.2) = count p * count q := by
  classical
  simp only [count_card]
  rw [Fintype.card_congr (Equiv.subtypeProdEquivProd (p := p) (q := q)), Fintype.card_prod,
    Nat.cast_mul]

private theorem count_fibers {α β : Type*} [Fintype α] [Fintype β] (p : α → β → Prop) :
    count (fun ab : α × β => p ab.1 ab.2) = ∑ a, count (p a) := by
  classical
  simp only [count_card]
  rw [Fintype.card_congr (Equiv.subtypeProdEquivSigmaSubtype p), Fintype.card_sigma, Nat.cast_sum]

private theorem count_not {α : Type*} [Fintype α] (p : α → Prop) :
    count (fun a => ¬ p a) = (Fintype.card α : ℤ) - count p := by
  classical
  simp only [count_card, Fintype.card_subtype_compl]
  exact Int.ofNat_sub (Fintype.card_subtype_le p)

def delta {k : ℕ} (x y : Color k) : ℤ := if x = y then 1 else 0

@[simp] private theorem sum_delta {k : ℕ} (x : Color k) :
    (∑ y, delta x y) = 1 := by simp [delta]

private theorem sum_delta_mul {k : ℕ} (x : Color k) (f : Color k → ℤ) :
    (∑ y, delta x y * f y) = f x := by simp [delta, ite_mul]

private theorem delta_comm {k : ℕ} (x y : Color k) : delta x y = delta y x := by
  simp only [delta, eq_comm (a := x) (b := y)]

private theorem sum_two_weights {k : ℕ} (x y : Color k) (a b s t : ℤ) :
    (∑ z, (a + s * delta x z) * (b + t * delta y z)) =
      (k : ℤ) * a * b + s * b + a * t + s * t * delta x y := by
  calc
    _ = ∑ z : Color k, (a * b + (s * b) * delta x z +
          (a * t) * delta y z + (s * t) * (delta x z * delta y z)) := by
      apply Finset.sum_congr rfl
      intro z _
      ring
    _ = _ := by
      simp [Finset.sum_add_distrib, ← Finset.mul_sum, sum_delta_mul]
      rw [delta_comm y x]
      ring

def shortBase (k : ℕ) : ℤ := (k : ℤ)^3 - 2 * k

def longBase (k : ℕ) : ℤ := (k : ℤ)^2 - 3 * k + 3

def row {k : ℕ} (u v w : Color k) : ℤ :=
  ∑ y, (shortBase k + delta u y) * (shortBase k + delta v y) *
    (longBase k - delta w y)

private theorem row_formula {k : ℕ} (u v w : Color k) :
    row u v w =
      longBase k * ((k : ℤ) * shortBase k * shortBase k + 2 * shortBase k + delta u v) -
      (shortBase k + delta u w) * (shortBase k + delta v w) := by
  unfold row
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [show (∑ y, (shortBase k + delta u y) * (shortBase k + delta v y)) =
      (k : ℤ) * shortBase k * shortBase k + 2 * shortBase k + delta u v by
    have h := sum_two_weights u v (shortBase k) (shortBase k) 1 1
    simp only [one_mul, mul_one] at h
    rw [h]
    ring]
  rw [show (∑ y, (shortBase k + delta u y) * (shortBase k + delta v y) * delta w y) =
      (∑ y, delta w y * ((shortBase k + delta u y) * (shortBase k + delta v y))) by
    apply Finset.sum_congr rfl
    intro y _
    exact mul_comm _ _, sum_delta_mul]
  ring

private theorem row_minimum {k : ℕ} (hk : 2 ≤ k) (u v w x : Color k) :
    row x x x ≤ row u v w := by
  have hK : (2 : ℤ) ≤ k := by exact_mod_cast hk
  have ha : 0 ≤ shortBase k := by
    unfold shortBase
    nlinarith [mul_nonneg (show 0 ≤ (k : ℤ) by omega)
      (show 0 ≤ (k : ℤ)^2 - 2 by nlinarith)]
  have hab : longBase k ≤ shortBase k + 1 := by
    unfold longBase shortBase
    nlinarith [mul_nonneg (show 0 ≤ (k : ℤ) - 2 by omega)
      (show 0 ≤ (k : ℤ)^2 + k + 3 by nlinarith)]
  rw [row_formula, row_formula]
  by_cases huv : u = v
  · subst v
    by_cases huw : u = w
    · simp [delta, huw]
    · simp [delta, huw]
      nlinarith
  · by_cases huw : u = w
    · subst w
      have hvu : v ≠ u := Ne.symm huv
      simp [delta, huv, hvu]
      nlinarith
    · by_cases hvw : v = w
      · simp [delta, huw, hvw]
        nlinarith
      · simp [delta, huv, huw, hvw]
        nlinarith

def transport {k n : ℕ} (P : PerfectMatching k n) (i j : Fin n) :
    Equiv.Perm (Color k) := (P i).symm.trans (P j)

private theorem fits_anchored {k n : ℕ} (P : PerfectMatching k n) (i : Fin n) (f : Fin n → Color k) :
    Fits P f ↔ ∀ j, f j = transport P i j (f i) := by
  constructor
  · rintro ⟨a, ha⟩ j
    simp [ha, transport]
  · intro h
    exact ⟨(P i).symm (f i), h⟩

private theorem fits_two {k : ℕ} (P : PerfectMatching k 2) (x y : Color k) :
    Fits P ![x, y] ↔ y = transport P 0 1 x := by
  rw [fits_anchored P 0]
  refine ⟨fun h => h 1, fun h j => ?_⟩
  fin_cases j
  · simp [transport]
  · exact h

private theorem fits_three {k : ℕ} (P : PerfectMatching k 3) (x y l : Color k) :
    Fits P ![x, y, l] ↔ y = transport P 0 1 x ∧ l = transport P 0 2 x := by
  rw [fits_anchored P 0]
  refine ⟨fun h => ⟨h 1, h 2⟩, fun h j => ?_⟩
  fin_cases j
  · simp [transport]
  · exact h.1
  · exact h.2

private theorem count_leaf {k : ℕ} (p : Prop) [Decidable p] (c : Color k) :
    count (fun z => ¬ (p ∧ z = c)) = (k : ℤ) - if p then 1 else 0 := by
  rw [count_not, Fintype.card_fin]
  congr 1
  split_ifs with h
  · simp [h, count_card]
  · simp [h, count_card]

private theorem count_off {k : ℕ} (c : Color k) :
    count (fun z => z ≠ c) = (k : ℤ) - 1 := by
  rw [count_not]
  simp [count_card]

private theorem delta_pullback {k : ℕ} (p : Equiv.Perm (Color k)) (x y : Color k) :
    delta (p.symm y) x = delta (p x) y := by
  unfold delta
  apply if_congr _ rfl rfl
  rw [Equiv.symm_apply_eq]
  exact eq_comm

def ShortOK {k : ℕ} (P Q : PerfectMatching k 3) (x y : Color k)
    (a : Color k × (Color k × Color k)) : Prop :=
  ¬ Fits P ![x, a.1, a.2.1] ∧ ¬ Fits Q ![a.1, y, a.2.2]

def ShortTarget {k : ℕ} (P Q : PerfectMatching k 3) (x : Color k) : Color k :=
  transport Q 0 1 (transport P 0 1 x)

private theorem short_transfer {k : ℕ} (P Q : PerfectMatching k 3) (x y : Color k) :
    count (ShortOK P Q x y) = shortBase k + delta (ShortTarget P Q x) y := by
  unfold ShortOK
  rw [count_fibers (fun m (leaves : Color k × Color k) =>
    ¬ Fits P ![x, m, leaves.1] ∧ ¬ Fits Q ![m, y, leaves.2])]
  calc
    _ = ∑ m, ((k : ℤ) - delta (transport P 0 1 x) m) *
          ((k : ℤ) - delta ((transport Q 0 1).symm y) m) := by
      apply Finset.sum_congr rfl
      intro m _
      simp only [fits_three]
      rw [count_prod (fun z => ¬ (m = transport P 0 1 x ∧ z = transport P 0 2 x))
        (fun z => ¬ (y = transport Q 0 1 m ∧ z = transport Q 0 2 m))]
      rw [count_leaf, count_leaf, delta_pullback]
      simp only [delta, eq_comm]
    _ = ∑ m, ((k : ℤ) + (-1) * delta (transport P 0 1 x) m) *
          ((k : ℤ) + (-1) * delta ((transport Q 0 1).symm y) m) := by
      apply Finset.sum_congr rfl
      intro m _
      ring
    _ = _ := by
      rw [sum_two_weights, delta_comm (transport P 0 1 x), delta_pullback]
      unfold shortBase ShortTarget
      ring

def LongOK {k : ℕ} (P Q R : PerfectMatching k 2) (x y : Color k)
    (a : Color k × Color k) : Prop :=
  ¬ Fits P ![x, a.1] ∧ ¬ Fits Q ![a.1, a.2] ∧ ¬ Fits R ![a.2, y]

def LongTarget {k : ℕ} (P Q R : PerfectMatching k 2) (x : Color k) : Color k :=
  transport R 0 1 (transport Q 0 1 (transport P 0 1 x))

private theorem count_two_off {k : ℕ} (x y : Color k) :
    count (fun z => z ≠ x ∧ z ≠ y) = (k : ℤ) - 2 + delta x y := by
  classical
  by_cases h : x = y
  · subst y
    simp only [and_self, count_off, delta, ite_true]
    ring
  · have hpred : (fun z : Color k => z ≠ x ∧ z ≠ y) = fun z => ¬ (z = x ∨ z = y) := by
      funext z
      exact propext not_or.symm
    rw [hpred, count_not]
    simp [delta, h, count_card, Fintype.card_subtype_eq_or_eq_of_ne]

private theorem long_transfer {k : ℕ} (P Q R : PerfectMatching k 2) (x y : Color k) :
    count (LongOK P Q R x y) = longBase k - delta (LongTarget P Q R x) y := by
  classical
  unfold LongOK
  rw [count_fibers (fun m z => ¬ Fits P ![x, m] ∧ ¬ Fits Q ![m, z] ∧ ¬ Fits R ![z, y])]
  calc
    _ = ∑ m, (1 - delta (transport P 0 1 x) m) *
          ((k : ℤ) - 2 + delta ((transport Q 0 1).symm ((transport R 0 1).symm y)) m) := by
      apply Finset.sum_congr rfl
      intro m _
      simp only [fits_two]
      by_cases h : m = transport P 0 1 x
      · simp [h, delta, count_card]
      · simp only [h, not_false_eq_true, true_and]
        rw [show (fun z => z ≠ transport Q 0 1 m ∧ y ≠ transport R 0 1 z) =
          (fun z => z ≠ transport Q 0 1 m ∧ z ≠ (transport R 0 1).symm y) by
          funext z
          have he : y = transport R 0 1 z ↔ z = (transport R 0 1).symm y := by
            rw [eq_comm (a := y), Equiv.eq_symm_apply]
          exact propext (and_congr_right fun _ => not_congr he)]
        rw [count_two_off, delta_pullback]
        simp [delta, Ne.symm h]
    _ = _ := by
      have h := sum_two_weights (transport P 0 1 x)
        ((transport Q 0 1).symm ((transport R 0 1).symm y)) 1 ((k : ℤ) - 2) (-1) 1
      simp only [one_mul, neg_mul, ← sub_eq_add_neg] at h
      rw [h, delta_comm (transport P 0 1 x), delta_pullback, delta_comm
        (transport Q 0 1 (transport P 0 1 x)), delta_pullback]
      unfold longBase LongTarget
      ring

abbrev ShortInterior (k : ℕ) := Color k × (Color k × Color k)
abbrev LongInterior (k : ℕ) := Color k × Color k
abbrev Assignments (k : ℕ) :=
  Color k × (Color k × (ShortInterior k × (ShortInterior k × LongInterior k)))

def decode {k : ℕ} (a : Assignments k) : Coloring k
  | .s => a.1
  | .t => a.2.1
  | .u => a.2.2.1.1
  | .v => a.2.2.2.1.1
  | .w => a.2.2.2.2.1
  | .z => a.2.2.2.2.2
  | .ua => a.2.2.1.2.1
  | .ub => a.2.2.1.2.2
  | .va => a.2.2.2.1.2.1
  | .vb => a.2.2.2.1.2.2

def assignmentEquiv (k : ℕ) : Assignments k ≃ Coloring k where
  toFun := decode
  invFun f := (f .s, f .t, (f .u, f .ua, f .ub), (f .v, f .va, f .vb), f .w, f .z)
  left_inv _ := rfl
  right_inv f := by funext vertex; cases vertex <;> rfl

private theorem restrict_su {k : ℕ} (f : Coloring k) :
    (fun i => f (Edge.su.vertex i)) = ![f .s, f .u, f .ua] := by funext i; fin_cases i <;> rfl

private theorem restrict_ut {k : ℕ} (f : Coloring k) :
    (fun i => f (Edge.ut.vertex i)) = ![f .u, f .t, f .ub] := by funext i; fin_cases i <;> rfl

private theorem restrict_sv {k : ℕ} (f : Coloring k) :
    (fun i => f (Edge.sv.vertex i)) = ![f .s, f .v, f .va] := by funext i; fin_cases i <;> rfl

private theorem restrict_vt {k : ℕ} (f : Coloring k) :
    (fun i => f (Edge.vt.vertex i)) = ![f .v, f .t, f .vb] := by funext i; fin_cases i <;> rfl

private theorem restrict_sw {k : ℕ} (f : Coloring k) :
    (fun i => f (Edge.sw.vertex i)) = ![f .s, f .w] := by funext i; fin_cases i <;> rfl

private theorem restrict_wz {k : ℕ} (f : Coloring k) :
    (fun i => f (Edge.wz.vertex i)) = ![f .w, f .z] := by funext i; fin_cases i <;> rfl

private theorem restrict_zt {k : ℕ} (f : Coloring k) :
    (fun i => f (Edge.zt.vertex i)) = ![f .z, f .t] := by funext i; fin_cases i <;> rfl

def AssignmentAllowed {k : ℕ} (P : PerfectCover k) (a : Assignments k) : Prop :=
  ShortOK (P .su) (P .ut) a.1 a.2.1 a.2.2.1 ∧
    ShortOK (P .sv) (P .vt) a.1 a.2.1 a.2.2.2.1 ∧
    LongOK (P .sw) (P .wz) (P .zt) a.1 a.2.1 a.2.2.2.2

private theorem assignment_allowed_iff {k : ℕ} (P : PerfectCover k) (a : Assignments k) :
    AssignmentAllowed P a ↔ PerfectAllowed P (assignmentEquiv k a) := by
  change AssignmentAllowed P a ↔ PerfectAllowed P (decode a)
  constructor
  · rintro ⟨⟨hsu, hut⟩, ⟨hsv, hvt⟩, hsw, hwz, hzt⟩ e
    cases e
    · rwa [restrict_su]
    · rwa [restrict_ut]
    · rwa [restrict_sv]
    · rwa [restrict_vt]
    · rwa [restrict_sw]
    · rwa [restrict_wz]
    · rwa [restrict_zt]
  · intro h
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
    · have he := h .su
      rw [restrict_su] at he
      exact he
    · have he := h .ut
      rw [restrict_ut] at he
      exact he
    · have he := h .sv
      rw [restrict_sv] at he
      exact he
    · have he := h .vt
      rw [restrict_vt] at he
      exact he
    · have he := h .sw
      rw [restrict_sw] at he
      exact he
    · have he := h .wz
      rw [restrict_wz] at he
      exact he
    · have he := h .zt
      rw [restrict_zt] at he
      exact he

private theorem assignment_count {k : ℕ} (P : PerfectCover k) :
    count (PerfectAllowed P) =
      ∑ x, row (ShortTarget (P .su) (P .ut) x) (ShortTarget (P .sv) (P .vt) x)
        (LongTarget (P .sw) (P .wz) (P .zt) x) := by
  rw [← count_congr ((assignmentEquiv k).subtypeEquiv (assignment_allowed_iff P))]
  unfold AssignmentAllowed row
  rw [count_fibers (fun x (a : Color k × (ShortInterior k × (ShortInterior k × LongInterior k))) =>
    ShortOK (P .su) (P .ut) x a.1 a.2.1 ∧
      ShortOK (P .sv) (P .vt) x a.1 a.2.2.1 ∧ LongOK (P .sw) (P .wz) (P .zt) x a.1 a.2.2.2)]
  apply Finset.sum_congr rfl
  intro x _
  rw [count_fibers (fun y (a : ShortInterior k × (ShortInterior k × LongInterior k)) =>
    ShortOK (P .su) (P .ut) x y a.1 ∧
      ShortOK (P .sv) (P .vt) x y a.2.1 ∧ LongOK (P .sw) (P .wz) (P .zt) x y a.2.2)]
  apply Finset.sum_congr rfl
  intro y _
  rw [count_prod (ShortOK (P .su) (P .ut) x y) (fun a : ShortInterior k × LongInterior k =>
    ShortOK (P .sv) (P .vt) x y a.1 ∧ LongOK (P .sw) (P .wz) (P .zt) x y a.2)]
  rw [count_prod (ShortOK (P .sv) (P .vt) x y) (LongOK (P .sw) (P .wz) (P .zt) x y)]
  rw [short_transfer, short_transfer, long_transfer, mul_assoc]

private theorem natural_minimum_perfect {k : ℕ} (hk : 2 ≤ k) (P : PerfectCover k) :
    count (PerfectAllowed (natural k)) ≤ count (PerfectAllowed P) := by
  rw [assignment_count, assignment_count]
  apply Finset.sum_le_sum
  intro x _
  exact row_minimum hk _ _ _ x

def Proper {k : ℕ} (f : Coloring k) : Prop :=
  ∀ e ∈ hyperedges, ∃ first ∈ e, ∃ second ∈ e, f first ≠ f second

private theorem natural_iff_proper {k : ℕ} (f : Coloring k) :
    PerfectAllowed (natural k) f ↔ Proper f := by
  classical
  constructor
  · intro h E hE
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hE
    let i : Fin e.arity := ⟨0, by cases e <;> decide⟩
    have he : ¬ ∀ j, f (e.vertex j) = f (e.vertex i) :=
      fun hmono => h e ⟨f (e.vertex i), hmono⟩
    obtain ⟨j, hj⟩ := not_forall.mp he
    exact ⟨e.vertex j, Finset.mem_image_of_mem _ (Finset.mem_univ _),
      e.vertex i, Finset.mem_image_of_mem _ (Finset.mem_univ _), hj⟩
  · intro h e
    rintro ⟨a, ha⟩
    obtain ⟨first, hfirst, second, hsecond, hne⟩ := h e.vertices (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hfirst
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hsecond
    exact hne ((ha i).trans (ha j).symm)

private theorem natural_minimum {k : ℕ} (hk : 2 ≤ k) (M : Cover k) :
    count (Proper (k := k)) ≤ count (Allowed M) := by
  obtain ⟨P, hP⟩ := cover_completion M
  have h : count (Proper (k := k)) = count (PerfectAllowed (natural k)) := by
    congr 1
    funext f
    exact propext (natural_iff_proper f).symm
  rw [h]
  refine (natural_minimum_perfect hk P).trans (count_mono ?_)
  intro f hf e he
  exact hf e ((fits_iff_mem _ _).mpr (hP e he))

noncomputable def properCard (k : ℕ) : ℕ := Nat.card {f : Coloring k // Proper f}

noncomputable def coverCard {k : ℕ} (M : Cover k) : ℕ := Nat.card {f : Coloring k // Allowed M f}

private theorem dp_least {k : ℕ} (hk : 2 ≤ k) :
    IsLeast (Set.range (coverCard (k := k))) (properCard k) := by
  constructor
  · refine ⟨fun e => (natural k e).toMatching, ?_⟩
    change Nat.card {f : Coloring k // Allowed (fun e => (natural k e).toMatching) f} =
      Nat.card {f : Coloring k // Proper f}
    apply Nat.card_congr (Equiv.subtypeEquiv (Equiv.refl _) _)
    intro f
    exact (perfectAllowed_iff _ f).symm.trans (natural_iff_proper f)
  · rintro _ ⟨M, rfl⟩
    have h := natural_minimum hk M
    change (properCard k : ℤ) ≤ (coverCard M : ℤ) at h
    exact_mod_cast h

noncomputable def dpCard (k : ℕ) : ℕ := sInf (Set.range (coverCard (k := k)))

private theorem dp_eq_proper {k : ℕ} (hk : 2 ≤ k) :
    dpCard k = properCard k :=
  (dp_least hk).csInf_eq

end DPCount

/-!
# Berge girth of the expanded theta hypergraph

The vertex order is `s, t, u, v, w, z, l0, l1, l2, l3`.
The first four edges are the two short paths with private leaves, followed by
the three ordinary edges of the long path.
-/

namespace DPGirth

abbrev Vertex := Fin 10
abbrev Edge := Fin 7

/-- The indexed edge sets used by the girth proof and the coloring count. -/
def edge : Edge → Finset Vertex :=
  ![{0, 2, 6}, {2, 1, 7}, {0, 3, 8}, {3, 1, 9}, {0, 4}, {4, 5}, {5, 1}]

private theorem edge_injective : Function.Injective edge := by
  change ∀ i j : Edge, edge i = edge j → i = j
  decide

private theorem edge_card_ge_two : ∀ i : Edge, 2 ≤ (edge i).card := by decide

/-- Advance one position, wrapping around at the end. -/
def cyclicSucc {n : ℕ} (i : Fin n) : Fin n :=
  ⟨(i.val + 1) % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

/-- The lists and incidences of a cyclic sequence. For an injective edge map,
distinct edge indices give distinct edge sets. Edge `i` joins positions `i`
and `cyclicSucc i`, a cyclic shift of the indexing on page 2 of the paper. -/
structure CycleData {V E : Type*} (edges : E → Finset V) (n : ℕ) where
  vertices : Fin n → V
  edgeIndices : Fin n → E
  vertices_injective : Function.Injective vertices
  edgeIndices_injective : Function.Injective edgeIndices
  incidence (i : Fin n) :
    vertices i ∈ edges (edgeIndices i) ∧ vertices (cyclicSucc i) ∈ edges (edgeIndices i)

/-- A Berge cycle has at least two steps. At length one the two positions in
the incidence formula on page 2 coincide, so that formula alone admits a
singleton sequence on any incident vertex and edge. -/
def HasBergeCycle {V E : Type*} (edges : E → Finset V) (n : ℕ) : Prop :=
  2 ≤ n ∧ Nonempty (CycleData edges n)

/-- A finite girth is an attained minimum of the Berge cycle lengths. -/
def HasBergeGirth {V E : Type*} (edges : E → Finset V) (girth : ℕ) : Prop :=
  HasBergeCycle edges girth ∧ ∀ n : ℕ, HasBergeCycle edges n → girth ≤ n

private theorem common_vertices_eq :
    ∀ a b : Edge, a ≠ b →
      ∀ x : Vertex, x ∈ edge a → x ∈ edge b →
      ∀ y : Vertex, y ∈ edge a → y ∈ edge b → x = y := by
  decide

private theorem no_cycle_two : ¬ HasBergeCycle edge 2 := by
  rintro ⟨_, ⟨cycle⟩⟩
  have distinct : (0 : Fin 2) ≠ 1 := by decide
  have first := cycle.incidence 0
  have second := cycle.incidence 1
  exact cycle.vertices_injective.ne distinct
    (common_vertices_eq (cycle.edgeIndices 0) (cycle.edgeIndices 1)
      (cycle.edgeIndices_injective.ne distinct)
      (cycle.vertices 0) first.1 second.2 (cycle.vertices 1) first.2 second.1)

private theorem no_triangle :
    ∀ a b c : Edge, a ≠ b → b ≠ c → c ≠ a →
      ∀ x : Vertex, x ∈ edge c → x ∈ edge a →
      ∀ y : Vertex, y ∈ edge a → y ∈ edge b → x ≠ y →
      ∀ z : Vertex, z ∈ edge b → z ∈ edge c → y ≠ z → z ≠ x → False := by
  decide

private theorem no_cycle_three : ¬ HasBergeCycle edge 3 := by
  rintro ⟨_, ⟨cycle⟩⟩
  have distinct01 : (0 : Fin 3) ≠ 1 := by decide
  have distinct12 : (1 : Fin 3) ≠ 2 := by decide
  have distinct20 : (2 : Fin 3) ≠ 0 := by decide
  have first := cycle.incidence 0
  have second := cycle.incidence 1
  have third := cycle.incidence 2
  exact no_triangle (cycle.edgeIndices 0) (cycle.edgeIndices 1) (cycle.edgeIndices 2)
    (cycle.edgeIndices_injective.ne distinct01) (cycle.edgeIndices_injective.ne distinct12)
    (cycle.edgeIndices_injective.ne distinct20)
    (cycle.vertices 0) third.2 first.1
    (cycle.vertices 1) first.2 second.1 (cycle.vertices_injective.ne distinct01)
    (cycle.vertices 2) second.2 third.1 (cycle.vertices_injective.ne distinct12)
    (cycle.vertices_injective.ne distinct20)

/-- The cycle `s, u, t, v` through the two short paths. -/
def fourCycle : CycleData edge 4 where
  vertices := ![0, 2, 1, 3]
  edgeIndices := ![0, 1, 3, 2]
  vertices_injective := by
    change ∀ i j : Fin 4, (![0, 2, 1, 3] : Fin 4 → Vertex) i =
      (![0, 2, 1, 3] : Fin 4 → Vertex) j → i = j
    decide
  edgeIndices_injective := by
    change ∀ i j : Fin 4, (![0, 1, 3, 2] : Fin 4 → Edge) i =
      (![0, 1, 3, 2] : Fin 4 → Edge) j → i = j
    decide
  incidence := by decide

private theorem has_cycle_four : HasBergeCycle edge 4 := ⟨by decide, ⟨fourCycle⟩⟩

private theorem berge_girth_four : HasBergeGirth edge 4 := by
  refine ⟨has_cycle_four, ?_⟩
  intro n cycle
  by_contra! shorter
  have atLeastTwo := cycle.1
  have cases : n = 2 ∨ n = 3 := by omega
  rcases cases with rfl | rfl
  · exact no_cycle_two cycle
  · exact no_cycle_three cycle

end DPGirth

/-!
# Cui–Wan–Dong Problem 1 (arXiv:2602.06747v1, p. 2)

In §2.2 the printed cover-domain inclusion uses `V(H)`. The definition of
the domain family, the edge-deletion rule and the natural cover specify
`E(H)` as its intended right-hand side. We group the partial maps by that
edge domain. On a fixed edge they form a finite matching.
-/

namespace CuiWanDong

/-- A finite simple hypergraph on a nonempty finite vertex type, with an
injective indexing of its edge set. Finiteness and nonemptiness are imposed
on the types in the universal claim. -/
structure Hypergraph (V E : Type) where
  edge : E → Finset V
  edge_injective : Function.Injective edge
  edge_card_ge_two : ∀ e, 2 ≤ (edge e).card

/-- The paper's label set ⟦k⟧. -/
abbrev PaperColor (k : ℕ) := {i : ℕ // 1 ≤ i ∧ i ≤ k}

private def colorEquiv (k : ℕ) : PaperColor k ≃ Fin k where
  toFun i := ⟨i.val - 1, by have := i.property; omega⟩
  invFun i := ⟨i.val + 1, by have := i.isLt; omega⟩
  left_inv i := by
    apply Subtype.ext
    change i.val - 1 + 1 = i.val
    have := i.property
    omega
  right_inv i := by
    apply Fin.ext
    change i.val + 1 - 1 = i.val
    omega

/-- The forbidden partial maps on one edge. Because they have the same
domain, graph disjointness is equivalent to distinct values at every
vertex of that domain for any two distinct maps. -/
structure EdgeMatching {V : Type} (s : Finset V) (k : ℕ) where
  forbidden : Finset (↥s → PaperColor k)
  disjoint : ∀ ⦃f g⦄, f ∈ forbidden → g ∈ forbidden → ∀ v, f v = g v → f = g

namespace Hypergraph

variable {V E : Type} (H : Hypergraph V E)

abbrev Cover (k : ℕ) := (e : E) → EdgeMatching (H.edge e) k

def Proper {k : ℕ} (f : V → PaperColor k) : Prop :=
  ∀ e, ∃ u ∈ H.edge e, ∃ v ∈ H.edge e, f u ≠ f v

def Allowed {k : ℕ} (M : H.Cover k) (f : V → PaperColor k) : Prop :=
  ∀ e, (fun v : ↥(H.edge e) => f v.val) ∉ (M e).forbidden

noncomputable def properCard (k : ℕ) : ℕ := Nat.card {f // H.Proper (k := k) f}

noncomputable def coverCard {k : ℕ} (M : H.Cover k) : ℕ := Nat.card {f // H.Allowed M f}

/-- The DP color function is the minimum over all edge-wise matchings. -/
noncomputable def dpCard (k : ℕ) : ℕ := sInf (Set.range (H.coverCard (k := k)))

/-- The natural cover forbids exactly the constant maps on each edge. -/
noncomputable def naturalCover (k : ℕ) : H.Cover k := by
  classical
  exact fun e => {
    forbidden := Finset.univ.image (fun a : Fin k => fun _ : ↥(H.edge e) =>
      (colorEquiv k).symm a)
    disjoint := by
      intro f g hf hg v hv
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hf
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hg
      exact congrArg (fun a : PaperColor k => fun _ : ↥(H.edge e) => a) hv }

private theorem mem_naturalCover_iff {k : ℕ} (e : E) (p : ↥(H.edge e) → PaperColor k) :
    p ∈ (H.naturalCover k e).forbidden ↔ ∃ a, ∀ v, p v = a := by
  classical
  constructor
  · intro hp
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hp
    exact ⟨(colorEquiv k).symm a, fun _ => rfl⟩
  · rintro ⟨a, ha⟩
    refine Finset.mem_image.mpr ⟨colorEquiv k a, Finset.mem_univ _, ?_⟩
    funext v
    exact ((colorEquiv k).symm_apply_apply a).trans (ha v).symm

private theorem naturalCover_iff_proper {k : ℕ} (f : V → PaperColor k) :
    H.Allowed (H.naturalCover k) f ↔ H.Proper f := by
  classical
  simp only [Allowed, mem_naturalCover_iff, Proper]
  constructor
  · intro h e
    obtain ⟨v, hv⟩ := Finset.card_pos.mp ((by decide : 0 < 2).trans_le (H.edge_card_ge_two e))
    have hne : ¬ ∀ u : ↥(H.edge e), f u.val = f v := fun he => h e ⟨f v, he⟩
    obtain ⟨u, hu⟩ := not_forall.mp hne
    exact ⟨u.val, u.property, v, hv, hu⟩
  · intro h e
    rintro ⟨a, ha⟩
    obtain ⟨u, hu, v, hv, hne⟩ := h e
    exact hne ((ha ⟨u, hu⟩).trans (ha ⟨v, hv⟩).symm)

private theorem naturalCover_card {k : ℕ} :
    H.coverCard (H.naturalCover k) = H.properCard k :=
  Nat.card_congr ((Equiv.refl _).subtypeEquiv (H.naturalCover_iff_proper (k := k)))

end Hypergraph

/-- The universal assertion asked about in Cui–Wan–Dong, Problem 1.
An even girth is a finite attained minimum with even length. We use the
paper's implicit convention that a Berge cycle has length at least two.
At length one the displayed incidence condition alone admits a singleton
sequence. For the paper's positive threshold `N`, integers `k ≥ N` are
exactly the naturals tested here. -/
def problem1Claim : Prop :=
  ∀ (V E : Type) [Finite V] [Finite E] [Nonempty V] (H : Hypergraph V E) (g : ℕ),
    DPGirth.HasBergeGirth H.edge g → Even g →
      ∃ N : ℕ, 0 < N ∧ ∀ k ≥ N, H.dpCard k < H.properCard k

/-- The counterexample, indexed as in the independently compiled girth module. -/
def expandedTheta : Hypergraph DPGirth.Vertex DPGirth.Edge where
  edge := DPGirth.edge
  edge_injective := DPGirth.edge_injective
  edge_card_ge_two := DPGirth.edge_card_ge_two

private def vertexEquiv : DPCount.Vertex ≃ DPGirth.Vertex where
  toFun
    | .s => 0
    | .t => 1
    | .u => 2
    | .v => 3
    | .w => 4
    | .z => 5
    | .ua => 6
    | .ub => 7
    | .va => 8
    | .vb => 9
  invFun := ![.s, .t, .u, .v, .w, .z, .ua, .ub, .va, .vb]
  left_inv x := by cases x <;> rfl
  right_inv x := by fin_cases x <;> rfl

private def edgeEquiv : DPCount.Edge ≃ DPGirth.Edge where
  toFun
    | .su => 0
    | .ut => 1
    | .sv => 2
    | .vt => 3
    | .sw => 4
    | .wz => 5
    | .zt => 6
  invFun := ![.su, .ut, .sv, .vt, .sw, .wz, .zt]
  left_inv e := by cases e <;> rfl
  right_inv e := by fin_cases e <;> rfl

/-- Compare the original edge supports by direct finite computation. -/
private theorem edge_supports_match :
    ∀ e : DPCount.Edge, e.vertices.map vertexEquiv.toEmbedding = DPGirth.edge (edgeEquiv e) := by
  decide

private theorem vertex_mem_iff (e : DPCount.Edge) (x : DPCount.Vertex) :
    x ∈ e.vertices ↔ vertexEquiv x ∈ expandedTheta.edge (edgeEquiv e) := by
  change x ∈ e.vertices ↔ vertexEquiv x ∈ DPGirth.edge (edgeEquiv e)
  rw [← edge_supports_match e]
  exact (Finset.mem_map' vertexEquiv.toEmbedding).symm

private noncomputable def slotEquiv (e : DPCount.Edge) :
    Fin e.arity ≃ ↥(expandedTheta.edge (edgeEquiv e)) :=
  e.slotEquiv.trans (vertexEquiv.subtypeEquiv (vertex_mem_iff e))

private def coloringEquiv (k : ℕ) :
    (DPGirth.Vertex → PaperColor k) ≃ DPCount.Coloring k :=
  vertexEquiv.symm.arrowCongr (colorEquiv k)

private noncomputable def tupleEquiv (k : ℕ) (e : DPCount.Edge) :
    (↥(expandedTheta.edge (edgeEquiv e)) → PaperColor k) ≃ (Fin e.arity → Fin k) :=
  (slotEquiv e).symm.arrowCongr (colorEquiv k)

private theorem edgeMatching_eq_of_forbidden_eq {V : Type} {s : Finset V} {k : ℕ}
    {M P : EdgeMatching s k} (h : M.forbidden = P.forbidden) : M = P := by
  cases M
  cases P
  cases h
  rfl

private theorem matching_eq_of_forbidden_eq {k n : ℕ} {M P : DPCount.Matching k n}
    (h : M.forbidden = P.forbidden) : M = P := by
  cases M
  cases P
  cases h
  rfl

private noncomputable def matchingEquiv (k : ℕ) (e : DPCount.Edge) :
    EdgeMatching (expandedTheta.edge (edgeEquiv e)) k ≃ DPCount.Matching k e.arity where
  toFun M := {
    forbidden := M.forbidden.map (tupleEquiv k e).toEmbedding
    disjoint := by
      intro f g hf hg i heq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hf
      obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hg
      exact congrArg (tupleEquiv k e) (M.disjoint hp hq (slotEquiv e i)
        ((colorEquiv k).injective heq)) }
  invFun M := {
    forbidden := M.forbidden.map (tupleEquiv k e).symm.toEmbedding
    disjoint := by
      intro f g hf hg v heq
      obtain ⟨p, hp, rfl⟩ := Finset.mem_map.mp hf
      obtain ⟨q, hq, rfl⟩ := Finset.mem_map.mp hg
      exact congrArg (tupleEquiv k e).symm (M.disjoint hp hq ((slotEquiv e).symm v)
        ((colorEquiv k).symm.injective heq)) }
  left_inv M := edgeMatching_eq_of_forbidden_eq ((tupleEquiv k e).finsetCongr.left_inv M.forbidden)
  right_inv M := matching_eq_of_forbidden_eq ((tupleEquiv k e).finsetCongr.right_inv M.forbidden)

private noncomputable def coverEquiv (k : ℕ) : expandedTheta.Cover k ≃ DPCount.Cover k :=
  ((Equiv.piCongrLeft (fun e => EdgeMatching (expandedTheta.edge e) k) edgeEquiv).symm).trans
    (Equiv.piCongrRight (matchingEquiv k))

private theorem allowed_transport {k : ℕ} (M : expandedTheta.Cover k)
    (f : DPGirth.Vertex → PaperColor k) :
    expandedTheta.Allowed M f ↔ DPCount.Allowed (coverEquiv k M) (coloringEquiv k f) := by
  have perEdge (e : DPCount.Edge) :
      (fun v : ↥(expandedTheta.edge (edgeEquiv e)) => f v.val) ∉ (M (edgeEquiv e)).forbidden ↔
      (fun i => coloringEquiv k f (e.vertex i)) ∉ (coverEquiv k M e).forbidden :=
    (not_congr (Finset.mem_map' (tupleEquiv k e).toEmbedding)).symm
  constructor
  · intro h e
    exact (perEdge e).mp (h (edgeEquiv e))
  · intro h e
    obtain ⟨e, rfl⟩ := edgeEquiv.surjective e
    exact (perEdge e).mpr (h e)

private theorem coverCard_transport {k : ℕ} (M : expandedTheta.Cover k) :
    expandedTheta.coverCard M = DPCount.coverCard (coverEquiv k M) :=
  Nat.card_congr ((coloringEquiv k).subtypeEquiv (allowed_transport M))

private theorem naturalCover_transport (k : ℕ) :
    coverEquiv k (expandedTheta.naturalCover k) = fun e => (DPCount.natural k e).toMatching := by
  classical
  funext e
  apply matching_eq_of_forbidden_eq
  ext p
  change p ∈ (expandedTheta.naturalCover k (edgeEquiv e)).forbidden.map
      (tupleEquiv k e).toEmbedding ↔ p ∈ (DPCount.natural k e).toMatching.forbidden
  rw [Finset.mem_map_equiv, Hypergraph.mem_naturalCover_iff, ← DPCount.fits_iff_mem]
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨colorEquiv k a, fun i => ?_⟩
    have hi := ha (slotEquiv e i)
    change (colorEquiv k).symm (p ((slotEquiv e).symm (slotEquiv e i))) = a at hi
    rw [Equiv.symm_apply_apply] at hi
    exact ((colorEquiv k).apply_symm_apply (p i)).symm.trans (congrArg (colorEquiv k) hi)
  · rintro ⟨a, ha⟩
    exact ⟨(colorEquiv k).symm a, fun v => congrArg (colorEquiv k).symm (ha ((slotEquiv e).symm v))⟩

private theorem dpCard_transport (k : ℕ) : expandedTheta.dpCard k = DPCount.dpCard k := by
  unfold Hypergraph.dpCard DPCount.dpCard
  congr 1
  ext n
  constructor
  · rintro ⟨M, rfl⟩
    exact ⟨coverEquiv k M, (coverCard_transport M).symm⟩
  · rintro ⟨M, rfl⟩
    obtain ⟨C, rfl⟩ := (coverEquiv k).surjective M
    exact ⟨C, coverCard_transport C⟩

private theorem properCard_transport (k : ℕ) :
    expandedTheta.properCard k = DPCount.properCard k := by
  rw [← Hypergraph.naturalCover_card, coverCard_transport, naturalCover_transport]
  exact Nat.card_congr ((Equiv.refl _).subtypeEquiv fun f =>
    (DPCount.perfectAllowed_iff (DPCount.natural k) f).symm.trans
      (DPCount.natural_iff_proper f))

theorem expandedTheta_girth_four : DPGirth.HasBergeGirth expandedTheta.edge 4 :=
  DPGirth.berge_girth_four

theorem expandedTheta_dp_eq_proper {k : ℕ} (hk : 2 ≤ k) :
    expandedTheta.dpCard k = expandedTheta.properCard k := by
  rw [dpCard_transport, properCard_transport]
  exact DPCount.dp_eq_proper hk

theorem problem1_refutation : ¬ problem1Claim := by
  intro h
  obtain ⟨N, _, hN⟩ :=
    h DPGirth.Vertex DPGirth.Edge expandedTheta 4 expandedTheta_girth_four ⟨2, rfl⟩
  have hlt := hN (max N 2) (le_max_left _ _)
  rw [expandedTheta_dp_eq_proper (le_max_right _ _)] at hlt
  exact (lt_irrefl _ hlt)

end CuiWanDong
