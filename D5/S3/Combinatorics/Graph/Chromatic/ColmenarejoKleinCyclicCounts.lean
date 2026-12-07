/- GID: D5/S3/Combinatorics/Graph/Chromatic/ColmenarejoKleinCyclicCounts
   generality: I
   mirror-B: none(waiver:covered-by-colmenarejo-klein-cactus-blueprint)
   mirror-E: none(waiver:analytical-proof)
   anchors: []
   utility: none
   digest: Cyclic one-ascent orientations give the obstruction counts for cycles with adjacent pendant leaves. -/

import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fin.Basic
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Order.Preorder.Finite
import Mathlib.Data.Fin.Rev
import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Tauto
import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
The cycle of length n + 4 with leaves attached at 0 and 1.
Colors are zero-based (color i represents x_{i+1}).
-/

namespace ColmenarejoKlein

noncomputable section
attribute [local instance] Classical.propDecidable

abbrev Cycle (n : ℕ) := Fin (n + 4)
abbrev Vertex (n : ℕ) := Cycle n ⊕ Fin 2
abbrev Edge (n : ℕ) := Cycle n ⊕ Fin 2

def attach {n : ℕ} (j : Fin 2) : Cycle n := ⟨j.val, by omega⟩

def tail {n : ℕ} : Edge n → Vertex n
  | .inl i => .inl i
  | .inr j => .inl (attach j)

def head {n : ℕ} : Edge n → Vertex n
  | .inl i => .inl (i + 1)
  | .inr j => .inr j

abbrev Coloring (n : ℕ) := Vertex n → Cycle n
abbrev Orientation (n : ℕ) := Edge n → Bool

def Proper {n : ℕ} (c : Coloring n) : Prop :=
  ∀ e, c (tail e) ≠ c (head e)

def Multiplicity {n : ℕ} (c : Coloring n) (k : Cycle n) : ℕ :=
  Fintype.card {v : Vertex n // c v = k}

def Profile {n : ℕ} (a b : Cycle n) (c : Coloring n) : Prop :=
  ∀ k, Multiplicity c k = 1 + (if k = a then 1 else 0) + (if k = b then 1 else 0)

def Asc {n : ℕ} (c : Coloring n) (o : Orientation n) (e : Edge n) : Prop :=
  if o e then c (tail e) < c (head e) else c (head e) < c (tail e)

def OneAscent {n : ℕ} (c : Coloring n) (o : Orientation n) : Prop :=
  ∃! e, Asc c o e

def Cyclic {n : ℕ} (o : Orientation n) : Prop :=
  ∃ b : Bool, ∀ i : Cycle n, o (.inl i) = b

abbrev Valid (n : ℕ) (a b : Cycle n) := {c : Coloring n // Proper c ∧ Profile a b c}

abbrev All (n : ℕ) (a b : Cycle n) :=
  {p : Coloring n × Orientation n // (Proper p.1 ∧ Profile a b p.1) ∧ OneAscent p.1 p.2}

abbrev Forbidden (n : ℕ) (a b : Cycle n) :=
  {p : All n a b // Cyclic p.val.2}

abbrev Allowed (n : ℕ) (a b : Cycle n) :=
  {p : All n a b // ¬Cyclic p.val.2}

def coeff (n : ℕ) (a b : Cycle n) : ℕ := Fintype.card (Allowed n a b)

private def orientAt {n : ℕ} (c : Coloring n) (e : Edge n) : Orientation n :=
  fun f => if f = e then decide (c (tail f) < c (head f))
           else decide (c (head f) < c (tail f))

private theorem asc_orientAt {n : ℕ} {c : Coloring n} (hc : Proper c)
    (e f : Edge n) : Asc c (orientAt c e) f ↔ f = e := by
  have h := hc f
  rcases lt_or_gt_of_ne h with h | h
  · by_cases hf : f = e
    · subst f; simp [Asc, orientAt, h]
    · simp [Asc, orientAt, hf, not_lt_of_ge h.le]
  · by_cases hf : f = e
    · subst f; simp [Asc, orientAt, h, not_lt_of_ge h.le]
    · simp [Asc, orientAt, hf, h, not_lt_of_ge h.le]

private theorem orientAt_eq {n : ℕ} {c : Coloring n} (hc : Proper c)
    (o : Orientation n) (e : Edge n) (he : ∀ f, Asc c o f ↔ f = e) :
    orientAt c e = o := by
  funext f
  have h := (asc_orientAt hc e f).trans (he f).symm
  have hn := hc f
  unfold Asc at h
  cases ho : o f <;> cases ha : orientAt c e f <;>
    simp only [ho, ha, Bool.false_eq_true, Bool.true_eq_false, ↓reduceIte] at h ⊢
  all_goals exact False.elim (by rcases lt_or_gt_of_ne hn with hl | hl <;> exact (not_lt_of_ge hl.le) (by tauto))

private def allEquiv (n : ℕ) (a b : Cycle n) : Valid n a b × Edge n ≃ All n a b :=
  Equiv.ofBijective
    (fun p => ⟨(p.1.val, orientAt p.1.val p.2),
      p.1.property, ⟨p.2, (asc_orientAt p.1.property.1 _ _).2 rfl,
        fun f hf => (asc_orientAt p.1.property.1 _ _).1 hf⟩⟩) (by
      constructor
      · intro x y h
        have hp := congrArg Subtype.val h
        have hc : x.1.val = y.1.val := congrArg Prod.fst hp
        have ho : orientAt x.1.val x.2 = orientAt y.1.val y.2 := congrArg Prod.snd hp
        have hf : Asc x.1.val (orientAt x.1.val x.2) y.2 := by
          rw [ho, hc]
          exact (asc_orientAt y.1.property.1 _ _).2 rfl
        exact Prod.ext (Subtype.ext hc) ((asc_orientAt x.1.property.1 _ _).1 hf).symm
      · intro p
        obtain ⟨e, he, hu⟩ := p.property.2
        refine ⟨(⟨p.val.1, p.property.1⟩, e), Subtype.ext (Prod.ext rfl ?_)⟩
        exact orientAt_eq p.property.1.1 _ _ (fun f => ⟨hu f, fun h => h ▸ he⟩))

private theorem multiplicity_perm {n : ℕ} (c : Coloring n) (σ : Cycle n ≃ Cycle n)
    (k : Cycle n) : Multiplicity (σ ∘ c) k = Multiplicity c (σ.symm k) := by
  apply Fintype.card_congr
  exact Equiv.subtypeEquiv (Equiv.refl _) (fun v => by
    change σ (c v) = k ↔ c v = σ.symm k
    rw [Equiv.eq_symm_apply])

private def validPerm (n : ℕ) (a b : Cycle n) (σ : Cycle n ≃ Cycle n) :
    Valid n a b ≃ Valid n (σ a) (σ b) := by
  refine ⟨fun c => ⟨σ ∘ c.val, (fun e h => c.property.1 e (σ.injective h)), fun k => by
      rw [multiplicity_perm, c.property.2]
      simp only [Equiv.symm_apply_eq]⟩,
    fun c => ⟨σ.symm ∘ c.val, (fun e h => c.property.1 e (σ.symm.injective h)), fun k => by
      rw [multiplicity_perm, c.property.2]
      simp only [Equiv.symm_symm, EmbeddingLike.apply_eq_iff_eq]⟩, ?_, ?_⟩
  · intro c
    apply Subtype.ext
    funext v
    exact σ.symm_apply_apply _
  · intro c
    apply Subtype.ext
    funext v
    exact σ.apply_symm_apply _

private theorem all_card_perm (n : ℕ) (a b : Cycle n) (σ : Cycle n ≃ Cycle n) :
    Fintype.card (All n a b) = Fintype.card (All n (σ a) (σ b)) := by
  exact Fintype.card_congr ((allEquiv n a b).symm.trans
    (((validPerm n a b σ).prodCongr (Equiv.refl _)).trans (allEquiv n (σ a) (σ b))))

private theorem coeff_eq_sub (n : ℕ) (a b : Cycle n) :
    coeff n a b = Fintype.card (All n a b) - Fintype.card (Forbidden n a b) := by
  exact Fintype.card_subtype_compl (fun p : All n a b => Cyclic p.val.2)

private theorem add_one_castSucc {n : ℕ} (i : Fin (n + 3)) :
    (i.castSucc : Cycle n) + 1 = i.succ := by
  apply Fin.ext
  rw [Fin.val_add, Fin.val_one]
  change (i.val + 1) % (n + 4) = i.val + 1
  exact Nat.mod_eq_of_lt (by have := i.isLt; omega)

private theorem no_all_increasing {n : ℕ} (f : Cycle n → Cycle n) :
    ¬ ∀ i, f i < f (i + 1) := by
  intro h
  have hm : StrictMono f := Fin.strictMono_iff_lt_succ.mpr (fun i => by
    simpa only [add_one_castSucc] using h i.castSucc)
  have hz : (Fin.last (n + 3) : Cycle n) + 1 = 0 := by
    apply Fin.ext
    simp
  have hlast := h (Fin.last (n + 3))
  rw [hz] at hlast
  have hlt := hm (show (0 : Cycle n) < Fin.last (n + 3) by
    change 0 < n + 3
    omega)
  exact (not_lt_of_ge hlt.le) hlast

/-- A cyclic color sequence with one strict descent is a rotation of the
increasing enumeration, including for arbitrary cycle length. -/
private theorem rotation_of_unique_descent {n : ℕ} (f : Cycle n → Cycle n)
    (hne : ∀ i, f i ≠ f (i + 1))
    (r : Cycle n) (hr : ∀ i, f (i + 1) < f i ↔ i = r) :
    ∀ i, f i = i - (r + 1) := by
  let g : Cycle n → Cycle n := fun j => f (r + 1 + j)
  have hg : StrictMono g := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro j
    have hadd : r + 1 + (j.succ : Cycle n) = (r + 1 + j.castSucc) + 1 := by
      rw [← add_one_castSucc]
      abel
    have hne' : r + 1 + (j.castSucc : Cycle n) ≠ r := by
      intro h
      have h' : (j.castSucc : Cycle n) + 1 = 0 := by
        calc
          j.castSucc + 1 = (r + 1 + j.castSucc) - r := by abel
          _ = 0 := by rw [h, sub_self]
      rw [add_one_castSucc] at h'
      have := congrArg Fin.val h'
      simp at this
    have hlt : ¬ f ((r + 1 + j.castSucc) + 1) < f (r + 1 + j.castSucc) :=
      fun h => hne' ((hr _).mp h)
    change f (r + 1 + j.castSucc) < f (r + 1 + j.succ)
    rw [hadd]
    exact lt_of_le_of_ne (le_of_not_gt hlt) (hne _)
  have he : g = id := hg.eq_id
  intro i
  have h := congrFun he (i - (r + 1))
  change f (r + 1 + (i - (r + 1))) = i - (r + 1) at h
  rw [add_comm, sub_add_cancel] at h
  exact h

private def orderColor {n : ℕ} (b : Bool) (c : Coloring n) (i : Cycle n) : Cycle n :=
  if b then (c (.inl i)).rev else c (.inl i)

private theorem descent_iff_asc {n : ℕ} (c : Coloring n) (o : Orientation n)
    (b : Bool) (hb : ∀ i : Cycle n, o (.inl i) = b) (i : Cycle n) :
    orderColor b c (i + 1) < orderColor b c i ↔ Asc c o (.inl i) := by
  cases b <;> simp [orderColor, Asc, hb, tail, head, Fin.rev_lt_rev]

/-- Every forbidden pair has a cyclically monotone permutation on its cycle.
In particular its sole ascent is on the cycle. -/
private theorem forbidden_rotation {n : ℕ} {a b : Cycle n} (p : Forbidden n a b) :
    ∃ (d : Bool) (t : Cycle n),
      (∀ i : Cycle n, p.val.val.2 (.inl i) = d) ∧
      (∀ i : Cycle n, orderColor d p.val.val.1 i = t + i) ∧
      (∀ j : Fin 2, ¬ Asc p.val.val.1 p.val.val.2 (.inr j)) := by
  obtain ⟨d, hd⟩ := p.property
  let c := p.val.val.1
  let o := p.val.val.2
  let f := orderColor d c
  have hne : ∀ i, f i ≠ f (i + 1) := by
    intro i
    have h := p.val.property.1.1 (.inl i)
    change c (.inl i) ≠ c (.inl (i + 1)) at h
    cases d <;> simpa [f, orderColor] using h
  have hex : ∃ i, f (i + 1) < f i := by
    by_contra h
    apply no_all_increasing f
    intro i
    exact lt_of_le_of_ne (le_of_not_gt (fun hi => h ⟨i, hi⟩)) (hne i)
  obtain ⟨r, hr⟩ := hex
  obtain ⟨e, he, hu⟩ := p.val.property.2
  have her : Sum.inl r = e := hu _ ((descent_iff_asc c o d hd r).mp hr)
  have hdesc : ∀ i, f (i + 1) < f i ↔ i = r := by
    intro i
    constructor
    · intro hi
      exact Sum.inl.inj ((hu _ ((descent_iff_asc c o d hd i).mp hi)).trans her.symm)
    · rintro rfl
      exact hr
  refine ⟨d, -(r + 1), hd, ?_, ?_⟩
  · intro i
    rw [show orderColor d c i = i - (r + 1) from rotation_of_unique_descent f hne r hdesc i]
    abel
  · intro j hj
    have h := (hu _ hj).trans her.symm
    exact Sum.inr_ne_inl h

/-- A rotation or reversed rotation, parameterized by the actual color at 0. -/
def cycleColor {n : ℕ} (d : Bool) (x i : Cycle n) : Cycle n :=
  if d then x - i else x + i

def leafColor {n : ℕ} (a b : Cycle n) (s : Bool) (j : Fin 2) : Cycle n :=
  if (j = 0) = (s = false) then a else b

def candidateColor {n : ℕ} (a b : Cycle n) (d s : Bool) (x : Cycle n) : Coloring n
  | .inl i => cycleColor d x i
  | .inr j => leafColor a b s j

private theorem cycleColor_bijective {n : ℕ} (d : Bool) (x : Cycle n) :
    Function.Bijective (cycleColor d x) := by
  cases d
  · exact ⟨fun i j h => add_left_cancel h, fun y => ⟨y - x, by
      simp [cycleColor]⟩⟩
  · exact ⟨fun i j h => by
      change x - i = x - j at h
      exact sub_right_inj.mp h, fun y => ⟨x - y, by simp [cycleColor]⟩⟩

private theorem cycle_fiber_card {n : ℕ} (f : Cycle n → Cycle n)
    (hf : Function.Bijective f) (k : Cycle n) :
    Fintype.card {i // f i = k} = 1 := by
  obtain ⟨i, hi⟩ := hf.surjective k
  let : Unique {i // f i = k} :=
    { default := ⟨i, hi⟩
      uniq := fun j => Subtype.ext (hf.injective (j.property.trans hi.symm)) }
  exact Fintype.card_unique

private theorem multiplicity_split {n : ℕ} (c : Coloring n)
    (hf : Function.Bijective (fun i : Cycle n => c (.inl i))) (k : Cycle n) :
    Multiplicity c k = 1 + Fintype.card {j : Fin 2 // c (.inr j) = k} := by
  unfold Multiplicity
  rw [Fintype.card_congr Equiv.subtypeSum, Fintype.card_sum, cycle_fiber_card _ hf]

private theorem leaf_fiber_card {n : ℕ} (g : Fin 2 → Cycle n) (k : Cycle n) :
    Fintype.card {j : Fin 2 // g j = k} =
      (if g 0 = k then 1 else 0) + (if g 1 = k then 1 else 0) := by
  rw [Fintype.card_subtype]
  have hu : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
  rw [hu]
  by_cases h0 : g 0 = k <;> by_cases h1 : g 1 = k <;> simp [Finset.filter_insert, Finset.filter_singleton, h0, h1]

private theorem candidate_profile {n : ℕ} (a b : Cycle n) (d s : Bool) (x : Cycle n) :
    Profile a b (candidateColor a b d s x) := by
  intro k
  rw [multiplicity_split _ (cycleColor_bijective d x), leaf_fiber_card]
  cases s <;> simp [candidateColor, leafColor, eq_comm, Nat.add_comm,
    Nat.add_left_comm]

private theorem leaves_of_profile {n : ℕ} {a b : Cycle n} (hab : a ≠ b)
    (c : Coloring n) (hc : Profile a b c)
    (hf : Function.Bijective (fun i : Cycle n => c (.inl i))) :
    ∃ s : Bool, ∀ j, c (.inr j) = leafColor a b s j := by
  have ha := hc a
  have hb := hc b
  rw [multiplicity_split c hf, leaf_fiber_card] at ha hb
  simp only [hab, Ne.symm hab, ite_false, ite_true, Nat.add_zero, eq_self] at ha hb
  by_cases h0 : c (.inr 0) = a
  · have h1 : c (.inr 1) = b := by
      have h0b : c (.inr 0) ≠ b := fun h => hab (h0.symm.trans h)
      simp [h0b] at hb
      split at hb <;> simp_all
    refine ⟨false, fun j => ?_⟩
    fin_cases j <;> simp [leafColor, h0, h1]
  · have h1 : c (.inr 1) = a := by
      simp [h0] at ha
      split at ha <;> simp_all
    have h0b : c (.inr 0) = b := by
      have h1b : c (.inr 1) ≠ b := fun h => hab (h1.symm.trans h)
      simp [h1b] at hb
      split at hb <;> simp_all
    refine ⟨true, fun j => ?_⟩
    fin_cases j <;> simp [leafColor, h0b, h1]

/-- The forbidden pairs are parameterized by direction, leaf assignment and
cycle color at vertex 0, subject to the two leaf inequalities. -/
def Admissible {n : ℕ} (a b : Cycle n) (p : Bool × Bool × Cycle n) : Prop :=
  cycleColor p.1 p.2.2 0 ≠ leafColor a b p.2.1 0 ∧
  cycleColor p.1 p.2.2 1 ≠ leafColor a b p.2.1 1

private theorem candidate_proper {n : ℕ} (a b : Cycle n) (p : Bool × Bool × Cycle n)
    (hp : Admissible a b p) : Proper (candidateColor a b p.1 p.2.1 p.2.2) := by
  intro e
  cases e with
  | inl i =>
      change cycleColor p.1 p.2.2 i ≠ cycleColor p.1 p.2.2 (i + 1)
      intro h
      have h' := (cycleColor_bijective p.1 p.2.2).injective h
      have h'' : (1 : Cycle n) = 0 := by
        calc
          1 = (i + 1) - i := by abel
          _ = 0 := by rw [← h', sub_self]
      exact one_ne_zero h''
  | inr j =>
      fin_cases j
      · exact hp.1
      · exact hp.2

private def candidateOrientation {n : ℕ} (a b : Cycle n) (p : Bool × Bool × Cycle n) :
    Orientation n
  | .inl _ => p.1
  | .inr j => decide (leafColor a b p.2.1 j < cycleColor p.1 p.2.2 (attach j))

private theorem candidate_order {n : ℕ} (a b : Cycle n) (p : Bool × Bool × Cycle n) :
    ∀ i, orderColor p.1 (candidateColor a b p.1 p.2.1 p.2.2) i =
      (if p.1 then p.2.2.rev else p.2.2) + i := by
  intro i
  rcases p with ⟨d, s, x⟩
  cases d <;> simp [orderColor, candidateColor, cycleColor, Fin.rev_sub]

private theorem candidate_one_ascent {n : ℕ} (a b : Cycle n)
    (p : Bool × Bool × Cycle n) :
    OneAscent (candidateColor a b p.1 p.2.1 p.2.2) (candidateOrientation a b p) := by
  let t := if p.1 then p.2.2.rev else p.2.2
  have hd : ∀ i : Cycle n, candidateOrientation a b p (.inl i) = p.1 := fun _ => rfl
  have hcycle (i : Cycle n) :
      Asc (candidateColor a b p.1 p.2.1 p.2.2) (candidateOrientation a b p) (.inl i) ↔
        t + i = Fin.last (n + 3) := by
    rw [← descent_iff_asc _ _ _ hd, candidate_order, candidate_order]
    change t + (i + 1) < t + i ↔ _
    rw [← add_assoc]
    have he : ∀ z : Cycle n, z + 1 < z ↔ z = Fin.last (n + 3) := by
      intro z
      rw [← finRotate_apply]
      by_cases hz : z = Fin.last (n + 3)
      · subst z
        rw [finRotate_last]
        constructor
        · intro _; rfl
        · intro _; change 0 < n + 3; omega
      · exact iff_of_false (not_lt_of_ge (lt_finRotate_iff_ne_last z |>.2 hz).le) hz
    exact he _
  have hleaf (j : Fin 2) :
      ¬ Asc (candidateColor a b p.1 p.2.1 p.2.2) (candidateOrientation a b p) (.inr j) := by
    unfold Asc
    change ¬ (if decide (leafColor a b p.2.1 j < cycleColor p.1 p.2.2 (attach j))
      then cycleColor p.1 p.2.2 (attach j) < leafColor a b p.2.1 j
      else leafColor a b p.2.1 j < cycleColor p.1 p.2.2 (attach j))
    by_cases h : leafColor a b p.2.1 j < cycleColor p.1 p.2.2 (attach j)
    · simp [h, not_lt_of_ge h.le]
    · simp [h]
  refine ⟨.inl (Fin.last (n + 3) - t), (hcycle _).2 (by simp), ?_⟩
  intro e he
  cases e with
  | inl i =>
    have h := (hcycle i).1 he
    exact congrArg Sum.inl (by
      calc
        i = (t + i) - t := by abel
        _ = _ := by rw [h])
  | inr j => exact False.elim (hleaf j he)

private def forbiddenMap {n : ℕ} (a b : Cycle n)
    (p : {p // Admissible a b p}) : Forbidden n a b :=
  ⟨⟨(candidateColor a b p.val.1 p.val.2.1 p.val.2.2, candidateOrientation a b p.val),
    ⟨candidate_proper a b p.val p.property, candidate_profile a b _ _ _⟩,
    candidate_one_ascent a b p.val⟩, ⟨p.val.1, fun _ => rfl⟩⟩

private theorem forbiddenMap_bijective {n : ℕ} {a b : Cycle n} (hab : a ≠ b) :
    Function.Bijective (forbiddenMap a b) := by
  constructor
  · intro p q h
    have hc := congrArg (fun v : Forbidden n a b => v.val.val.1) h
    have ho := congrArg (fun v : Forbidden n a b => v.val.val.2) h
    have hd : p.val.1 = q.val.1 := congrFun ho (.inl 0)
    have hx : p.val.2.2 = q.val.2.2 := by
      have h0 := congrFun hc (.inl 0)
      change cycleColor p.val.1 p.val.2.2 0 = cycleColor q.val.1 q.val.2.2 0 at h0
      simpa [cycleColor] using h0
    have hs : p.val.2.1 = q.val.2.1 := by
      have h0 := congrFun hc (.inr 0)
      change leafColor a b p.val.2.1 0 = leafColor a b q.val.2.1 0 at h0
      rcases p with ⟨⟨d,s,x⟩,hp⟩
      rcases q with ⟨⟨d',s',x'⟩,hq⟩
      cases s <;> cases s' <;> simp_all [leafColor]
    exact Subtype.ext (Prod.ext hd (Prod.ext hs hx))
  · intro z
    obtain ⟨d,t,hd,ht,hl⟩ := forbidden_rotation z
    let c := z.val.val.1
    let o := z.val.val.2
    let x := c (.inl 0)
    have hc (i : Cycle n) : c (.inl i) = cycleColor d x i := by
      have h0 := ht 0
      have hi := ht i
      cases d
      · simp only [orderColor, Bool.false_eq_true, ite_false, Fin.add_zero] at h0 hi
        exact hi.trans (by simpa [cycleColor, x] using h0.symm)
      · simp only [orderColor, ite_true, eq_self, Fin.add_zero] at h0 hi
        have h := congrArg Fin.rev hi
        simpa [cycleColor, x, ← h0, Fin.rev_add] using h
    have hf : Function.Bijective (fun i : Cycle n => c (.inl i)) := by
      rw [show (fun i : Cycle n => c (.inl i)) = cycleColor d x from funext hc]
      exact cycleColor_bijective d x
    obtain ⟨s,hs⟩ := leaves_of_profile hab c z.val.property.1.2 hf
    let p : Bool × Bool × Cycle n := (d,s,x)
    have hcol : candidateColor a b d s x = c := by
      funext v
      cases v with
      | inl i => exact (hc i).symm
      | inr j => exact (hs j).symm
    have hp : Admissible a b p := by
      have hproper : Proper c := z.val.property.1.1
      rw [← hcol] at hproper
      exact ⟨hproper (.inr 0), hproper (.inr 1)⟩
    refine ⟨⟨p,hp⟩, Subtype.ext (Subtype.ext (Prod.ext hcol ?_))⟩
    funext e
    cases e with
    | inl i => exact (hd i).symm
    | inr j =>
      have hn := z.val.property.1.1 (.inr j)
      have hdesc := hl j
      change ¬ Asc c o (.inr j) at hdesc
      unfold Asc at hdesc
      change ¬ (if o (.inr j) then c (.inl (attach j)) < c (.inr j)
        else c (.inr j) < c (.inl (attach j))) at hdesc
      change c (.inl (attach j)) ≠ c (.inr j) at hn
      change decide (leafColor a b s j < cycleColor d x (attach j)) = o (.inr j)
      rw [← hs j, ← hc (attach j)]
      cases h : o (.inr j)
      · simpa [h] using hdesc
      · simp only [h, ite_true, not_lt, eq_self] at hdesc
        exact decide_eq_true (lt_of_le_of_ne hdesc hn.symm)

private theorem forbidden_card_equiv {n : ℕ} {a b : Cycle n} (hab : a ≠ b) :
    Fintype.card (Forbidden n a b) = Fintype.card {p // Admissible a b p} :=
  (Fintype.card_congr (Equiv.ofBijective _ (forbiddenMap_bijective hab))).symm

private theorem card_avoid_two {n : ℕ} (a b : Cycle n) :
    Fintype.card {x : Cycle n // x ≠ a ∧ x ≠ b} =
      n + 4 - (if a = b then 1 else 2) := by
  have h : (Finset.univ.filter (fun x : Cycle n => x ≠ a ∧ x ≠ b)) =
      (Finset.univ.erase a).erase b := by
    ext x
    simp [and_comm]
  rw [Fintype.card_subtype, h]
  by_cases hab : a = b
  · subst b
    simp [Finset.card_erase_of_mem]
  · have hb : b ∈ (Finset.univ : Finset (Cycle n)).erase a := by simp [Ne.symm hab]
    rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem (Finset.mem_univ a)]
    simp [hab]

private theorem admissible_fiber {n : ℕ} (a b : Cycle n) (d s : Bool) :
    Fintype.card {x : Cycle n // Admissible a b (d,s,x)} =
      n + 4 - (if leafColor a b s 0 =
        (if d then leafColor a b s 1 + 1 else leafColor a b s 1 - 1)
        then 1 else 2) := by
  rw [← card_avoid_two]
  apply Fintype.card_congr
  refine Equiv.subtypeEquiv (Equiv.refl _) (fun x => ?_)
  change ((cycleColor d x 0 ≠ leafColor a b s 0) ∧
    (cycleColor d x 1 ≠ leafColor a b s 1)) ↔ _
  cases d
  · simp only [cycleColor, Bool.false_eq_true, ite_false, add_zero]
    exact and_congr_right (fun _ => not_congr (eq_sub_iff_add_eq.symm))
  · simp [cycleColor, sub_eq_iff_eq_add]

private theorem sum_bool (f : Bool → ℕ) : (∑ b, f b) = f false + f true := by
  have hu : (Finset.univ : Finset Bool) = {false,true} := by decide
  rw [hu]
  simp

private theorem admissible_card {n : ℕ} (a b : Cycle n) :
    Fintype.card {p // Admissible a b p} =
      ∑ d : Bool, ∑ s : Bool, (n + 4 - (if leafColor a b s 0 =
          (if d then leafColor a b s 1 + 1 else leafColor a b s 1 - 1)
          then 1 else 2)) := by
  rw [Fintype.card_congr (Equiv.subtypeProdEquivSigmaSubtype
    (fun d p => Admissible a b (d,p))), Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro d _
  rw [Fintype.card_congr (Equiv.subtypeProdEquivSigmaSubtype
    (fun s x => Admissible a b (d,s,x))), Fintype.card_sigma]
  apply Finset.sum_congr rfl
  intro s _
  exact admissible_fiber a b d s

abbrev lastColor (n : ℕ) : Cycle n := Fin.last (n + 3)

private theorem forbidden_card_nonconsecutive (n : ℕ) :
    Fintype.card (Forbidden n 1 (lastColor n)) = 4 * (n + 4) - 8 := by
  have ha : (1 : Cycle n) ≠ lastColor n := by
    intro h
    have h' := congrArg Fin.val h
    simp at h'
  rw [forbidden_card_equiv ha, admissible_card, sum_bool]
  rw [sum_bool, sum_bool]
  have h1 : (1 : Cycle n) ≠ lastColor n - 1 := by
    intro h
    have h' : (1 : Cycle n) + 1 = lastColor n := (eq_sub_iff_add_eq).mp h
    have h'' := congrArg Fin.val h'
    simp [Fin.val_add, Nat.mod_eq_of_lt (show 2 < n + 4 by omega)] at h''
  have h2 : (lastColor n : Cycle n) ≠ 1 - 1 := by simp
  have h3 : (1 : Cycle n) ≠ lastColor n + 1 := by simp
  have h4 : (lastColor n : Cycle n) ≠ 1 + 1 := by
    intro h
    exact h1 ((eq_sub_iff_add_eq).2 h.symm)
  change (n + 4 - (if (1 : Cycle n) = lastColor n - 1 then 1 else 2)) +
    (n + 4 - (if lastColor n = (1 : Cycle n) - 1 then 1 else 2)) +
    ((n + 4 - (if (1 : Cycle n) = lastColor n + 1 then 1 else 2)) +
    (n + 4 - (if lastColor n = (1 : Cycle n) + 1 then 1 else 2))) = _
  simp only [h1,h2,h3,h4,ite_false]
  omega

private theorem forbidden_card_consecutive (n : ℕ) :
    Fintype.card (Forbidden n 0 (lastColor n)) = 4 * (n + 4) - 6 := by
  have ha : (0 : Cycle n) ≠ lastColor n := by
    intro h
    have h' := congrArg Fin.val h
    simp at h'
  rw [forbidden_card_equiv ha, admissible_card, sum_bool]
  rw [sum_bool, sum_bool]
  have h1 : (0 : Cycle n) ≠ lastColor n - 1 := by
    intro h
    have h' : (0 : Cycle n) + 1 = lastColor n := (eq_sub_iff_add_eq).mp h
    have h'' := congrArg Fin.val h'
    simp at h''
  have h2 : (lastColor n : Cycle n) = 0 - 1 := by
    apply (eq_sub_iff_add_eq).2
    simp
  have h3 : (0 : Cycle n) = lastColor n + 1 := by simp
  have h4 : (lastColor n : Cycle n) ≠ 0 + 1 := by
    intro h
    exact h1 ((eq_sub_iff_add_eq).2 h.symm)
  change (n + 4 - (if (0 : Cycle n) = lastColor n - 1 then 1 else 2)) +
    (n + 4 - (if lastColor n = (0 : Cycle n) - 1 then 1 else 2)) +
    ((n + 4 - (if (0 : Cycle n) = lastColor n + 1 then 1 else 2)) +
    (n + 4 - (if lastColor n = (0 : Cycle n) + 1 then 1 else 2))) = _
  rw [ite_eq_right h1, ite_eq_left h2, ite_eq_left h3, ite_eq_right h4]
  omega

theorem uniform_kernel_difference (n : ℕ) :
    coeff n 1 (lastColor n) = coeff n 0 (lastColor n) + 2 := by
  let σ : Cycle n ≃ Cycle n := Equiv.swap 1 0
  have hs : σ 1 = 0 := Equiv.swap_apply_left _ _
  have hb : σ (lastColor n) = lastColor n := by
    apply Equiv.swap_apply_of_ne_of_ne <;> intro h <;>
      have hh := congrArg Fin.val h <;> simp at hh
  have he := all_card_perm n 1 (lastColor n) σ
  rw [hs,hb] at he
  have hle := Fintype.card_subtype_le (fun p : All n 0 (lastColor n) => Cyclic p.val.2)
  rw [forbidden_card_consecutive] at hle
  rw [coeff_eq_sub, coeff_eq_sub, forbidden_card_nonconsecutive, forbidden_card_consecutive, he]
  omega

end
end ColmenarejoKlein
