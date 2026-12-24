/- GID: D5/S3/Combinatorics/Graph/CutVertexChains/AttachmentCounts
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Rooted attachments and marked connected-set bounds. -/

import D5.S3.Combinatorics.Graph.CutVertexChains.ReplacementArithmetic
import D5.S3.Combinatorics.Graph.MarkedConnected.Conjecture51
import D5.S3.Combinatorics.Graph.UnicyclicMinimization.AttachmentCoordinates
import D5.S3.Combinatorics.Graph.UnicyclicMinimization.GluingCounts
import D5.S3.Combinatorics.Graph.UnicyclicMinimization.PathConcentration
import Mathlib.Basic.Finite.Sum
import Mathlib.SetTheory.Cardinal.NatCard

/-! # Rooted attachments and marked connected-set bounds -/

namespace D5.S3.Combinatorics.Graph.CutVertexChains

open UnicyclicMinimization

namespace Implementation

/-- The paper's two-mark lower bound for a block of order `n + 1`. -/
def twoMarkBound (n : ℕ) : ℕ := 1 + n * n / 4

theorem le_twoMarkBound (n : ℕ) : n ≤ twoMarkBound n := by
  obtain _ | _ | n := n
  · decide
  · decide
  · have h : (n + 1) * 4 ≤ (n + 2) * (n + 2) := by nlinarith
    have hdiv := (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr h
    change n + 2 ≤ twoMarkBound (n + 2)
    unfold twoMarkBound
    omega

structure HasArmCounts {V : Type*} (G : SimpleGraph V) (r : V) (l p : ℕ) : Prop where
  rooted : (rootedCount G r : ℚ) = armRooted l p
  avoiding : (connectedSetsCard G (fun S => r ∉ S) : ℚ) = armAvoiding l p

/-- At a cut with two attached pieces, the second piece is either a branch
or a gadget already at the cut. The remainder of the graph is shared. -/
theorem cut_replacement_count
    {W A B C Y X X' : Type*} [Finite Y] [Finite X] [Finite X']
    (outside : SimpleGraph W) (first : SimpleGraph A) (second : SimpleGraph B)
    (replacement : SimpleGraph C)
    (inner : OnePoint W A Y) (old : OnePoint Y B X) (new : OnePoint W C X')
    (hOld : old.a = inner.left inner.a) (hNew : new.a = inner.a)
    {u v p q : ℕ} (hu : 1 ≤ u) (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hfirst : HasArmCounts first inner.b u p) (hsecond : HasArmCounts second old.b v q)
    (hreplacement : HasArmCounts replacement new.b (u + v) (p + q))
    (hR : 3 ≤ (rootedCount outside inner.a : ℚ))
    (hRp : triangular (p : ℚ) ≤ (rootedCount outside inner.a : ℚ) - 1)
    (hRq : v ≠ 0 → triangular (q : ℚ) ≤ (rootedCount outside inner.a : ℚ) - 1) :
    connectedSetCount (new.graph outside replacement) <
      connectedSetCount (old.graph (inner.graph outside first) second) := by
  let R : ℚ := rootedCount outside inner.a
  have hwithRoot := inner.rootedCount_root outside first
  have hwithoutRoot :
      connectedSetsCard (inner.graph outside first) (fun S => old.a ∉ S) =
        connectedSetsCard outside (fun S => inner.a ∉ S) +
          connectedSetsCard first (fun S => inner.b ∉ S) := by
    have hsplit := connectedSetsCard_partition (inner.graph outside first) (fun _ => True)
      (fun S => inner.left inner.a ∈ S)
    rw [← connectedSetCount_eq, inner.connectedSetCount_graph outside first] at hsplit
    have h₁ : connectedSetsCard (inner.graph outside first)
        (fun S => True ∧ inner.left inner.a ∈ S) =
          rootedCount (inner.graph outside first) (inner.left inner.a) :=
      connectedSetsCard_congr (fun _ => by simp)
    have h₂ : connectedSetsCard (inner.graph outside first)
        (fun S => True ∧ inner.left inner.a ∉ S) =
          connectedSetsCard (inner.graph outside first) (fun S => old.a ∉ S) :=
      connectedSetsCard_congr (fun _ => by rw [hOld, true_and])
    rw [h₁, h₂, hwithRoot] at hsplit
    omega
  have hOldCount := old.connectedSetCount_graph (inner.graph outside first) second
  rw [hwithoutRoot, hOld, hwithRoot] at hOldCount
  rw [hOldCount, new.connectedSetCount_graph outside replacement, hNew]
  apply (Nat.cast_lt (α := ℚ)).mp
  push_cast
  rw [hfirst.rooted, hfirst.avoiding, hsecond.rooted, hsecond.avoiding,
    hreplacement.rooted, hreplacement.avoiding]
  change R * armRooted (u + v) (p + q) + _ + armAvoiding (u + v) (p + q) <
    R * armRooted u p * armRooted v q + (_ + armAvoiding u p) + armAvoiding v q
  by_cases hv : v = 0
  · subst v
    simp only [Nat.add_zero]
    have h := move_internal_gadget hu hp hq hR hRp
    linarith only [h]
  · have h := merge_branches hu (by omega : 1 ≤ v) hp hq hR hRp (hRq hv)
    linarith only [h]

/-- A one-point block replacement strictly decreases the total once the old
block's marked-set expansion supplies the lower bound. -/
private theorem block_replacement_count
    {W B C X X' : Type*} [Finite X] [Finite X']
    (outside : SimpleGraph W) (blockWithArms : SimpleGraph B) (replacement : SimpleGraph C)
    (old : OnePoint W B X) (new : OnePoint W C X') (hRoot : new.a = old.a)
    (arms : List Arm) {t : ℕ} (hm : 1 ≤ arms.length) (hmt : 2 ≤ arms.length + t)
    (hR : 2 ≤ (rootedCount outside old.a : ℚ))
    (hchild : ∀ a ∈ arms, 1 ≤ a.2 ∧
      triangular (a.2 : ℚ) ≤ (rootedCount outside old.a : ℚ) - 1)
    (hcounts : HasArmCounts replacement new.b
      (arms.length + (arms.map Prod.fst).sum) (t + totalMass arms))
    (hbound : blockLower arms.length t (rootedCount outside old.a)
        (twoMarkBound (arms.length + t)) arms ≤
      (rootedCount outside old.a : ℚ) * (rootedCount blockWithArms old.b : ℚ) +
        (connectedSetsCard blockWithArms (fun S => old.b ∉ S) : ℚ)) :
    connectedSetCount (new.graph outside replacement) <
      connectedSetCount (old.graph outside blockWithArms) := by
  have hQ : (arms.length : ℚ) + t ≤ (twoMarkBound (arms.length + t) : ℚ) := by
    exact_mod_cast le_twoMarkBound (arms.length + t)
  have h := (block_comparison arms hm hmt hQ hR hchild).trans_le hbound
  have hlens : ((arms.map Prod.fst).sum : ℚ) = total armLength arms := by
    clear h hbound hcounts hR hchild hm hmt hQ
    induction arms with
    | nil => rfl
    | cons a rest ih =>
      simpa only [List.map_cons, List.sum_cons, Nat.cast_add, total, armLength] using
        congrArg ((a.1 : ℚ) + ·) ih
  simp only [blockReplacement] at h
  rw [new.connectedSetCount_graph outside replacement,
    old.connectedSetCount_graph outside blockWithArms, hRoot]
  apply (Nat.cast_lt (α := ℚ)).mp
  push_cast
  rw [hcounts.rooted, hcounts.avoiding]
  simp only [armRooted, armAvoiding, Nat.cast_add, hlens, totalMass_cast]
  linarith only [h]

open Finset SimpleGraph

theorem connectedSetCount_split {V : Type*} [Finite V] (G : SimpleGraph V) (r : V) :
    connectedSetCount G = rootedCount G r + connectedSetsCard G (fun S => r ∉ S) := by
  rw [connectedSetCount_eq, connectedSetsCard_partition _ _ (fun S => r ∈ S)]
  congr 1 <;> apply connectedSetsCard_congr <;> simp

private theorem rootedCount_eq_score {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (r : V) : rootedCount G r = Score.rooted G 1 r := by
  unfold Score.rooted
  simp only [Pi.one_apply, Finset.prod_const_one, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
  apply Nat.card_congr
  exact (Equiv.subtypeEquiv Fintype.finsetEquivSet (fun S => by
    change S ∈ (Score.supports G).filter (fun S => r ∈ S) ↔
      (G.induce (S : Set V)).Connected ∧ r ∈ (S : Set V)
    simp [Finset.mem_filter])).symm

private theorem layerWeights_one {V : Type*} (l : ℕ) :
    Score.layerWeights (1 : V → ℕ) l = 1 := by
  induction l with
  | zero => rfl
  | succ l ih =>
    change Score.extend (Score.layerWeights _ l) 1 = _
    rw [ih]
    funext a
    cases a <;> rfl

/-- Extending a rooted gadget at its root puts the new root at the outer end of
the path. This also covers the zero-length arm at a block mark. -/
theorem extendPath_hasArmCounts {V : Type*} [Finite V]
    {G : SimpleGraph V} {r : V} {p : ℕ} (hG : HasArmCounts G r 0 p) (l : ℕ) :
    HasArmCounts (Score.extendPath G r l) (Score.tip r l) l p := by
  classical
  let := Fintype.ofFinite V
  have hrooted :
      rootedCount (Score.extendPath G r l) (Score.tip r l) = rootedCount G r + l := by
    rw [rootedCount_eq_score, rootedCount_eq_score G r,
      ← layerWeights_one (V := V) l, Score.rooted_extendPath]
  have hcount : connectedSetCount (Score.extendPath G r l) =
      connectedSetCount G + l * (1 + rootedCount G r) + l.choose 2 := by
    rw [← Score.weighted_one, ← layerWeights_one (V := V) l, Score.weighted_extendPath,
      Score.weighted_one, ← rootedCount_eq_score, Finset.sum_range_id, ← Nat.choose_two_right]
  have hgRoot := hG.rooted
  have hgAvoid := hG.avoiding
  have hrootCast := congrArg (fun n : ℕ => (n : ℚ)) hrooted
  rw [Nat.cast_add, hgRoot] at hrootCast
  have hchoose : (l.choose 2 : ℚ) = triangular (l : ℚ) - l := by
    rw [Nat.cast_choose_two]
    unfold triangular
    ring
  refine ⟨?_, ?_⟩
  · rw [hrootCast]
    simp only [armRooted, Nat.cast_zero]
    ring
  · rw [connectedSetCount_split G r,
      connectedSetCount_split (Score.extendPath G r l) (Score.tip r l)] at hcount
    have hcountCast := congrArg (fun n : ℕ => (n : ℚ)) hcount
    push_cast at hcountCast
    rw [hrootCast, hgRoot, hgAvoid, hchoose] at hcountCast
    simp only [armRooted, armAvoiding, Nat.cast_zero] at hcountCast ⊢
    rw [show triangular (0 : ℚ) = 0 by norm_num [triangular]] at hcountCast
    linarith only [hcountCast]

private theorem card_pos_of_connectedSet {V : Type*} [Finite V] {G : SimpleGraph V}
    {P : Set V → Prop} {S : Set V} (hc : (G.induce S).Connected) (hP : P S) :
    0 < connectedSetsCard G P := by
  have : Nonempty (ConnectedSets G P) := ⟨⟨S, hc, hP⟩⟩
  exact Nat.card_pos

/-- A connected outside piece carrying a leaf gadget at a different seam
has at least the gadget's rooted count plus the singleton at the interface. -/
theorem outside_rooted_lower_bound {V A X : Type*}
    [Finite V] [Finite X] (p : OnePoint V A X)
    {core : SimpleGraph V} (gadget : SimpleGraph A) (hcore : core.Connected)
    {r : V} (hr : r ≠ p.a) :
    rootedCount gadget p.b + 1 ≤ rootedCount (p.graph core gadget) (p.left r) := by
  rw [p.rootedCount_left core gadget]
  obtain ⟨path, _⟩ := hcore.exists_isPath r p.a
  have hboth : 1 ≤ connectedSetsCard core (fun S => r ∈ S ∧ p.a ∈ S) :=
    card_pos_of_connectedSet path.connected_induce_support
      ⟨path.start_mem_support, path.end_mem_support⟩
  have hsingle : (core.induce ({r} : Set V)).Connected := by
    apply (connected_iff_exists_forall_reachable (G := _)).mpr
    refine ⟨⟨r, rfl⟩, fun ⟨v, hv⟩ => ?_⟩
    obtain rfl : v = r := hv
    exact Reachable.rfl
  have hone : 1 ≤ connectedSetsCard core (fun S => r ∈ S ∧ p.a ∉ S) :=
    card_pos_of_connectedSet hsingle (by simp [Ne.symm hr])
  simpa only [one_mul] using
    Nat.add_le_add (Nat.mul_le_mul_right (rootedCount gadget p.b) hboth) hone

private def expandMarks {V : Type*} (f : List V → ℚ) : List (V × Arm) → ℚ
  | [] => f []
  | (v, a) :: rest =>
    expandMarks f rest + armExcess a * expandMarks (fun S => f (v :: S)) rest

noncomputable def withMarks {V : Type*} (G : SimpleGraph V)
    (P : Set V → Prop) (marks : List V) : ℚ :=
  connectedSetsCard G (fun S => P S ∧ ∀ v ∈ marks, v ∈ S)

private theorem expandMarks_add {V : Type*} (f g : List V → ℚ) (b : ℚ)
    (arms : List (V × Arm)) :
    expandMarks (fun S => f S + b * g S) arms =
      expandMarks f arms + b * expandMarks g arms := by
  induction arms generalizing f g with
  | nil => rfl
  | cons a rest ih =>
    obtain ⟨v, a⟩ := a
    simp only [expandMarks, ih]
    ring

private theorem expandMarks_congr {V : Type*} {f g : List V → ℚ}
    (arms : List (V × Arm)) (h : ∀ marks, f marks = g marks) :
    expandMarks f arms = expandMarks g arms :=
  congrArg (fun f => expandMarks f arms) (funext h)

private theorem expandMarks_mono {V : Type*} {f g : List V → ℚ}
    (arms : List (V × Arm)) (h : ∀ marks, marks.Sublist (arms.map Prod.fst) → f marks ≤ g marks) :
    expandMarks f arms ≤ expandMarks g arms := by
  induction arms generalizing f g with
  | nil => exact h [] List.Sublist.slnil
  | cons a rest ih =>
    obtain ⟨v, a⟩ := a
    have ha : 0 ≤ armExcess a :=
      (Nat.cast_nonneg a.2).trans ((mass_le_triangular a.2).trans
        (le_add_of_nonneg_right (Nat.cast_nonneg a.1)))
    exact add_le_add (ih fun marks hm => h marks (hm.cons v))
      (mul_le_mul_of_nonneg_left (ih fun marks hm => h (v :: marks) (hm.cons_cons v)) ha)

universe u

/-- A finite sequence of one-point attachments, at images of vertices of the
same original block. Entries record the original mark and the arm parameters. -/
inductive ArmAttachments {V : Type u} (G : SimpleGraph V) :
    {X : Type u} → SimpleGraph X → (V ↪ X) → List (V × Arm) → Prop
  | base : ArmAttachments G G (Function.Embedding.refl V) []
  | add {X A Y : Type u} [Finite X] [Finite A] [Finite Y]
      {H : SimpleGraph X} {K : SimpleGraph A} {i : V ↪ X} {rest : List (V × Arm)}
      (previous : ArmAttachments G H i rest)
      (p : OnePoint X A Y) {v : V} {a : Arm} (hr : p.a = i v)
      (counts : HasArmCounts K p.b a.1 a.2) :
      ArmAttachments G (p.graph H K) (i.trans p.left) ((v, a) :: rest)

private theorem arm_rooted_excess (a : Arm) : armRooted a.1 a.2 = 1 + armExcess a := by
  unfold armRooted armExcess armTriangle armMass armLength
  ring

private theorem ArmAttachments.counts {V X : Type u} [Finite V]
    {G : SimpleGraph V} {H : SimpleGraph X} {i : V ↪ X} {arms : List (V × Arm)}
    (h : ArmAttachments G H i arms) :
    (∀ P : Set V → Prop, (∀ S, P S → S.Nonempty) →
      (connectedSetsCard H (fun S => P (i ⁻¹' S)) : ℚ) = expandMarks (withMarks G P) arms) ∧
    (connectedSetCount H : ℚ) = total (fun a => armAvoiding a.1 a.2) (arms.map Prod.snd) +
      expandMarks (withMarks G Set.Nonempty) arms := by
  induction h with
  | base =>
    constructor
    · intro P _
      simp only [expandMarks, withMarks]
      congr 1
      apply connectedSetsCard_congr
      intro S
      change P S ↔ _
      simp
    · simp only [List.map_nil, total, zero_add, expandMarks, withMarks, connectedSetCount_eq]
      congr 1
      apply Nat.card_congr
      apply Equiv.subtypeEquiv (Equiv.refl _)
      intro S
      change ((G.induce S).Connected ∧ True) ↔
        ((G.induce S).Connected ∧ S.Nonempty ∧ (∀ v ∈ ([] : List V), v ∈ S))
      exact ⟨fun h => ⟨h.1, Set.nonempty_coe_sort.mp h.1.nonempty, by simp⟩,
        fun h => ⟨h.1, trivial⟩⟩
  | @add X A Y _ _ _ H K i rest previous p v a hr ha ih =>
    have hroot : (rootedCount K p.b : ℚ) = 1 + armExcess a :=
      ha.rooted.trans (arm_rooted_excess a)
    have unify (P : Set V → Prop) :
        withMarks G (fun S => P S ∧ v ∈ S) =
          fun marks => withMarks G P (v :: marks) := by
      funext marks
      unfold withMarks
      congr 1
      apply connectedSetsCard_congr
      intro S
      simp [List.mem_cons, or_imp, forall_and, and_assoc]
    have hmarked (P : Set V → Prop) (hP : ∀ S, P S → S.Nonempty) :
        (connectedSetsCard (p.graph H K) (fun S => P ((i.trans p.left) ⁻¹' S)) : ℚ) =
          expandMarks (withMarks G P) ((v, a) :: rest) := by
      have glue := p.card_with_left H K (fun S => P (i ⁻¹' S)) (by
        rintro S hS
        obtain ⟨z, hz⟩ := hP _ hS
        exact ⟨i z, hz⟩)
      have split := connectedSetsCard_partition H (fun S => P (i ⁻¹' S)) (fun S => p.a ∈ S)
      have first :
          connectedSetsCard H (fun S => P (i ⁻¹' S) ∧ p.a ∈ S) =
            connectedSetsCard H (fun S => P (i ⁻¹' S) ∧ v ∈ i ⁻¹' S) := by
        apply connectedSetsCard_congr
        simp [hr]
      rw [first] at glue split
      have hg := congrArg (fun n : ℕ => (n : ℚ)) glue
      have hs := congrArg (fun n : ℕ => (n : ℚ)) split
      push_cast at hg hs
      rw [hroot] at hg
      rw [ih.1 (fun S => P S ∧ v ∈ S) (fun S h => hP S h.1), unify] at hg hs
      rw [ih.1 P hP] at hs
      change (connectedSetsCard (p.graph H K) (fun S => P (i ⁻¹' (p.left ⁻¹' S))) : ℚ) = _
      simp only [expandMarks]
      linarith only [hg, hs]
    refine ⟨hmarked, ?_⟩
    have hR := rootedCount_pos K p.b
    have hcnt := p.connectedSetCount_attach H K
    have hc := congrArg (fun n : ℕ => (n : ℚ)) hcnt
    push_cast [Nat.cast_sub (show 1 ≤ rootedCount K p.b from hR)] at hc
    have hone : rootedCount H p.a =
        connectedSetsCard H (fun S => (i ⁻¹' S).Nonempty ∧ v ∈ i ⁻¹' S) := by
      unfold rootedCount
      apply connectedSetsCard_congr
      intro S
      rw [hr]
      constructor
      · intro hv
        exact ⟨⟨v, hv⟩, hv⟩
      · exact And.right
    rw [ih.2, hone, ih.1 (fun S => S.Nonempty ∧ v ∈ S) (fun _ h => h.1), unify,
      ha.avoiding, hroot] at hc
    simp only [List.map_cons, total, expandMarks]
    linarith only [hc]

private def coefficient (A₀ A₁ A₂ R : ℚ) : ℕ → ℚ
  | 0 => A₀
  | 1 => A₁
  | 2 => A₂
  | _ + 3 => R

private theorem expandMarks_coefficient {V : Type*} (arms : List (V × Arm)) (A₀ A₁ A₂ R : ℚ) :
    expandMarks (fun marks => coefficient A₀ A₁ A₂ R marks.length) arms =
      let params := arms.map Prod.snd
      A₀ + A₁ * total armExcess params + A₂ * pairs armExcess params +
        R * higher armExcess params := by
  induction arms generalizing A₀ A₁ A₂ with
  | nil => simp [expandMarks, total, pairs, higher, subsets, coefficient]
  | cons a rest ih =>
    obtain ⟨v, a⟩ := a
    have hd : (fun marks : List V => coefficient A₀ A₁ A₂ R (v :: marks).length) =
        fun marks => coefficient A₁ A₂ R R marks.length := by
      funext marks
      change coefficient A₀ A₁ A₂ R (marks.length + 1) = _
      obtain _ | _ | _ | n := marks.length <;> rfl
    simp only [expandMarks, hd, ih, List.map_cons, total, pairs, higher, subsets]
    ring

private theorem withMarks_nonempty {V : Type*} (G : SimpleGraph V) (r : V) (marks : List V) :
    withMarks G (fun S => r ∈ S) marks = withMarks G Set.Nonempty (r :: marks) := by
  unfold withMarks
  congr 1
  apply connectedSetsCard_congr
  intro S
  constructor
  · rintro ⟨hr, h⟩
    exact ⟨⟨r, hr⟩, fun v hv => (List.mem_cons.mp hv).elim (fun he => he ▸ hr) (h v)⟩
  · rintro ⟨_, h⟩
    exact ⟨h r List.mem_cons_self, fun v hv => h v (List.mem_cons_of_mem r hv)⟩

/-- From the zero-, one-, and two-mark block bounds and connectedness of the
full block, the marked expansion supplies exactly the numerical lower bound
used by the replacement. -/
private theorem block_replacement_of_attachments
    {V B : Type u} {W C X X' : Type*} [Finite V] [Finite B] [Finite X] [Finite X']
    (core : SimpleGraph V) (outside : SimpleGraph W) (withArms : SimpleGraph B)
    (replacement : SimpleGraph C)
    (old : OnePoint W B X) (new : OnePoint W C X') (hRoot : new.a = old.a)
    (embed : V ↪ B) (r : V) (hor : old.b = embed r)
    (arms : List (V × Arm)) (hattach : ArmAttachments core withArms embed arms)
    (t : ℕ) (hm : 1 ≤ arms.length) (hmt : 2 ≤ arms.length + t)
    (hdistinct : (r :: arms.map Prod.fst).Nodup)
    (hconn : core.Connected)
    (hzero : 1 + 2 * triangular ((t : ℚ) + arms.length) ≤ withMarks core Set.Nonempty [])
    (hone : ∀ v, 1 + triangular ((t : ℚ) + arms.length) ≤ withMarks core Set.Nonempty [v])
    (htwo : ∀ v w, v ≠ w → (twoMarkBound (arms.length + t) : ℚ) ≤
      withMarks core Set.Nonempty [v, w])
    (hR : 2 ≤ (rootedCount outside old.a : ℚ))
    (hchild : ∀ a ∈ arms.map Prod.snd, 1 ≤ a.2 ∧
      triangular (a.2 : ℚ) ≤ (rootedCount outside old.a : ℚ) - 1)
    (hcounts : HasArmCounts replacement new.b
      (arms.length + ((arms.map Prod.snd).map Prod.fst).sum) (t + totalMass (arms.map Prod.snd))) :
    connectedSetCount (new.graph outside replacement) <
      connectedSetCount (old.graph outside withArms) := by
  let m := arms.length
  let R : ℚ := rootedCount outside old.a
  let Q : ℚ := twoMarkBound (m + t)
  let T := triangular ((t : ℚ) + m)
  have hR' : 0 ≤ R - 1 := by linarith only [hR]
  have hfull (marks : List V) : 1 ≤ withMarks core Set.Nonempty marks := by
    unfold withMarks
    exact_mod_cast (card_pos_of_connectedSet (core.induceUnivIso.connected_iff.mpr hconn)
      (by
        obtain ⟨v⟩ := hconn.nonempty
        exact ⟨⟨v, Set.mem_univ v⟩, fun _ _ => Set.mem_univ _⟩) :
      1 ≤ connectedSetsCard core (fun S => S.Nonempty ∧ ∀ v ∈ marks, v ∈ S))
  have hweight : expandMarks (fun marks => coefficient (R + (R + 1) * T)
      (1 + T + (R - 1) * Q) (Q + R - 1) R marks.length) arms ≤
      expandMarks (fun marks => withMarks core Set.Nonempty marks +
        (R - 1) * withMarks core Set.Nonempty (r :: marks)) arms := by
    apply expandMarks_mono
    intro marks hsub
    have hnodup := (hsub.cons_cons r).nodup hdistinct
    cases marks with
    | nil =>
      have h := mul_le_mul_of_nonneg_left (hone r) hR'
      simp only [List.length_nil, coefficient]
      linarith only [hzero, h]
    | cons v marks =>
      cases marks with
      | nil =>
        have hne : r ≠ v := by simpa using (List.nodup_cons.mp hnodup).1
        have h := mul_le_mul_of_nonneg_left (htwo r v hne) hR'
        exact add_le_add (hone v) h
      | cons w marks =>
        cases marks with
        | nil =>
          have hne : v ≠ w := by
            simpa using (List.nodup_cons.mp (List.nodup_cons.mp hnodup).2).1
          have h := mul_le_mul_of_nonneg_left (hfull [r, v, w]) hR'
          simp only [List.length_cons, List.length_nil, coefficient]
          linarith only [htwo v w hne, h]
        | cons z marks =>
          have h := mul_le_mul_of_nonneg_left (hfull (r :: v :: w :: z :: marks)) hR'
          simp only [List.length_cons, coefficient]
          linarith only [hfull (v :: w :: z :: marks), h]
  rw [expandMarks_coefficient, expandMarks_add] at hweight
  have hcountsH := hattach.counts
  have hmarkH : (rootedCount withArms old.b : ℚ) =
      expandMarks (fun marks => withMarks core Set.Nonempty (r :: marks)) arms := by
    rw [hor]
    exact (hcountsH.1 (fun S => r ∈ S) (fun S hr => ⟨r, hr⟩)).trans
      (expandMarks_congr arms (withMarks_nonempty core r))
  have htotalH := hcountsH.2
  have hsplit := connectedSetCount_split withArms old.b
  have hbound : blockLower (arms.map Prod.snd).length t R Q (arms.map Prod.snd) ≤
      R * (rootedCount withArms old.b : ℚ) +
        (connectedSetsCard withArms (fun S => old.b ∉ S) : ℚ) := by
    have hs := congrArg (fun n : ℕ => (n : ℚ)) hsplit
    push_cast at hs
    simp only [blockLower, List.length_map]
    change total (fun a => armAvoiding a.1 a.2) (arms.map Prod.snd) + (R + (R + 1) * T) +
      (1 + T + (R - 1) * Q) * total armExcess (arms.map Prod.snd) +
      (Q + R - 1) * pairs armExcess (arms.map Prod.snd) +
      R * higher armExcess (arms.map Prod.snd) ≤ _
    rw [hmarkH] at hs ⊢
    linarith only [hweight, htotalH, hs]
  exact block_replacement_count outside withArms replacement old new hRoot
    (arms.map Prod.snd)
    (by simpa using hm) (by simpa using hmt) hR hchild (by simpa using hcounts)
    (by simpa only [List.length_map] using hbound)

theorem connectedSetsCard_avoiding {V : Type*} (G : SimpleGraph V) (r : V) :
    connectedSetsCard G (fun S => r ∉ S) = connectedSetCount (G.induce ({r}ᶜ : Set V)) := by
  let U := ({r}ᶜ : Set V)
  have hc (S : Set U) :
      ((G.induce U).induce S).Connected ↔
        (G.induce (Subtype.val '' S)).Connected :=
    (show (G.induce U).induce S ≃g G.induce (Subtype.val '' S) from
      { toEquiv := Equiv.Set.image Subtype.val S Subtype.val_injective
        map_rel_iff' := Iff.rfl }).connected_iff
  have himage (S : Set V) (hr : r ∉ S) :
      Subtype.val '' ((Subtype.val : U → V) ⁻¹' S) = S := by
    ext x
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact hv
    · intro hx
      exact ⟨⟨x, fun h => hr ((show x = r from h) ▸ hx)⟩, hx, rfl⟩
  apply Nat.card_congr
  refine
    { toFun := fun ⟨S, hg, hr⟩ =>
        ⟨Subtype.val ⁻¹' S, (hc _).mpr ((himage S hr).symm ▸ hg)⟩
      invFun := fun ⟨S, hg⟩ =>
        ⟨Subtype.val '' S, (hc S).mp hg, fun ⟨v, _, hv⟩ => v.property hv⟩
      left_inv := fun x => Subtype.ext (himage x.val x.property.2)
      right_inv := fun S => Subtype.ext (Set.preimage_image_eq _ Subtype.val_injective) }

theorem rootedCount_ge_card {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) (r : V) : Nat.card V ≤ rootedCount G r := by
  classical
  let := Fintype.ofFinite V
  have hsize (n : ℕ) (hn : n < Fintype.card V) :
      ∃ S : Finset V, S.card = n + 1 ∧ (G.induce (S : Set V)).Connected ∧ r ∈ S := by
    induction n with
    | zero =>
      refine ⟨{r}, card_singleton r, ?_, mem_singleton_self r⟩
      apply (connected_iff_exists_forall_reachable (G := _)).mpr
      refine ⟨⟨r, by simp⟩, fun ⟨v, hv⟩ => ?_⟩
      obtain rfl : v = r := by simpa using hv
      exact Reachable.rfl
    | succ n ih =>
      obtain ⟨S, hcard, hconn, hr⟩ := ih (by omega)
      have hnS : S ≠ univ := by
        intro h
        rw [h, card_univ] at hcard
        omega
      have hproper : ∃ w, w ∉ S := by simpa [eq_univ_iff_forall] using hnS
      obtain ⟨w, hw⟩ := hproper
      obtain ⟨walk⟩ := hG r w
      obtain ⟨⟨⟨x, y⟩, hxy⟩, _, hx, hy⟩ :=
        walk.exists_boundary_dart (S : Set V) hr hw
      refine ⟨insert y S, by rw [card_insert_of_notMem hy, hcard], ?_, mem_insert_of_mem hr⟩
      let e : G.induce (S : Set V) →g G.induce (↑(insert y S) : Set V) :=
        ⟨fun v => ⟨v.val, mem_insert_of_mem v.property⟩, fun h => h⟩
      apply (connected_iff_exists_forall_reachable (G := _)).mpr
      refine ⟨e ⟨x, hx⟩, fun ⟨v, hv⟩ => ?_⟩
      rcases mem_insert.mp hv with rfl | hv
      · exact Adj.reachable hxy
      · exact (hconn ⟨x, hx⟩ ⟨v, hv⟩).map e
  choose S hcard hconn hr using fun i : Fin (Fintype.card V) => hsize i.val i.isLt
  let f (i : Fin (Fintype.card V)) : ConnectedSets G (fun A => r ∈ A) :=
    ⟨(S i : Set V), hconn i, hr i⟩
  have hfin := Nat.card_le_card_of_injective f (by
    intro i j he
    have he' : S i = S j := Finset.coe_injective (congrArg Subtype.val he)
    apply Fin.ext
    have hv := (hcard i).symm.trans ((congrArg Finset.card he').trans (hcard j))
    omega)
  simpa only [Nat.card_fin, Nat.card_eq_fintype_card (α := V), rootedCount, connectedSetsCard]
    using hfin

theorem connectedSetCount_lower {V : Type u} [Finite V] {G : SimpleGraph V}
    (hG : G.Connected) : triangular (Nat.card V : ℚ) ≤ (connectedSetCount G : ℚ) := by
  suffices h : ∀ n, ∀ (V : Type u) [Finite V] (G : SimpleGraph V),
      Nat.card V = n → G.Connected → triangular (n : ℚ) ≤ (connectedSetCount G : ℚ) by
    exact h (Nat.card V) V G rfl hG
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V _ G hn hG
    obtain ⟨root⟩ := hG.nonempty
    by_cases hnt : Nontrivial V
    · letI := hnt
      obtain ⟨r, hr⟩ := hG.exists_connected_induce_compl_singleton_of_finite_nontrivial
      have hcard : ({r}ᶜ : Set V).ncard + 1 = n := by
        simpa only [Set.ncard_singleton, hn] using Set.ncard_compl_add_ncard ({r} : Set V)
      have hlow := ih ({r}ᶜ : Set V).ncard (by omega) _ (G.induce ({r}ᶜ : Set V)) rfl hr
      have hroot : (n : ℚ) ≤ (rootedCount G r : ℚ) := by
        exact_mod_cast (hn ▸ rootedCount_ge_card hG r)
      rw [connectedSetCount_split G r, connectedSetsCard_avoiding]
      push_cast
      have hcardQ : (({r}ᶜ : Set V).ncard : ℚ) + 1 = n := by
        exact_mod_cast hcard
      rw [← hcardQ] at hroot ⊢
      dsimp [triangular] at hlow ⊢
      linarith only [hlow, hroot]
    · let _ : Subsingleton V := not_nontrivial_iff_subsingleton.mp hnt
      let _ : Nonempty V := ⟨root⟩
      have hn1 : n = 1 := hn.symm.trans (Nat.card_unique (α := V))
      have hroot : (1 : ℚ) ≤ (rootedCount G root : ℚ) := by exact_mod_cast rootedCount_pos G root
      rw [hn1, connectedSetCount_split G root]
      push_cast
      norm_num [triangular]
      exact hroot.trans (le_add_of_nonneg_right (by positivity))

private theorem withMarks_eq_markedCount {V : Type*} [Fintype V] (G : SimpleGraph V)
    (marks : List V) [DecidableEq V] :
    withMarks G Set.Nonempty marks = (MarkedConnected.markedCount G marks.toFinset : ℚ) := by
  unfold withMarks MarkedConnected.markedCount connectedSetsCard
  congr 1
  apply Nat.card_congr
  apply Equiv.subtypeEquiv Fintype.finsetEquivSet.symm
  intro S
  have he : (↑(Fintype.finsetEquivSet.symm S) : Set V) = S :=
    Fintype.finsetEquivSet.apply_symm_apply S
  change ((G.induce S).Connected ∧ S.Nonempty ∧ ∀ v ∈ marks, v ∈ S) ↔
    marks.toFinset ⊆ Fintype.finsetEquivSet.symm S ∧
      (G.induce (↑(Fintype.finsetEquivSet.symm S) : Set V)).Connected
  have hmarks : marks.toFinset ⊆ Fintype.finsetEquivSet.symm S ↔
      ∀ v ∈ marks, v ∈ S := by
    constructor
    · intro h v hv
      rw [← he]
      exact h (List.mem_toFinset.mpr hv)
    · intro h v hv
      change v ∈ (↑(Fintype.finsetEquivSet.symm S) : Set V)
      rw [he]
      exact h v (List.mem_toFinset.mp hv)
  rw [he, hmarks]
  exact ⟨fun h => ⟨h.2.2, h.1⟩, fun h => ⟨h.2, Set.nonempty_coe_sort.mp h.2.nonempty, h.1⟩⟩

private theorem gapMinimum_one (n : ℕ) :
    MarkedConnected.gapMinimum 1 n = (n + 1).choose 2 := by
  unfold MarkedConnected.gapMinimum
  have hn : {cost : ℕ | ∃ g : Fin 1 → ℕ, (∑ i, g i) = n ∧
      (∑ i, (g i + 1).choose 2) = cost}.Nonempty := by
    exact ⟨(n + 1).choose 2, fun _ => n, by simp, by simp⟩
  obtain ⟨g, hg, hc⟩ := Nat.sInf_mem hn
  change (∑ i, g i) = n at hg
  change (∑ i, (g i + 1).choose 2) = MarkedConnected.gapMinimum 1 n at hc
  simp only [Fin.sum_univ_one] at hg hc
  exact hc.symm.trans (by rw [hg])

private theorem gapMinimum_two_lower (n : ℕ) :
    (n + 1) * (n + 1) / 4 ≤ MarkedConnected.gapMinimum 2 n := by
  unfold MarkedConnected.gapMinimum
  have hn : {cost : ℕ | ∃ g : Fin 2 → ℕ, (∑ i, g i) = n ∧
      (∑ i, (g i + 1).choose 2) = cost}.Nonempty := by
    exact ⟨_, ![n, 0], by simp [Fin.sum_univ_two], rfl⟩
  obtain ⟨g, hg, hc⟩ := Nat.sInf_mem hn
  change (∑ i, g i) = n at hg
  change (∑ i, (g i + 1).choose 2) = MarkedConnected.gapMinimum 2 n at hc
  change _ ≤ MarkedConnected.gapMinimum 2 n
  simp only [Fin.sum_univ_two] at hg hc
  rw [← hc]
  let a := g 0
  let b := g 1
  have h : (a + b + 1) * (a + b + 1) ≤
      4 * ((a + 1).choose 2 + (b + 1).choose 2) + 1 := by
    have hq : ((a : ℚ) + b + 1) * ((a : ℚ) + b + 1) ≤
        4 * (((a + 1).choose 2 : ℕ) + ((b + 1).choose 2 : ℕ) : ℚ) + 1 := by
      simp only [Nat.cast_add, Nat.cast_choose_two, Nat.cast_one]
      linarith only [sq_nonneg ((a : ℚ) - b)]
    exact_mod_cast hq
  change a + b = n at hg
  rw [hg] at h
  change (n + 1) * (n + 1) / 4 ≤ (a + 1).choose 2 + (b + 1).choose 2
  omega

theorem withMarks_singleton {V : Type*} (G : SimpleGraph V) (v : V) :
    withMarks G Set.Nonempty [v] = (rootedCount G v : ℚ) := by
  unfold withMarks rootedCount
  congr 1
  apply connectedSetsCard_congr
  intro S
  simp only [List.mem_singleton, forall_eq]
  exact ⟨And.right, fun hv => ⟨⟨v, hv⟩, hv⟩⟩

theorem withMarks_empty {V : Type*} (G : SimpleGraph V) :
  withMarks G Set.Nonempty [] = (connectedSetCount G : ℚ) := by
  unfold withMarks
  rw [connectedSetCount_eq]
  congr 1
  apply Nat.card_congr
  apply Equiv.subtypeEquiv (Equiv.refl _)
  intro S
  change ((G.induce S).Connected ∧ S.Nonempty ∧ (∀ v ∈ ([] : List V), v ∈ S)) ↔
    ((G.induce S).Connected ∧ True)
  exact ⟨fun h => ⟨h.1, trivial⟩,
    fun h => ⟨h.1, Set.nonempty_coe_sort.mp h.1.nonempty, by simp⟩⟩

theorem block_bounds {V : Type*} [Finite V] (G : SimpleGraph V) (n : ℕ)
    (hn : 2 ≤ n) (hcard : Nat.card V = n + 1)
    (hG : G.Connected) (hdel : ∀ v : V, (G.induce ({v}ᶜ : Set V)).Connected) :
    (1 + 2 * triangular (n : ℚ) ≤ withMarks G Set.Nonempty []) ∧
      (∀ v, 1 + triangular (n : ℚ) ≤ withMarks G Set.Nonempty [v]) ∧
      (∀ v w, v ≠ w → (twoMarkBound n : ℚ) ≤ withMarks G Set.Nonempty [v, w]) := by
  classical
  let := Fintype.ofFinite V
  have hcard' : Fintype.card V = n + 1 := (Nat.card_eq_fintype_card (α := V)).symm.trans hcard
  have horder : 3 ≤ Fintype.card V := by omega
  have hone (v : V) : 1 + triangular (n : ℚ) ≤ withMarks G Set.Nonempty [v] := by
    have h := MarkedConnected.conjecture51 G ({v} : Finset V) horder hG hdel (by simp)
    rw [card_singleton, hcard', Nat.add_sub_cancel, gapMinimum_one] at h
    rw [withMarks_eq_markedCount]
    have h' := (Nat.cast_le (α := ℚ)).mpr h
    simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_choose_two, add_sub_cancel_right,
      List.toFinset_cons, List.toFinset_nil, insert_empty_eq, triangular, mul_comm] using h'
  have htwo (v w : V) (hne : v ≠ w) :
      (twoMarkBound n : ℚ) ≤ withMarks G Set.Nonempty [v, w] := by
    have h := MarkedConnected.conjecture51 G ({v, w} : Finset V) horder hG hdel (by simp)
    have hcard₂ : ({v, w} : Finset V).card = 2 := card_pair hne
    rw [hcard₂, hcard'] at h
    have hlower := gapMinimum_two_lower (n + 1 - 2)
    have hn' : n + 1 - 2 + 1 = n := by omega
    rw [hn'] at hlower
    rw [withMarks_eq_markedCount]
    exact_mod_cast (show twoMarkBound n ≤ MarkedConnected.markedCount G [v, w].toFinset by
      simpa only [twoMarkBound, List.toFinset_cons, List.toFinset_nil, insert_empty_eq] using
        (Nat.add_le_add_left hlower 1).trans h)
  refine ⟨?_, hone, htwo⟩
  obtain ⟨v⟩ := hG.nonempty
  have havoid := connectedSetCount_lower (hdel v)
  have hdcard : Nat.card (({v}ᶜ : Set V) : Type _) = n := by
    have h := Set.ncard_compl_add_ncard ({v} : Set V)
    simp only [Set.ncard_singleton, hcard] at h
    exact Nat.add_right_cancel h
  rw [hdcard, ← connectedSetsCard_avoiding] at havoid
  have h₁ := hone v
  rw [withMarks_singleton] at h₁
  rw [withMarks_empty, connectedSetCount_split G v, Nat.cast_add]
  linarith only [h₁, havoid]

/-- The comparison for an actual two-connected block with the specified
one-point child-arm attachments and an outside piece at the parent mark. -/
theorem replace_two_connected_block
    {V B : Type u} {W C X X' : Type*} [Finite V] [Finite B] [Finite X] [Finite X']
    (core : SimpleGraph V) (outside : SimpleGraph W) (withArms : SimpleGraph B)
    (replacement : SimpleGraph C)
    (old : OnePoint W B X) (new : OnePoint W C X') (hRoot : new.a = old.a)
    (embed : V ↪ B) (r : V) (hor : old.b = embed r)
    (arms : List (V × Arm)) (hattach : ArmAttachments core withArms embed arms)
    (t : ℕ) (hm : 1 ≤ arms.length) (hmt : 2 ≤ arms.length + t)
    (hdistinct : (r :: arms.map Prod.fst).Nodup)
    (hcard : Nat.card V = arms.length + t + 1)
    (hconn : core.Connected)
    (hdel : ∀ v : V, (core.induce ({v}ᶜ : Set V)).Connected)
    (hR : 2 ≤ (rootedCount outside old.a : ℚ))
    (hchild : ∀ a ∈ arms.map Prod.snd, 1 ≤ a.2 ∧
      triangular (a.2 : ℚ) ≤ (rootedCount outside old.a : ℚ) - 1)
    (hcounts : HasArmCounts replacement new.b
      (arms.length + ((arms.map Prod.snd).map Prod.fst).sum) (t + totalMass (arms.map Prod.snd))) :
    connectedSetCount (new.graph outside replacement) <
      connectedSetCount (old.graph outside withArms) := by
  obtain ⟨hzero, hone, htwo⟩ := block_bounds core (arms.length + t) hmt hcard hconn hdel
  rw [Nat.cast_add, add_comm (arms.length : ℚ)] at hzero hone
  exact block_replacement_of_attachments core outside withArms replacement old new hRoot embed r hor
    arms hattach t hm hmt hdistinct hconn hzero hone htwo hR hchild hcounts

end Implementation

end D5.S3.Combinatorics.Graph.CutVertexChains
