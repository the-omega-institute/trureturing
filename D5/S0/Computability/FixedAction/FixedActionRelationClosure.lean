/- GID: D5/S0/Computability/FixedAction/FixedActionRelationClosure
   generality: I
   mirror-B: D5/B/S0/Computability/FixedAction/FixedActionRelationClosure
   mirror-E: none(waiver:abstract-finite-relation-closure)
   anchors: []
   utility: none
   digest: Least Horn completion and prescribed answers for independent fixed-action receipt relations. -/
import D5.S0.Computability.ExactCheckProtocol
import Mathlib.Tactic

set_option autoImplicit false
namespace D5.S0.Computability.FixedAction.FixedActionRelationClosure

inductive Fact (I A B : Type) where
  | acceptA : I → A → Fact I A B
  | acceptB : I → B → Fact I A B
  | hitA : I → I → Fact I A B
  | hitB : I → I → Fact I A B
  | yes : I → I → Fact I A B
  | bad : Fact I A B

variable {I A B : Type}
abbrev Assign (I A B : Type) := Fact I A B → Prop

/-- An ordered cross has independent possible receipt sets for the two parties. -/
structure Supports (I A B : Type) where
  left : I → I → A → Prop
  right : I → I → B → Prop

variable (s : Supports I A B) (seed forbid : Assign I A B)

/-- Positive facts are generated using the rectangular support rule.
Negative prescriptions and opposite-order acceptance lead to contradiction. -/
inductive Reach : Fact I A B → Prop where
  | seed {f} : seed f → Reach f
  | diag (i : I) : Reach (.yes i i)
  | leftHit {i j a} : s.left i j a → Reach (.acceptA i a) → Reach (.hitA i j)
  | rightHit {i j b} : s.right i j b → Reach (.acceptB j b) → Reach (.hitB i j)
  | yes {i j} : Reach (.hitA i j) → Reach (.hitB i j) → Reach (.yes i j)
  | leftAll {i j a} : s.left i j a → Reach (.yes i j) → Reach (.acceptA i a)
  | rightAll {i j b} : s.right i j b → Reach (.yes i j) → Reach (.acceptB j b)
  | clash {i j} : i ≠ j → Reach (.yes i j) → Reach (.yes j i) → Reach .bad
  | forbidden {f} : forbid f → Reach f → Reach .bad

/-- Horn closure with no assumption that the assignment avoids contradiction. -/
structure Closed (M : Assign I A B) : Prop where
  seeded : ∀ f, seed f → M f
  diag : ∀ i, M (.yes i i)
  leftHit : ∀ i j a, s.left i j a → M (.acceptA i a) → M (.hitA i j)
  rightHit : ∀ i j b, s.right i j b → M (.acceptB j b) → M (.hitB i j)
  yes : ∀ i j, M (.hitA i j) → M (.hitB i j) → M (.yes i j)
  leftAll : ∀ i j a, s.left i j a → M (.yes i j) → M (.acceptA i a)
  rightAll : ∀ i j b, s.right i j b → M (.yes i j) → M (.acceptB j b)
  clash : ∀ i j, i ≠ j → M (.yes i j) → M (.yes j i) → M .bad
  forbidden : ∀ f, forbid f → M f → M .bad

def Model (M : Assign I A B) : Prop := Closed s seed forbid M ∧ ¬ M .bad

theorem reach_closed : Closed s seed forbid (Reach s seed forbid) :=
  ⟨fun _ => Reach.seed, Reach.diag, fun _ _ _ => Reach.leftHit,
    fun _ _ _ => Reach.rightHit, fun _ _ => Reach.yes, fun _ _ _ => Reach.leftAll,
    fun _ _ _ => Reach.rightAll, fun _ _ => Reach.clash, fun _ => Reach.forbidden⟩

theorem reach_least {M : Assign I A B} (hM : Closed s seed forbid M)
    {f : Fact I A B} (hf : Reach s seed forbid f) : M f := by
  induction hf with
  | seed h => exact hM.seeded _ h
  | diag i => exact hM.diag i
  | leftHit h _ ih => exact hM.leftHit _ _ _ h ih
  | rightHit h _ ih => exact hM.rightHit _ _ _ h ih
  | yes _ _ ih₁ ih₂ => exact hM.yes _ _ ih₁ ih₂
  | leftAll h _ ih => exact hM.leftAll _ _ _ h ih
  | rightAll h _ ih => exact hM.rightAll _ _ _ h ih
  | clash h _ _ ih₁ ih₂ => exact hM.clash _ _ h ih₁ ih₂
  | forbidden h _ ih => exact hM.forbidden _ h ih

theorem model_iff_no_bad :
    (∃ M, Model s seed forbid M) ↔ ¬ Reach s seed forbid .bad := by
  constructor
  · rintro ⟨M,hM⟩ h
    exact hM.2 (reach_least s seed forbid hM.1 h)
  · intro h
    exact ⟨Reach s seed forbid, reach_closed s seed forbid, h⟩

theorem forced_true_iff (hs : ¬ Reach s seed forbid .bad) (f : Fact I A B) :
    (∀ M, Model s seed forbid M → M f) ↔ Reach s seed forbid f :=
  ⟨fun h => h _ ⟨reach_closed s seed forbid, hs⟩,
   fun h _ hm => reach_least s seed forbid hm.1 h⟩

def addFact (P : Assign I A B) (f : Fact I A B) : Assign I A B :=
  fun g => P g ∨ g=f

theorem add_fact_model_iff (f : Fact I A B) (M : Assign I A B) :
    Model s (addFact seed f) forbid M ↔ Model s seed forbid M ∧ M f := by
  constructor
  · intro h
    refine ⟨⟨?_,h.2⟩,h.1.seeded f (Or.inr rfl)⟩
    exact { h.1 with seeded := fun g hg => h.1.seeded g (Or.inl hg) }
  · rintro ⟨h,hf⟩
    refine ⟨?_,h.2⟩
    exact { h.1 with seeded := fun g hg => hg.elim (h.1.seeded g) (fun e => e.symm ▸ hf) }

theorem forced_false_iff (f : Fact I A B) :
    (∀ M, Model s seed forbid M → ¬ M f) ↔ Reach s (addFact seed f) forbid .bad := by
  classical
  rw [← not_not (a := Reach s (addFact seed f) forbid .bad),
    ← model_iff_no_bad]
  constructor
  · intro h hh
    obtain ⟨M,hm⟩ := hh
    obtain ⟨hm,hf⟩ := (add_fact_model_iff s seed forbid f M).mp hm
    exact h M hm hf
  · intro h M hm hf
    exact h ⟨M,(add_fact_model_iff s seed forbid f M).mpr ⟨hm,hf⟩⟩

theorem model_intersection (M N : Assign I A B)
    (hM : Model s seed forbid M) (hN : Model s seed forbid N) :
    Model s seed forbid (fun f => M f ∧ N f) := by
  refine ⟨⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩,fun h => hM.2 h.1⟩
  · exact fun f h => ⟨hM.1.seeded f h,hN.1.seeded f h⟩
  · exact fun i => ⟨hM.1.diag i,hN.1.diag i⟩
  · exact fun i j a h u => ⟨hM.1.leftHit i j a h u.1,hN.1.leftHit i j a h u.2⟩
  · exact fun i j b h u => ⟨hM.1.rightHit i j b h u.1,hN.1.rightHit i j b h u.2⟩
  · exact fun i j u v => ⟨hM.1.yes i j u.1 v.1,hN.1.yes i j u.2 v.2⟩
  · exact fun i j a h u => ⟨hM.1.leftAll i j a h u.1,hN.1.leftAll i j a h u.2⟩
  · exact fun i j b h u => ⟨hM.1.rightAll i j b h u.1,hN.1.rightAll i j b h u.2⟩
  · exact fun i j h u v => ⟨hM.1.clash i j h u.1 v.1,hN.1.clash i j h u.2 v.2⟩
  · exact fun f h u => ⟨hM.1.forbidden f h u.1,hN.1.forbidden f h u.2⟩

/-- Literal determinism: the accepted product is constant on each rectangular
support, all diagonal crosses accept, and opposite off-diagonal crosses
cannot both accept. -/
def Realizes (P : I → A → Prop) (Q : I → B → Prop) (R : I → I → Prop) : Prop :=
  (∀ i j a b, s.left i j a → s.right i j b → (P i a ∧ Q j b ↔ R i j)) ∧
  (∀ i, R i i) ∧ ∀ i j, i ≠ j → R i j → ¬ R j i

def assignment (P : I → A → Prop) (Q : I → B → Prop)
    (R : I → I → Prop) : Assign I A B
  | .acceptA i a => P i a
  | .acceptB j b => Q j b
  | .hitA i j => ∃ a, s.left i j a ∧ P i a
  | .hitB i j => ∃ b, s.right i j b ∧ Q j b
  | .yes i j => R i j
  | .bad => False

theorem model_realizes (M : Assign I A B) (hM : Model s seed forbid M) :
    Realizes s (fun i a => M (.acceptA i a)) (fun j b => M (.acceptB j b))
      (fun i j => M (.yes i j)) := by
  refine ⟨?_,hM.1.diag,?_⟩
  · intro i j a b ha hb
    exact ⟨fun h => hM.1.yes i j (hM.1.leftHit i j a ha h.1)
      (hM.1.rightHit i j b hb h.2),
      fun h => ⟨hM.1.leftAll i j a ha h,hM.1.rightAll i j b hb h⟩⟩
  · intro i j hij u v
    exact hM.2 (hM.1.clash i j hij u v)

theorem realizes_model (P : I → A → Prop) (Q : I → B → Prop)
    (R : I → I → Prop)
    (hl : ∀ i j, ∃ a, s.left i j a) (hr : ∀ i j, ∃ b, s.right i j b)
    (h : Realizes s P Q R)
    (hs : ∀ f, seed f → assignment s P Q R f)
    (hf : ∀ f, forbid f → ¬ assignment s P Q R f) :
    Model s seed forbid (assignment s P Q R) := by
  refine ⟨⟨hs,h.2.1,?_,?_,?_,?_,?_,?_,?_⟩,id⟩
  · exact fun i j a ha hp => ⟨a,ha,hp⟩
  · exact fun i j b hb hq => ⟨b,hb,hq⟩
  · rintro i j ⟨a,ha,hp⟩ ⟨b,hb,hq⟩
    exact (h.1 i j a b ha hb).mp ⟨hp,hq⟩
  · intro i j a ha hg
    obtain ⟨b,hb⟩ := hr i j
    exact ((h.1 i j a b ha hb).mpr hg).1
  · intro i j b hb hg
    obtain ⟨a,ha⟩ := hl i j
    exact ((h.1 i j a b ha hb).mpr hg).2
  · exact fun i j hij u v => h.2.2 i j hij u v
  · exact fun f hff htrue => hf f hff htrue

/-- The least completion computes a genuine relation, and is contained in
every other model's local predicates and accepted relation. -/
theorem least_realizes (hs : ¬ Reach s seed forbid .bad) :
    Realizes s (fun i a => Reach s seed forbid (.acceptA i a))
      (fun j b => Reach s seed forbid (.acceptB j b))
      (fun i j => Reach s seed forbid (.yes i j)) :=
  model_realizes s seed forbid _ ⟨reach_closed s seed forbid,hs⟩


/-- Prescriptions are restricted to actual local acceptances and answers,
not auxiliary hit facts or the contradiction flag. -/
inductive Public : Fact I A B → Prop where
  | alice (i : I) (a : A) : Public (.acceptA i a)
  | bob (i : I) (b : B) : Public (.acceptB i b)
  | answer (i j : I) : Public (.yes i j)

theorem public_assignment (M : Assign I A B) {f : Fact I A B} (hf : Public f) :
    assignment s (fun i a => M (.acceptA i a)) (fun j b => M (.acceptB j b))
      (fun i j => M (.yes i j)) f ↔ M f := by
  cases hf <;> rfl

theorem public_completion_iff
    (hl : ∀ i j, ∃ a, s.left i j a) (hr : ∀ i j, ∃ b, s.right i j b)
    (hs : ∀ f, seed f → Public f) (hf : ∀ f, forbid f → Public f) :
    (∃ P Q R, Realizes s P Q R ∧
      (∀ f, seed f → assignment s P Q R f) ∧
      (∀ f, forbid f → ¬ assignment s P Q R f)) ↔
    ¬ Reach s seed forbid .bad := by
  rw [← model_iff_no_bad]
  constructor
  · rintro ⟨P,Q,R,h,hp,hn⟩
    exact ⟨assignment s P Q R,realizes_model s seed forbid P Q R hl hr h hp hn⟩
  · rintro ⟨M,hm⟩
    refine ⟨_,_,_,model_realizes s seed forbid M hm,?_,?_⟩
    · intro f h
      exact (public_assignment s M (hs f h)).mpr (hm.1.seeded f h)
    · intro f h hh
      exact hm.2 (hm.1.forbidden f h ((public_assignment s M (hf f h)).mp hh))

section Actual
open D5.S0.Computability.ExactCheckProtocol
variable {d : ℕ}

/-- A raw receipt at a sending coordinate is the fixed dummy false; the
action table already specifies which coordinates a party ignores. -/
def rawReceipt : Action → Action → Bool → Bool
  | .send _, _, _ => false
  | .listen _, .send b, _ => b
  | .listen _, .listen _, z => z

def receiptsA (p : Protocol I d) (i j : I) (z : Fin d → Bool) : Fin d → Bool :=
  fun t => rawReceipt (p.alice i t) (p.bob j t) (z t)

def receiptsB (p : Protocol I d) (i j : I) (z : Fin d → Bool) : Fin d → Bool :=
  fun t => rawReceipt (p.bob j t) (p.alice i t) (z t)

def actionSupports (p : Protocol I d) : Supports I (Fin d → Bool) (Fin d → Bool) where
  left i j a := ∃ z, receiptsA p i j z=a
  right i j b := ∃ z, receiptsB p i j z=b

theorem independent_receipts (p : Protocol I d) (i j : I) (a b : Fin d → Bool) :
    (actionSupports p).left i j a ∧ (actionSupports p).right i j b ↔
    ∃ z : Noise d, receiptsA p i j (fun t => (z t).1)=a ∧
      receiptsB p i j (fun t => (z t).2)=b := by
  constructor
  · rintro ⟨⟨u,hu⟩,⟨v,hv⟩⟩
    exact ⟨fun t => (u t,v t),hu,hv⟩
  · rintro ⟨z,ha,hb⟩
    exact ⟨⟨_,ha⟩,⟨_,hb⟩⟩

theorem actual_realizes_iff (p : Protocol I d)
    (P Q : I → (Fin d → Bool) → Prop) (R : I → I → Prop) :
    Realizes (actionSupports p) P Q R ↔
    (∀ i j (z : Noise d), (P i (receiptsA p i j (fun t => (z t).1)) ∧
      Q j (receiptsB p i j (fun t => (z t).2)) ↔ R i j)) ∧
    (∀ i, R i i) ∧ ∀ i j, i ≠ j → R i j → ¬ R j i := by
  constructor
  · intro h
    exact ⟨fun i j z => h.1 i j _ _ ⟨_,rfl⟩ ⟨_,rfl⟩,h.2⟩
  · intro h
    refine ⟨?_,h.2⟩
    intro i j a b ha hb
    obtain ⟨z,ea,eb⟩ := (independent_receipts p i j a b).mp ⟨ha,hb⟩
    simpa only [ea,eb] using h.1 i j z


theorem actual_completion_iff (p : Protocol I d)
    (seeds bans : Assign I (Fin d → Bool) (Fin d → Bool))
    (hs : ∀ f, seeds f → Public f) (hb : ∀ f, bans f → Public f) :
    (∃ P Q R,
      ((∀ i j (z : Noise d), (P i (receiptsA p i j (fun t => (z t).1)) ∧
        Q j (receiptsB p i j (fun t => (z t).2)) ↔ R i j)) ∧
      (∀ i, R i i) ∧ ∀ i j, i ≠ j → R i j → ¬ R j i) ∧
      (∀ f, seeds f → assignment (actionSupports p) P Q R f) ∧
      (∀ f, bans f → ¬ assignment (actionSupports p) P Q R f)) ↔
    ¬ Reach (actionSupports p) seeds bans .bad := by
  simpa only [actual_realizes_iff] using
    (public_completion_iff (actionSupports p) seeds bans (fun i j => ⟨_,⟨fun _ => false,rfl⟩⟩)
      (fun i j => ⟨_,⟨fun _ => false,rfl⟩⟩) hs hb)



theorem exchange_bool_iff (a b r : Bool) :
    exchange a b=(r,r) ↔ (a=true ∧ b=true ↔ r=true) := by
  cases a <;> cases b <;> cases r <;> decide

/-- The actual two directed pass-bit rounds use the same pair of outputs
as the exact-check protocol, now with arbitrary whole-transcript functions. -/
def BooleanProtocolValid (p : Protocol I d)
    (P Q : I → (Fin d → Bool) → Bool) (R : I → I → Bool) : Prop :=
    (∀ i j (z : Noise d),
      exchange (P i (receiptsA p i j (fun t => (z t).1)))
        (Q j (receiptsB p i j (fun t => (z t).2)))=(R i j,R i j)) ∧
    (∀ i, R i i=true) ∧ ∀ i j, i ≠ j → R i j=true → R j i=false

theorem boolean_actual_iff (p : Protocol I d)
    (P Q : I → (Fin d → Bool) → Bool) (R : I → I → Bool) :
    BooleanProtocolValid p P Q R ↔
    Realizes (actionSupports p) (fun i a => P i a=true)
      (fun j b => Q j b=true) (fun i j => R i j=true) := by
  rw [actual_realizes_iff]
  unfold BooleanProtocolValid
  simp only [exchange_bool_iff, Bool.not_eq_true]

/-- Exact Boolean receipt predicates (including arbitrary prescribed
accept/reject and cross answers) exist iff the Horn contradiction is absent.
The classical conversion here is a semantics theorem, not a complexity claim. -/
theorem boolean_completion_iff (p : Protocol I d)
    (seeds bans : Assign I (Fin d → Bool) (Fin d → Bool))
    (hs : ∀ f, seeds f → Public f) (hb : ∀ f, bans f → Public f) :
    (∃ P Q R, BooleanProtocolValid p P Q R ∧
      (∀ f, seeds f → assignment (actionSupports p) (fun i a => P i a=true)
        (fun j b => Q j b=true) (fun i j => R i j=true) f) ∧
      (∀ f, bans f → ¬ assignment (actionSupports p) (fun i a => P i a=true)
        (fun j b => Q j b=true) (fun i j => R i j=true) f)) ↔
    ¬ Reach (actionSupports p) seeds bans .bad := by
  rw [← public_completion_iff (actionSupports p) seeds bans
    (fun i j => ⟨_,⟨fun _ => false,rfl⟩⟩) (fun i j => ⟨_,⟨fun _ => false,rfl⟩⟩) hs hb]
  constructor
  · rintro ⟨P,Q,R,h,hp,hn⟩
    exact ⟨_,_,_,(boolean_actual_iff p P Q R).mp h,hp,hn⟩
  · rintro ⟨P,Q,R,h,hp,hn⟩
    classical
    let P' : I → (Fin d → Bool) → Bool := fun i a => decide (P i a)
    let Q' : I → (Fin d → Bool) → Bool := fun j b => decide (Q j b)
    let R' : I → I → Bool := fun i j => decide (R i j)
    have ep : (fun i a => P' i a=true)=P := by funext i a; simp [P']
    have eq : (fun j b => Q' j b=true)=Q := by funext j b; simp [Q']
    have er : (fun i j => R' i j=true)=R := by funext i j; simp [R']
    refine ⟨P',Q',R',?_,?_,?_⟩
    · apply (boolean_actual_iff p P' Q' R').mpr
      rw [ep,eq,er]
      exact h
    · rw [ep,eq,er]
      exact hp
    · rw [ep,eq,er]
      exact hn

section Regression
open D5.S0.Computability.ExactCheckProtocol

/-- The three two-round diagonal action rows X,Y,Z of the regression. -/
def regression : Protocol (Fin 3) 2 where
  alice i t :=
    (![![Action.send false,Action.send false],![Action.send true,Action.send false],
        ![Action.listen false,Action.send true]] : Fin 3 → Fin 2 → Action) i t
  bob i t :=
    (![![Action.send false,Action.send false],![Action.listen true,Action.send false],
        ![Action.send false,Action.listen true]] : Fin 3 → Fin 2 → Action) i t

def zz : Fin 2 → Bool := ![false,false]
def oz : Fin 2 → Bool := ![true,false]

private theorem reg_diag_left (i : Fin 3) :
    (actionSupports regression).left i i zz := by
  refine ⟨zz,?_⟩
  ext t
  fin_cases i <;> fin_cases t <;> rfl

private theorem reg_diag_bobX : (actionSupports regression).right 0 0 zz := by
  refine ⟨zz,?_⟩
  ext t
  fin_cases t <;> rfl

private theorem reg_diag_bobY : (actionSupports regression).right 1 1 oz := by
  refine ⟨zz,?_⟩
  ext t
  fin_cases t <;> rfl

private theorem reg_ZY_left : (actionSupports regression).left 2 1 zz := by
  refine ⟨zz,?_⟩
  ext t
  fin_cases t <;> rfl

private theorem reg_ZY_bob1 : (actionSupports regression).right 2 1 oz := by
  refine ⟨oz,?_⟩
  ext t
  fin_cases t <;> rfl

private theorem reg_ZY_bob0 : (actionSupports regression).right 2 1 zz := by
  refine ⟨zz,?_⟩
  ext t
  fin_cases t <;> rfl

private theorem reg_XY_left : (actionSupports regression).left 0 1 zz := by
  refine ⟨zz,?_⟩
  ext t
  fin_cases t <;> rfl

private theorem reg_XY_right : (actionSupports regression).right 0 1 zz := by
  refine ⟨zz,?_⟩
  ext t
  fin_cases t <;> rfl

private theorem reg_YX_left : (actionSupports regression).left 1 0 zz := by
  refine ⟨zz,?_⟩
  ext t
  fin_cases t <;> rfl

private theorem reg_YX_right : (actionSupports regression).right 1 0 zz := by
  refine ⟨zz,?_⟩
  ext t
  fin_cases t <;> rfl

/-- A literal finite contradiction in the least completion, without
enumerating predicates. Even any extra prescribed facts cannot repair it. -/
theorem regression_bad (seeds bans : Assign (Fin 3) (Fin 2 → Bool) (Fin 2 → Bool)) :
    Reach (actionSupports regression) seeds bans .bad := by
  have az : Reach (actionSupports regression) seeds bans (.acceptA 2 zz) :=
    Reach.leftAll (reg_diag_left 2) (Reach.diag 2)
  have ay : Reach (actionSupports regression) seeds bans (.acceptA 1 zz) :=
    Reach.leftAll (reg_diag_left 1) (Reach.diag 1)
  have ax : Reach (actionSupports regression) seeds bans (.acceptA 0 zz) :=
    Reach.leftAll (reg_diag_left 0) (Reach.diag 0)
  have bx : Reach (actionSupports regression) seeds bans (.acceptB 0 zz) :=
    Reach.rightAll reg_diag_bobX (Reach.diag 0)
  have by1 : Reach (actionSupports regression) seeds bans (.acceptB 1 oz) :=
    Reach.rightAll reg_diag_bobY (Reach.diag 1)
  have zy : Reach (actionSupports regression) seeds bans (.yes 2 1) :=
    Reach.yes (Reach.leftHit reg_ZY_left az) (Reach.rightHit reg_ZY_bob1 by1)
  have by0 : Reach (actionSupports regression) seeds bans (.acceptB 1 zz) :=
    Reach.rightAll reg_ZY_bob0 zy
  have xy : Reach (actionSupports regression) seeds bans (.yes 0 1) :=
    Reach.yes (Reach.leftHit reg_XY_left ax) (Reach.rightHit reg_XY_right by0)
  have yx : Reach (actionSupports regression) seeds bans (.yes 1 0) :=
    Reach.yes (Reach.leftHit reg_YX_left ay) (Reach.rightHit reg_YX_right bx)
  exact Reach.clash (by decide : (0 : Fin 3) ≠ 1) xy yx

def pairLabel (i j : Fin 3) (t : Fin 2) : Fin 3 :=
  if t=0 then i else j

def pairProtocol (i j : Fin 3) : Protocol (Fin 2) 2 where
  alice := regression.alice ∘ pairLabel i j
  bob := regression.bob ∘ pairLabel i j

def pairBob (i j : Fin 3) (t : Fin 2) (v : Fin 2 → Bool) : Prop :=
  if pairLabel i j t=2 then v 1=true
  else if pairLabel i j t=1 ∧ i≠2 ∧ j≠2 then v 0=true
  else True

def pairAnswer (i j : Fin 3) (a b : Fin 2) : Prop :=
  pairBob i j b (receiptsB (pairProtocol i j) a b zz)

/-- Every restriction to two distinct labels has literal deterministic
predicates, unlike the full three-label family. -/
theorem regression_pairs (i j : Fin 3) (hne : i≠j) :
    Realizes (actionSupports (pairProtocol i j)) (fun _ _ => True)
      (pairBob i j) (pairAnswer i j) := by
  apply (actual_realizes_iff _ _ _ _).mpr
  fin_cases i <;> fin_cases j <;> simp at hne <;>
    revert hne <;> unfold pairAnswer pairBob pairProtocol pairLabel regression receiptsB zz rawReceipt <;> decide


theorem regression_no_boolean :
    ¬ ∃ P Q R, BooleanProtocolValid regression P Q R := by
  intro h
  have hs : ∀ f : Fact (Fin 3) (Fin 2 → Bool) (Fin 2 → Bool),
      False → Public f := fun _ h => h.elim
  obtain ⟨P,Q,R,h⟩ := h
  exact (boolean_completion_iff regression (fun _ => False) (fun _ => False) hs hs).mp
    ⟨P,Q,R,h,fun _ h => h.elim,fun _ h => h.elim⟩ (regression_bad _ _)

theorem regression_pairs_boolean (i j : Fin 3) (hne : i≠j) :
    ∃ P Q R, BooleanProtocolValid (pairProtocol i j) P Q R := by
  classical
  let Q : Fin 2 → (Fin 2 → Bool) → Bool := fun t v => decide (pairBob i j t v)
  let R : Fin 2 → Fin 2 → Bool := fun t v => decide (pairAnswer i j t v)
  refine ⟨fun _ _ => true,Q,R,(boolean_actual_iff _ _ _ _).mpr ?_⟩
  have h := regression_pairs i j hne
  simpa [Q,R] using h

end Regression
end Actual
end D5.S0.Computability.FixedAction.FixedActionRelationClosure
