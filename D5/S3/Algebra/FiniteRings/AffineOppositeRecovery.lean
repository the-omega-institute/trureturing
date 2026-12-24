/- GID: D5/S3/Algebra/FiniteRings/AffineOppositeRecovery
   generality: G
   mirror-B: D5/B/S3/Algebra/FiniteRings/AffineOppositeRecovery
   mirror-E: none(waiver:parameterized-affine-observation)
   anchors: []
   utility: none
   digest: Exact fixed observation and adaptive evaluation budgets for opposite coordinatewise affine compositions. -/

import D5.S3.Algebra.FiniteRings.AffineOppositeComposition
import D5.S3.ConceptDynamics.Experiment.PassiveAdaptiveTranscriptUpperBound
import D5.S3.ConceptDynamics.Restoration.TargetRecoveryCriterion

/-! Recovery of both compositions of coordinatewise affine maps. -/

set_option autoImplicit false

namespace D5.S3.Algebra.FiniteRings.AffineOppositeRecovery

open D5.S3.Algebra.FiniteRings.AffineOppositeComposition
open D5.S3.ConceptDynamics.Experiment.PassiveAdaptiveTranscriptUpperBound
open D5.S3.ConceptDynamics.Restoration.TargetRecoveryCriterion

variable {I K : Type*} [Field K]

/-- A coordinatewise affine map, represented by its scalar coordinate maps. -/
abbrev Family (I K : Type*) [Field K] := I → K →ᵃ[K] K

/-- The two unknown factors in their prescribed order. -/
abbrev Factors (I K : Type*) [Field K] := Family I K × Family I K

/-- Evaluate the coordinate maps on the corresponding input coordinates. -/
def evaluate (F : Family I K) (x : I → K) : I → K := fun i => F i (x i)

/-- The two opposite compositions, forward first. -/
def target (p : Factors I K) : Factors I K :=
  (fun i => (p.2 i).comp (p.1 i), fun i => (p.1 i).comp (p.2 i))

/-- The two collections of observers retain their queried points as indices. -/
def fixedRead (S T : Set (I → K)) (p : Factors I K) :
    (S → I → K) × (T → I → K) :=
  (fun x => evaluate (target p).1 x.val, fun x => evaluate (target p).2 x.val)

/-- Both orders are observed and some order varies on each coordinate. -/
def Covers (S T : Set (I → K)) : Prop :=
  S.Nonempty ∧ T.Nonempty ∧ ∀ i,
    (∃ x ∈ S, ∃ y ∈ S, x i ≠ y i) ∨ (∃ x ∈ T, ∃ y ∈ T, x i ≠ y i)

private theorem coordinate_eval (F : K →ᵃ[K] K) (x : K) :
    F x = (coordinates F).1 * x + (coordinates F).2 := by
  calc
    F x = affine (coordinates F).1 (coordinates F).2 x :=
      congrArg (fun f : K →ᵃ[K] K => f x) (coordinates.symm_apply_apply F).symm
    _ = _ := by
      rw [affine, AffineMap.lineMap_apply_ring]
      ring

private theorem coordinate_slope (p : Factors I K) (i : I) :
    (coordinates ((target p).2 i)).1 = (coordinates ((target p).1 i)).1 := by
  let P := (target p).1 i
  let Q := (target p).2 i
  have hp : (p.2 i).comp (p.1 i) = affine (coordinates P).1 (coordinates P).2 :=
    (coordinates.symm_apply_apply P).symm
  have hq : (p.1 i).comp (p.2 i) = affine (coordinates Q).1 (coordinates Q).2 :=
    (coordinates.symm_apply_apply Q).symm
  exact ((fiber_nonempty_iff _ _ _ _).mp ⟨⟨(p.1 i,p.2 i), hp,hq⟩⟩).1

private theorem slopes_of_two (F G : K →ᵃ[K] K) {a b : K} (hab : a ≠ b)
    (ha : F a = G a) (hb : F b = G b) : (coordinates F).1 = (coordinates G).1 := by
  rw [coordinate_eval F, coordinate_eval G] at ha hb
  apply mul_right_cancel₀ (sub_ne_zero.mpr hab)
  rw [mul_sub, mul_sub]
  linear_combination ha - hb

private theorem eq_of_slope_and_value (F G : K →ᵃ[K] K) (x : K)
    (hs : (coordinates F).1 = (coordinates G).1) (hx : F x = G x) : F = G := by
  apply coordinates.injective
  refine Prod.ext hs ?_
  rwa [coordinate_eval F, coordinate_eval G, hs, add_right_inj] at hx

private def constMap (c : K) : K →ᵃ[K] K := AffineMap.const K K c

private def constants (a b : I → K) : Factors I K :=
  (fun i => constMap (b i), fun i => constMap (a i))

private def identities : Factors I K := (fun _ => AffineMap.id K K, fun _ => AffineMap.id K K)

private theorem vector_zero_ne_one [Nonempty I] : (0 : I → K) ≠ 1 := by
  obtain ⟨i⟩ := ‹Nonempty I›
  intro h
  exact zero_ne_one (congrFun h i)

private theorem identity_ne_constants [Nonempty I] (a b : I → K) :
    target identities ≠ target (constants a b) := by
  intro h
  have h₀ : (0 : I → K) = a := congrArg (fun p => evaluate p.1 0) h
  have h₁ : (1 : I → K) = a := congrArg (fun p => evaluate p.1 1) h
  exact vector_zero_ne_one (h₀.trans h₁.symm)

private def overwriteAt [DecidableEq I] (i : I) (a b : K) : Factors I K :=
  (fun j => if j = i then constMap b else AffineMap.id K K,
   fun j => if j = i then constMap a else AffineMap.id K K)

private theorem fixed_fiber {S T : Set (I → K)} (h : Covers S T)
    {p q : Factors I K} (hr : fixedRead S T p = fixedRead S T q) : target p = target q := by
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, hv⟩ := h
  have hP {s : I → K} (hs : s ∈ S) (i : I) :
      (target p).1 i (s i) = (target q).1 i (s i) :=
    congrFun (congrFun (congrArg Prod.fst hr) ⟨s,hs⟩) i
  have hQ {t : I → K} (ht : t ∈ T) (i : I) :
      (target p).2 i (t i) = (target q).2 i (t i) :=
    congrFun (congrFun (congrArg Prod.snd hr) ⟨t,ht⟩) i
  have hm (i : I) : (coordinates ((target p).1 i)).1 = (coordinates ((target q).1 i)).1 := by
    rcases hv i with ⟨s,hs,t,ht,hst⟩ | ⟨s,hs,t,ht,hst⟩
    · exact slopes_of_two _ _ hst (hP hs i) (hP ht i)
    · rw [← coordinate_slope p i, ← coordinate_slope q i]
      exact slopes_of_two _ _ hst (hQ hs i) (hQ ht i)
  refine Prod.ext (funext fun i => eq_of_slope_and_value _ _ (x i) (hm i) (hP hx i)) ?_
  refine funext fun i => eq_of_slope_and_value _ _ (y i) ?_ (hQ hy i)
  rw [coordinate_slope p i, coordinate_slope q i, hm i]

private theorem fixed_collision [Nonempty I] {S T : Set (I → K)} (h : ¬ Covers S T) :
    ∃ p q : Factors I K, fixedRead S T p = fixedRead S T q ∧ target p ≠ target q := by
  classical
  by_cases hs : S.Nonempty
  · by_cases ht : T.Nonempty
    · obtain ⟨x,hx⟩ := hs
      obtain ⟨y,hy⟩ := ht
      have hn : ¬ ∀ i,
          (∃ s ∈ S, ∃ t ∈ S, s i ≠ t i) ∨ (∃ s ∈ T, ∃ t ∈ T, s i ≠ t i) :=
        fun hh => h ⟨⟨x,hx⟩,⟨y,hy⟩,hh⟩
      obtain ⟨i, hi⟩ := not_forall.mp hn
      refine ⟨identities, overwriteAt i (x i) (y i), Prod.ext ?_ ?_, ?_⟩
      · funext s j
        have he : s.val i = x i := by
          by_contra hne
          exact hi (Or.inl ⟨s.val,s.property,x,hx,hne⟩)
        by_cases hj : j = i
        · subst j
          simpa [fixedRead, evaluate, target, identities, overwriteAt, constMap] using he
        · simp [fixedRead, evaluate, target, identities, overwriteAt, hj]
      · funext t j
        have he : t.val i = y i := by
          by_contra hne
          exact hi (Or.inr ⟨t.val,t.property,y,hy,hne⟩)
        by_cases hj : j = i
        · subst j
          simpa [fixedRead, evaluate, target, identities, overwriteAt, constMap] using he
        · simp [fixedRead, evaluate, target, identities, overwriteAt, hj]
      · intro heq
        have e₀ : (0 : K) = x i := by
          simpa [target, identities, overwriteAt, constMap] using
            congrArg (fun p : Factors I K => p.1 i 0) heq
        have e₁ : (1 : K) = x i := by
          simpa [target, identities, overwriteAt, constMap] using
            congrArg (fun p : Factors I K => p.1 i 1) heq
        exact zero_ne_one (e₀.trans e₁.symm)
    · refine ⟨constants 0 0, constants 0 1, Prod.ext rfl ?_, ?_⟩
      · exact funext fun t => False.elim (ht ⟨t.val,t.property⟩)
      · exact fun e => vector_zero_ne_one (congrArg (fun p => evaluate p.2 0) e)
  · refine ⟨constants 0 0, constants 1 0, Prod.ext ?_ rfl, ?_⟩
    · exact funext fun s => False.elim (hs ⟨s.val,s.property⟩)
    · exact fun e => vector_zero_ne_one (congrArg (fun p => evaluate p.1 0) e)

/-- Fixed observations recover both compositions exactly when the coordinate
set is empty, or the observations cover both translations and every slope. -/
theorem fixed_recovery_iff (S T : Set (I → K)) :
    (∃ recover : ((S → I → K) × (T → I → K)) → Factors I K,
      target = recover ∘ fixedRead S T) ↔ IsEmpty I ∨ Covers S T := by
  rcases isEmpty_or_nonempty I with hI | hI
  · let _ := hI
    refine ⟨fun _ => Or.inl hI, fun _ => ⟨fun _ => identities, ?_⟩⟩
    exact funext fun _ => Subsingleton.elim _ _
  · let _ := hI
    have crit := (target_recovery_criterion (fixedRead S T)
      (target : Factors I K → Factors I K)).1
    constructor
    · intro h
      right
      by_contra hn
      obtain ⟨p,q,hpq,hnpq⟩ := fixed_collision hn
      exact hnpq (crit.mp h hpq)
    · rintro (he | hc)
      · exact False.elim (he.false hI.some)
      · exact crit.mpr (fun _ _ => fixed_fiber hc)

/-- An evaluation key chooses one order and a point of the coordinate product. -/
abbrev Key (I K : Type*) := Bool × (I → K)

/-- The full response vector for one evaluation key (false means forward). -/
def answer (k : Key I K) (p : Factors I K) : I → K :=
  evaluate (if k.1 then (target p).2 else (target p).1) k.2

/-- A deterministic passive protocol whose responses are complete vectors. -/
abbrev Protocol (I K : Type*) := PassiveProtocol (Key I K) fun _ => I → K

/-- The actual passive transcript records queried keys and full responses. -/
def observe (tree : Protocol I K) (p : Factors I K) : List (Σ _ : Key I K, I → K) :=
  runPassiveProtocol answer tree p

private theorem twoAnswers_collision [Nonempty I] (first next : Key I K) :
    ∃ p q : Factors I K, answer first p = first.2 ∧ answer first q = first.2 ∧
      answer next p = answer next q ∧ target p ≠ target q := by
  rcases first with ⟨b,x⟩
  rcases next with ⟨c,y⟩
  cases b <;> cases c
  · refine ⟨constants x 0, constants x 1, rfl, rfl, rfl, ?_⟩
    exact fun e => vector_zero_ne_one (congrArg (fun p => evaluate p.2 0) e)
  · exact ⟨identities, constants x y, rfl, rfl, rfl, identity_ne_constants x y⟩
  · exact ⟨identities, constants y x, rfl, rfl, rfl, identity_ne_constants y x⟩
  · refine ⟨constants 0 x, constants 1 x, rfl, rfl, rfl, ?_⟩
    exact fun e => vector_zero_ne_one (congrArg (fun p => evaluate p.1 0) e)

private theorem short_collision [Nonempty I] (tree : Protocol I K)
    (budget : ∀ p, (observe tree p).length ≤ 2) :
    ∃ p q : Factors I K, observe tree p = observe tree q ∧ target p ≠ target q := by
  cases tree with
  | stop => exact ⟨identities, constants 0 0, rfl, identity_ne_constants 0 0⟩
  | query first continuation =>
    cases hnext : continuation first.2 with
    | stop =>
      obtain ⟨p,q,hp,hq,_,ht⟩ := twoAnswers_collision first first
      refine ⟨p,q,?_,ht⟩
      simp [observe, runPassiveProtocol, hp,hq,hnext]
    | query next continuation₂ =>
      obtain ⟨p,q,hp,hq,hn,ht⟩ := twoAnswers_collision first next
      have len := budget p
      simp only [observe, runPassiveProtocol, hp, hnext, List.length_cons] at len
      have hstop : continuation₂ (answer next p) = .stop := by
        cases h : continuation₂ (answer next p) with
        | stop => rfl
        | query last continuation₃ =>
          simp [h, runPassiveProtocol] at len
      refine ⟨p,q,?_,ht⟩
      simp [observe, runPassiveProtocol, hp,hq,hnext,← hn,hstop]

private def three : Protocol I K :=
  .query (false, 0) fun _ => .query (false, 1) fun _ => .query (true, 0) fun _ => .stop

private theorem three_covers : Covers ({0,1} : Set (I → K)) ({0} : Set (I → K)) := by
  refine ⟨⟨0,by simp⟩,⟨0,by simp⟩,fun i => Or.inl ⟨0,by simp,1,by simp,?_⟩⟩
  exact zero_ne_one

private theorem three_fiber {p q : Factors I K} (h : observe three p = observe three q) :
    target p = target q := by
  have hv := congrArg (List.map (fun e : Σ _ : Key I K, I → K => e.2)) h
  simp [observe, three, runPassiveProtocol, answer] at hv
  obtain ⟨h0,h1,h2⟩ := hv
  have hr : fixedRead ({0,1} : Set (I → K)) {0} p = fixedRead {0,1} {0} q := by
    refine Prod.ext (funext fun s => ?_) (funext fun t => ?_)
    · have hs : s.val = 0 ∨ s.val = 1 := by simpa only [Set.mem_insert_iff, Set.mem_singleton_iff] using s.property
      rcases hs with he | he <;> simp [fixedRead,he,h0,h1]
    · have ht : t.val = 0 := by simpa only [Set.mem_singleton_iff] using t.property
      simp [fixedRead,ht,h2]
  exact fixed_fiber three_covers hr

/-- With a nonempty coordinate type, three fixed whole-point evaluations
suffice and adaptive protocols need at least three. An empty coordinate type
needs no query. -/
theorem adaptive_budget_iff (n : ℕ) :
    (∃ (tree : Protocol I K) (recover : List (Σ _ : Key I K, I → K) → Factors I K),
      (target : Factors I K → Factors I K) = recover ∘ observe tree ∧
      ∀ p, (observe tree p).length ≤ n) ↔ IsEmpty I ∨ 3 ≤ n := by
  rcases isEmpty_or_nonempty I with hI | hI
  · let _ := hI
    refine ⟨fun _ => Or.inl hI, fun _ => ⟨.stop,fun _ => identities,?_,?_⟩⟩
    · exact funext fun _ => Subsingleton.elim _ _
    · intro p
      simp [observe, runPassiveProtocol]
  · let _ := hI
    constructor
    · rintro ⟨tree,recover,hrec,hbudget⟩
      right
      by_contra hn
      have htwo : ∀ p, (observe tree p).length ≤ 2 := fun p => le_trans (hbudget p) (by omega)
      obtain ⟨p,q,hobs,ht⟩ := short_collision tree htwo
      exact ht (((target_recovery_criterion (observe tree) target).1.mp ⟨recover,hrec⟩) hobs)
    · rintro (he | hn)
      · exact False.elim (he.false hI.some)
      · obtain ⟨recover, hrec⟩ := (target_recovery_criterion (observe (three : Protocol I K))
          target).1.mpr (fun _ _ => three_fiber)
        exact ⟨three,recover,hrec,fun p => by simpa [observe,three,runPassiveProtocol] using hn⟩

end D5.S3.Algebra.FiniteRings.AffineOppositeRecovery
