/- GID: D5/S3/ConceptDynamics/Control/PartialObservationBeliefSafety
   generality: G
   mirror-B: D5/B/S3/ConceptDynamics/Control/PartialObservationBeliefSafety
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Safety under partial observations is hereditary and reaches a fixed horizon within the finite number of safe beliefs. -/

import Init

/- The generic controlled-safe greatest fixed point is already supplied by
   MaximalSafeControllableDomain.maximal_safe_controllable_domain. The local
   postfixed-family lemmas below are private consumed helpers for a direct
   predicate-level proof, not new general fixed-point claims. In this belief
   model action availability does not depend on the belief and transitions
   are deterministic before observation. Empty observation branches are
   ignored; the empty current belief is kept explicit. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.ConceptDynamics.Control.PartialObservationBeliefSafety

universe u v w
variable {S : Type u} {A : Type v} {Y : Type w}

abbrev Belief (S : Type u) := S → Prop
abbrev Family (S : Type u) := Belief S → Prop

def Included (B C : Belief S) : Prop := ∀ s, B s → C s
def FamilyIncluded (P Q : Family S) : Prop := ∀ B, P B → Q B
def NonemptyBelief (B : Belief S) : Prop := ∃ s, B s

def image (step : S → A → S) (a : A) (B : Belief S) : Belief S :=
  fun x => ∃ s, B s ∧ step s a = x

def branch (step : S → A → S) (obs : S → Y)
    (a : A) (y : Y) (B : Belief S) : Belief S :=
  fun x => image step a B x ∧ obs x = y

def operator (step : S → A → S) (obs : S → Y) (K : Belief S)
    (P : Family S) : Family S :=
  fun B => Included B K ∧ ∃ a,
    Included (image step a B) K ∧
    ∀ y, NonemptyBelief (branch step obs a y B) → P (branch step obs a y B)

private theorem image_mono (step : S → A → S) (a : A) {B C : Belief S}
    (h : Included B C) : Included (image step a B) (image step a C) := by
  intro x hx
  obtain ⟨s, hs, he⟩ := hx
  exact ⟨s, h s hs, he⟩

private theorem branch_mono (step : S → A → S) (obs : S → Y) (a : A) (y : Y)
    {B C : Belief S} (h : Included B C) :
    Included (branch step obs a y B) (branch step obs a y C) := by
  intro x hx
  exact ⟨image_mono step a h x hx.1, hx.2⟩

private theorem operator_mono (step : S → A → S) (obs : S → Y) (K : Belief S)
    {P Q : Family S} (h : FamilyIncluded P Q) :
    FamilyIncluded (operator step obs K P) (operator step obs K Q) := by
  intro B hb
  obtain ⟨hK, a, hI, hB⟩ := hb
  exact ⟨hK, a, hI, fun y hn => h _ (hB y hn)⟩

def greatest (step : S → A → S) (obs : S → Y) (K : Belief S) : Family S :=
  fun B => ∃ P : Family S, FamilyIncluded P (operator step obs K P) ∧ P B

private theorem contained_in_greatest (step : S → A → S) (obs : S → Y)
    (K : Belief S) (P : Family S)
    (h : FamilyIncluded P (operator step obs K P)) :
    FamilyIncluded P (greatest step obs K) := by
  intro B hb
  exact ⟨P, h, hb⟩

private theorem greatest_postfixed (step : S → A → S) (obs : S → Y) (K : Belief S) :
    FamilyIncluded (greatest step obs K) (operator step obs K (greatest step obs K)) := by
  intro B h
  obtain ⟨P, hp, hB⟩ := h
  exact operator_mono step obs K (fun C hc => ⟨P, hp, hc⟩) B (hp B hB)

private def downward (P : Family S) : Family S :=
  fun B => ∃ C, Included B C ∧ P C

private theorem downward_postfixed (step : S → A → S) (obs : S → Y) (K : Belief S)
    (P : Family S) (h : FamilyIncluded P (operator step obs K P)) :
    FamilyIncluded (downward P) (operator step obs K (downward P)) := by
  intro B hb
  obtain ⟨C, hBC, hC⟩ := hb
  obtain ⟨hCK, a, haK, hnext⟩ := h C hC
  refine ⟨fun s hs => hCK s (hBC s hs), a,
    fun s hs => haK s (image_mono step a hBC s hs), ?_⟩
  intro y hne
  obtain ⟨s, hs⟩ := hne
  have hi := branch_mono step obs a y hBC
  exact ⟨branch step obs a y C, hi, hnext y ⟨s, hi s hs⟩⟩

/-- A smaller belief inherits indefinite viability from a larger belief. -/
theorem greatest_downward_closed (step : S → A → S) (obs : S → Y)
    (K : Belief S) {B C : Belief S} (hBC : Included B C)
    (hC : greatest step obs K C) : greatest step obs K B := by
  obtain ⟨P, hp, hc⟩ := hC
  exact ⟨downward P, downward_postfixed step obs K P hp, C, hBC, hc⟩

def horizon (step : S → A → S) (obs : S → Y) (K : Belief S) :
    Nat → Family S
  | 0 => fun B => Included B K
  | n+1 => operator step obs K (horizon step obs K n)

private theorem greatest_survives_every_horizon (step : S → A → S) (obs : S → Y)
    (K : Belief S) (n : Nat) :
    FamilyIncluded (greatest step obs K) (horizon step obs K n) := by
  induction n with
  | zero =>
    intro B hb
    exact (greatest_postfixed step obs K B hb).1
  | succ n ih =>
    intro B hb
    exact operator_mono step obs K ih B (greatest_postfixed step obs K B hb)

private theorem horizon_descending (step : S → A → S) (obs : S → Y)
    (K : Belief S) (n : Nat) :
    FamilyIncluded (horizon step obs K (n+1)) (horizon step obs K n) := by
  induction n with
  | zero =>
    intro B hb
    exact hb.1
  | succ n ih =>
    exact operator_mono step obs K ih

private theorem greatest_eq_stabilized_horizon (step : S → A → S) (obs : S → Y)
    (K : Belief S) (n : Nat)
    (h : FamilyIncluded (horizon step obs K n) (horizon step obs K (n+1)))
    (B : Belief S) : greatest step obs K B ↔ horizon step obs K n B := by
  exact ⟨greatest_survives_every_horizon step obs K n B,
    contained_in_greatest step obs K (horizon step obs K n) h B⟩

/-- The empty belief is viable exactly when an action exists. -/
theorem greatest_empty_iff_nonempty_action (step : S → A → S) (obs : S → Y)
    (K : Belief S) : greatest step obs K (fun _ => False) ↔ Nonempty A := by
  constructor
  · intro h
    obtain ⟨_, a, _, _⟩ := greatest_postfixed step obs K _ h
    exact ⟨a⟩
  · rintro ⟨a⟩
    let P : Family S := fun B => ∀ s, ¬ B s
    have hP : FamilyIncluded P (operator step obs K P) := by
      intro B hb
      refine ⟨fun s hs => False.elim (hb s hs), a, ?_, ?_⟩
      · intro s hs
        obtain ⟨t, ht, _⟩ := hs
        exact False.elim (hb t ht)
      · intro y hn
        obtain ⟨s, ⟨t, ht, _⟩, _⟩ := hn
        exact False.elim (hb t ht)
    exact ⟨P, hP, fun _ hf => hf⟩

/-- Every bounded safety horizon is hereditary under inclusion of beliefs. -/
theorem horizon_downward_closed (step : S → A → S) (obs : S → Y)
    (K : Belief S) (n : Nat) {B C : Belief S} (hBC : Included B C)
    (hC : horizon step obs K n C) : horizon step obs K n B := by
  induction n generalizing B C with
  | zero => exact fun s hs => hC s (hBC s hs)
  | succ n ih =>
    obtain ⟨hCK, a, haK, hnext⟩ := hC
    refine ⟨fun s hs => hCK s (hBC s hs), a,
      fun s hs => haK s (image_mono step a hBC s hs), ?_⟩
    intro y hn
    obtain ⟨s, hs⟩ := hn
    have hi := branch_mono step obs a y hBC
    exact ih hi (hnext y ⟨s, hi s hs⟩)

private theorem countP_strict_of_witness {T : Type u} (xs : List T)
    (p q : T → Bool) (hm : ∀ x ∈ xs, p x = true → q x = true)
    (w : T) (hw : w ∈ xs) (hp : p w = false) (hq : q w = true) :
    xs.countP p < xs.countP q := by
  induction xs with
  | nil => simp at hw
  | cons a rest ih =>
    rw [List.countP_cons, List.countP_cons]
    have htail : ∀ x ∈ rest, p x = true → q x = true :=
      fun x hx => hm x (List.mem_cons.mpr (Or.inr hx))
    rcases List.mem_cons.mp hw with h | h
    · subst a
      simp [hp, hq]
      have hh := List.countP_mono_left htail
      omega
    · have hlt := ih htail h
      have ha := hm a (List.mem_cons.mpr (Or.inl rfl))
      cases hpa : p a <;> cases hqa : q a <;> simp_all <;> omega

private theorem finite_enumerated_horizon_stabilizes (step : S → A → S) (obs : S → Y)
    (K : Belief S) (enumeration : List (Belief S))
    (covers : ∀ B, Included B K → B ∈ enumeration) :
    ∃ n ≤ enumeration.length, ∀ B,
      greatest step obs K B ↔ horizon step obs K n B := by
  classical
  let count : Nat → Nat := fun n => enumeration.countP
    (fun B => decide (horizon step obs K n B))
  have count_lt : ∀ n, ¬ FamilyIncluded (horizon step obs K n)
      (horizon step obs K (n+1)) → count (n+1) < count n := by
    intro n h
    have hw : ∃ B, horizon step obs K n B ∧ ¬ horizon step obs K (n+1) B := by
      apply Classical.byContradiction
      intro hn
      apply h
      intro B hb
      apply Classical.byContradiction
      intro hnext
      exact hn ⟨B, hb, hnext⟩
    obtain ⟨B, hb, hnext⟩ := hw
    have hk : Included B K := by
      cases n with
      | zero => exact hb
      | succ n => exact hb.1
    exact countP_strict_of_witness enumeration _ _
      (fun C _ hc => decide_eq_true
        (horizon_descending step obs K n C (of_decide_eq_true hc)))
      B (covers B hk) (decide_eq_false hnext) (decide_eq_true hb)
  apply Classical.byContradiction
  intro hn
  have strict : ∀ n ≤ enumeration.length, count (n+1) < count n := by
    intro n hbound
    apply count_lt
    intro hpost
    exact hn ⟨n, hbound, greatest_eq_stabilized_horizon step obs K n hpost⟩
  have bound : ∀ n ≤ enumeration.length + 1, count n + n ≤ enumeration.length := by
    intro n
    induction n with
    | zero =>
      intro _
      simp only [Nat.add_zero]
      exact List.countP_le_length
    | succ n ih =>
      intro hn'
      have hprev := ih (by omega)
      have hdrop := strict n (by omega)
      omega
  have impossible := bound (enumeration.length + 1) (by omega)
  omega

private def enumerateBeliefs : List S → List (Belief S)
  | [] => [fun _ => False]
  | a :: tail =>
    let old := enumerateBeliefs tail
    old ++ old.map (fun B s => s = a ∨ B s)

private theorem enumerateBeliefs_length (xs : List S) :
    (enumerateBeliefs xs).length = 2 ^ xs.length := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp [enumerateBeliefs, ih, Nat.pow_succ, Nat.mul_two]

private theorem enumerateBeliefs_covers (xs : List S) (B : Belief S)
    (h : ∀ s, B s → s ∈ xs) : B ∈ enumerateBeliefs xs := by
  classical
  induction xs generalizing B with
  | nil =>
    have heq : B = (fun _ => False) := by
      funext s
      apply propext
      exact ⟨fun hb => by simpa using h s hb, False.elim⟩
    simp [enumerateBeliefs, heq]
  | cons a xs ih =>
    let C : Belief S := fun s => B s ∧ s ∈ xs
    have hc : C ∈ enumerateBeliefs xs := ih C (fun s hs => hs.2)
    by_cases ha : B a
    · have heq : B = (fun s => s = a ∨ C s) := by
        funext s
        apply propext
        constructor
        · intro hb
          rcases List.mem_cons.mp (h s hb) with he | hm
          · exact Or.inl he
          · exact Or.inr ⟨hb, hm⟩
        · intro hb
          rcases hb with he | hh
          · subst s
            exact ha
          · exact hh.1
      exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨C, hc, heq.symm⟩))
    · have heq : B = C := by
        funext s
        apply propext
        constructor
        · intro hb
          rcases List.mem_cons.mp (h s hb) with he | hm
          · subst s
            exact False.elim (ha hb)
          · exact ⟨hb, hm⟩
        · exact fun hc => hc.1
      exact List.mem_append.mpr (Or.inl (heq ▸ hc))

/-- Pure finite enumeration budget; each new state doubles the choices. -/
def beliefBudget : List S → Nat
  | [] => 1
  | _ :: xs => beliefBudget xs + beliefBudget xs

private theorem beliefBudget_eq_pow (xs : List S) : beliefBudget xs = 2 ^ xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [beliefBudget, List.length_cons, Nat.pow_succ, ih]
    omega

/-- A complete list of safe states of length m bounds the stabilization horizon by 2^m. -/
theorem finite_safe_state_horizon_bound (step : S → A → S) (obs : S → Y)
    (K : Belief S) (safeStates : List S) (covers : ∀ s, K s → s ∈ safeStates) :
    ∃ n ≤ beliefBudget safeStates, ∀ B,
      greatest step obs K B ↔ horizon step obs K n B := by
  have allBeliefs : ∀ B, Included B K → B ∈ enumerateBeliefs safeStates :=
    fun B h => enumerateBeliefs_covers safeStates B (fun s hs => covers s (h s hs))
  obtain ⟨n, hn, h⟩ := finite_enumerated_horizon_stabilizes step obs K
    (enumerateBeliefs safeStates) allBeliefs
  exact ⟨n, (beliefBudget_eq_pow safeStates).symm ▸ (enumerateBeliefs_length safeStates ▸ hn), h⟩

#print axioms finite_safe_state_horizon_bound
#print axioms greatest_empty_iff_nonempty_action
#print axioms horizon_downward_closed
#print axioms greatest_downward_closed
end D5.S3.ConceptDynamics.Control.PartialObservationBeliefSafety


