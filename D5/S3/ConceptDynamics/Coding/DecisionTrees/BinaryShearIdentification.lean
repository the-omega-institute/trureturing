/- GID: D5/S3/ConceptDynamics/Coding/DecisionTrees/BinaryShearIdentification
   generality: G
   mirror-B: D5/B/S3/ConceptDynamics/Coding/DecisionTrees/BinaryShearIdentification
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Fixed and adaptive identification of translations with at most one binary shear. -/

import D5.S3.ConceptDynamics.Experiment.PassiveAdaptiveTranscriptUpperBound
import D5.S3.ConceptDynamics.Restoration.TargetRecoveryCriterion
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic

set_option autoImplicit false

open D5.S3.ConceptDynamics.Experiment.PassiveAdaptiveTranscriptUpperBound

namespace D5.S3.ConceptDynamics.Coding.DecisionTrees.BinaryShearIdentification

noncomputable section

open scoped Classical

private theorem branch {X Y W : Type*} {read : X → W → Y} {x : X}
    {next : Y → PassiveProtocol X (fun _ => Y)} {A : Set W} {k : ℕ} {r : Y}
    (hlen : ∀ u ∈ A, (runPassiveProtocol read (.query x next) u).length ≤ k + 1)
    (hinj : Set.InjOn (runPassiveProtocol read (.query x next)) A) :
    (∀ u ∈ A ∩ {u | read x u = r}, (runPassiveProtocol read (next r) u).length ≤ k) ∧
      Set.InjOn (runPassiveProtocol read (next r)) (A ∩ {u | read x u = r}) := by
  constructor
  · rintro u ⟨hu, hr⟩
    change read x u = r at hr
    simpa [runPassiveProtocol, hr] using hlen u hu
  · rintro u ⟨hu, hur⟩ v ⟨hv, hvr⟩ he
    change read x u = r at hur
    change read x v = r at hvr
    apply hinj hu hv
    simp [runPassiveProtocol, hur, hvr, he]

private theorem binary_capacity {X Y W : Type*}
    (read : X → W → Y) (answer : X → Bool → Y)
    (P : PassiveProtocol X (fun _ => Y)) (A : Finset W) (k : ℕ)
    (hans : ∀ x u, u ∈ A → ∃ b, read x u = answer x b)
    (hlen : ∀ u ∈ A, (runPassiveProtocol read P u).length ≤ k)
    (hinj : Set.InjOn (runPassiveProtocol read P) (A : Set W)) :
    A.card ≤ 2 ^ k := by
  classical
  induction k generalizing P A with
  | zero =>
    apply Finset.card_le_one.mpr
    intro a ha b hb
    apply hinj ha hb
    exact (List.length_eq_zero_iff.mp (Nat.le_zero.mp (hlen a ha))).trans
      (List.length_eq_zero_iff.mp (Nat.le_zero.mp (hlen b hb))).symm
  | succ k ih =>
    cases P with
    | stop =>
      exact (Finset.card_le_one.mpr fun a ha b hb => hinj ha hb rfl).trans
        (Nat.one_le_pow _ _ (by decide))
    | query x next =>
      let A₀ := A.filter fun u => read x u = answer x false
      let A₁ := A.filter fun u => read x u ≠ answer x false
      have h₀ (u : W) (hu : u ∈ A₀) : u ∈ (A : Set W) ∩ {u | read x u = answer x false} :=
        Finset.mem_filter.mp hu
      have h₁ (u : W) (hu : u ∈ A₁) : u ∈ (A : Set W) ∩ {u | read x u = answer x true} := by
        obtain ⟨hu, hf⟩ := Finset.mem_filter.mp hu
        refine ⟨hu, ?_⟩
        obtain ⟨b, hb⟩ := hans x u hu
        cases b
        · exact False.elim (hf hb)
        · exact hb
      have hbranch₀ := branch (k := k) (r := answer x false) hlen hinj
      have hbranch₁ := branch (k := k) (r := answer x true) hlen hinj
      have bound₀ := ih (next (answer x false)) A₀ (fun y u hu => hans y u (h₀ u hu).1)
        (fun u hu => hbranch₀.1 u (h₀ u hu)) (fun _ hu _ hv => hbranch₀.2 (h₀ _ hu) (h₀ _ hv))
      have bound₁ := ih (next (answer x true)) A₁ (fun y u hu => hans y u (h₁ u hu).1)
        (fun u hu => hbranch₁.1 u (h₁ u hu)) (fun _ hu _ hv => hbranch₁.2 (h₁ _ hu) (h₁ _ hv))
      rw [← Finset.card_filter_add_card_filter_not (s := A) (fun u => read x u = answer x false),
        pow_succ, Nat.mul_two]
      exact Nat.add_le_add bound₀ bound₁

variable {I : Type*}

/-- The binary state space on the coordinate type. -/
abbrev State (I : Type*) := I → Bool

/-- The modified coordinate and the distinct source coordinate, in that order. -/
abbrev Edge (I : Type*) := {e : I × I // e.1 ≠ e.2}

private def extra (e : Option (Edge I)) (x : State I) (i : I) : Bool :=
  match e with
  | none => false
  | some j => if i = j.val.1 then x j.val.2 else false

/-- A translation, optionally with one off-diagonal coordinate addition. -/
def evaluate (shift : State I) (e : Option (Edge I)) (x : State I) : State I :=
  fun i => (x i ^^ shift i) ^^ extra e x i

/-- The promised input-output functions. -/
def Model (I : Type*) :=
  {f : State I → State I // ∃ (b : State I) (e : Option (Edge I)), evaluate b e = f}

/-- A passive protocol whose queries and answers are whole points. -/
abbrev Protocol (I : Type*) := PassiveProtocol (State I) (fun _ => State I)

/-- The actual experiment and answer list for a promised map. -/
def transcript (P : Protocol I) (f : Model I) :
    List (Sigma (fun _ : State I => State I)) :=
  runPassiveProtocol (fun x g => g.val x) P f

private def bitPoint (i : I) : State I :=
  fun j => decide (j = i)

private def reply (i : I) (x : State I) (b : Bool) : State I :=
  fun k => if k = i then x k ^^ b else x k

private def signature (a x : State I) (s : Option I) : Bool :=
  s.elim false (fun j => x j ^^ a j)

private def family (a : State I) (i : I)
    (s : Option {j : I // j ≠ i}) : Model I :=
  ⟨fun x => reply i x (signature a x (s.map Subtype.val)), by
    cases s with
    | none =>
      refine ⟨(fun _ => false), none, ?_⟩
      funext x k
      simp [evaluate, extra, reply, signature]
    | some j =>
      refine ⟨(fun k => if k = i then a j.val else false),
        some ⟨(i,j.val), j.property.symm⟩, ?_⟩
      funext x k
      by_cases h : k = i
      · simp only [evaluate, extra, reply, signature, h, ite_true, Option.map_some, Option.elim_some]
        cases x i <;> cases a j.val <;> cases x j.val <;> rfl
      · simp [evaluate, extra, reply, h]⟩

private theorem reply_injective (i : I) (x : State I) :
    Function.Injective (reply i x) := by
  intro a b h
  have h' := congrFun h i
  simp only [reply, ite_true] at h'
  cases x i <;> cases a <;> cases b <;> simp_all

private theorem signature_ne (a : State I) {s t : Option I} (h : s ≠ t) :
    ∃ x, signature a x s ≠ signature a x t := by
  cases s with
  | none =>
    cases t with
    | none => contradiction
    | some j =>
      refine ⟨fun k => a k ^^ bitPoint j k, ?_⟩
      simp [signature, bitPoint]
  | some j =>
    cases t with
    | none =>
      refine ⟨fun k => a k ^^ bitPoint j k, ?_⟩
      simp [signature, bitPoint]
    | some l =>
      have hne : l ≠ j := fun he => h (congrArg some he.symm)
      refine ⟨fun k => a k ^^ bitPoint j k, ?_⟩
      simp [signature, bitPoint, hne]

private theorem family_injective (a : State I) (i : I) :
    Function.Injective (family a i) := by
  intro s t h
  apply Option.map_injective (f := Subtype.val) Subtype.val_injective
  by_contra hn
  obtain ⟨x,hx⟩ := signature_ne a hn
  exact hx (reply_injective i x (congrFun (congrArg Subtype.val h) x))

private theorem family_at_anchor (a : State I) (i : I)
    (s : Option {j : I // j ≠ i}) : (family a i s).val a = a := by
  funext k
  cases s <;> simp [family, reply, signature]

private theorem source_card [Fintype I] (i : I) :
    Fintype.card (Option {j : I // j ≠ i}) = Fintype.card I := by
  rw [Fintype.card_option, Fintype.card_subtype]
  simp only [Finset.filter_ne']
  have hm : i ∈ (Finset.univ : Finset I) := Finset.mem_univ i
  simpa [Nat.add_comm] using Finset.card_erase_add_one hm


private def sourceEmbedding (i : I) : Option {j : I // j ≠ i} ↪ Option I :=
  ⟨Option.map Subtype.val, Option.map_injective Subtype.val_injective⟩

private theorem sourceEmbedding_range [Fintype I] (i : I) :
    Finset.univ.map (sourceEmbedding i) = Finset.univ.erase (some i) := by
  ext s
  simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_erase]
  constructor
  · rintro ⟨u,hu⟩
    refine ⟨?_, trivial⟩
    intro h
    cases u with
    | none => have := hu.trans h; simp [sourceEmbedding] at this
    | some j =>
      apply j.property
      exact Option.some.inj (hu.trans h)
  · rintro ⟨hu,_⟩
    cases s with
    | none => exact ⟨none,rfl⟩
    | some j => exact ⟨some ⟨j,fun h => hu (congrArg some h)⟩,rfl⟩

private theorem run_map {X Y W Z : Type*} (read : X → W → Y) (g : Z → W)
    (P : PassiveProtocol X (fun _ => Y)) (u : Z) :
    runPassiveProtocol (fun x z => read x (g z)) P u = runPassiveProtocol read P (g u) := by
  induction P with
  | stop => rfl
  | query x next ih =>
    simp only [runPassiveProtocol, ih]

private theorem family_run (a : State I) (i : I)
    (P : Protocol I) (u : Option {j : I // j ≠ i}) :
    runPassiveProtocol (fun x s => (family a i s).val x) P u = transcript P (family a i u) :=
  run_map (fun x (f : Model I) => f.val x) (family a i) P u

private theorem after_anchor [Fintype I] (a x : State I)
    (next : State I → Protocol I) (k : ℕ) (hI : 3 ≤ Fintype.card I)
    (hlen : ∀ i s, (transcript (.query x next) (family a i s)).length ≤ k + 1)
    (hinj : ∀ i, Function.Injective (transcript (.query x next) ∘ family a i)) :
    Fintype.card I < 2 ^ (k + 1) := by
  classical
  let G (b : Bool) := (Finset.univ : Finset (Option I)).filter
    fun s => signature a x s = b
  have bound (i : I) (b : Bool) :
      ((G b).erase (some i)).card ≤ 2 ^ k := by
    let A := (Finset.univ : Finset (Option {j : I // j ≠ i})).filter
      (fun s => signature a x (sourceEmbedding i s) = b)
    let read (y : State I) (s : Option {j : I // j ≠ i}) := (family a i s).val y
    have h1 (s : Option {j : I // j ≠ i}) (hs : s ∈ A) :
        read x s = reply i x b := by
      have he := (Finset.mem_filter.mp hs).2
      exact congrArg (reply i x) he
    have hh := branch (r := reply i x b) (A := Set.univ)
      (read := read) (x := x) (next := next) (k := k)
      (fun s _ => by simpa [read, family_run] using hlen i s)
      (fun _ _ _ _ he => hinj i (by simpa [read, family_run] using he))
    have hc := binary_capacity read (reply i) (next (reply i x b)) A k
      (fun y s _ => ⟨signature a y (sourceEmbedding i s), rfl⟩)
      (fun s hs => hh.1 s ⟨trivial,h1 s hs⟩)
      (fun s hs t ht => hh.2 ⟨trivial,h1 s hs⟩ ⟨trivial,h1 t ht⟩)
    have hm : A.map (sourceEmbedding i) = (G b).erase (some i) := by
      rw [← Finset.filter_erase, ← sourceEmbedding_range i, Finset.filter_map]
      rfl
    rwa [← hm, Finset.card_map]
  have htotal : (G false).card + (G true).card = Fintype.card I + 1 := by
    rw [← Fintype.card_option]
    change (G false).card + (G true).card = (Finset.univ : Finset (Option I)).card
    rw [← Finset.card_filter_add_card_filter_not
      (s := Finset.univ) (p := fun s => signature a x s = false)]
    have he : G true = Finset.univ.filter (fun s : Option I => ¬ signature a x s = false) := by
      ext s
      simp [G]
    rw [he]
  have hpow : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ (by decide)
  have any : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have trial (b : Bool) : (G b).card ≤ 2 ^ k ∨
      ((G b).card ≤ 2 ^ k + 1 ∧ ∀ i : I, some i ∈ G b) := by
    by_cases h : ∃ i : I, some i ∉ G b
    · obtain ⟨i,hi⟩ := h
      exact Or.inl (by simpa [Finset.erase_eq_of_notMem hi] using bound i b)
    · have hall : ∀ i : I, some i ∈ G b := by push Not at h; exact h
      obtain ⟨i⟩ := any
      exact Or.inr ⟨by
        have hc := Finset.card_erase_add_one (hall i)
        have hb := bound i b
        omega, hall⟩
  have sole (b : Bool) (hall : ∀ i : I, some i ∈ G b) : (G (!b)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    have onlyNone (s : Option I) (hs : s ∈ G (!b)) : s = none := by
      cases s with
      | none => rfl
      | some i =>
        have h₁ := (Finset.mem_filter.mp hs).2
        have h₂ := (Finset.mem_filter.mp (hall i)).2
        cases b <;> simp_all
    intro s hs t ht
    exact (onlyNone s hs).trans (onlyNone t ht).symm
  rw [pow_succ, Nat.mul_two]
  rcases trial false with hf | ⟨hf,haf⟩
  · rcases trial true with ht | ⟨ht,hat⟩
    · omega
    · have hl := sole true hat
      change (G false).card ≤ 1 at hl
      omega
  · have hl := sole false haf
    change (G true).card ≤ 1 at hl
    omega


private theorem trivial_transcript_impossible [Fintype I]
    (hI : 3 ≤ Fintype.card I) (P : Protocol I)
    (hlen : ∀ f : Model I, (transcript P f).length = 0)
    (hinj : Function.Injective (transcript P)) : False := by
  classical
  let i : I := Classical.choice (Fintype.card_pos_iff.mp (by omega))
  let a : State I := fun _ => false
  let read (x : State I) (s : Option {j : I // j ≠ i}) := (family a i s).val x
  have h := binary_capacity read (reply i) P Finset.univ 0
    (fun x s _ => ⟨signature a x (sourceEmbedding i s),rfl⟩)
    (fun s _ => by simpa [read, family_run] using hlen (family a i s))
    (fun _ _ _ _ e => family_injective a i (hinj (by
      simpa [read, family_run] using e)))
  simp only [Finset.card_univ, source_card, pow_zero] at h
  omega

private theorem adaptive_lower [Fintype I] (hI : 3 ≤ Fintype.card I)
    (m : ℕ) (P : Protocol I) (hlen : ∀ f : Model I, (transcript P f).length ≤ m)
    (hinj : Function.Injective (transcript P)) :
    Fintype.card I < 2 ^ (m - 1) := by
  classical
  let i₀ : I := Classical.choice (Fintype.card_pos_iff.mp (by omega))
  cases m with
  | zero =>
    exact False.elim (trivial_transcript_impossible hI P (fun f => Nat.le_zero.mp (hlen f)) hinj)
  | succ m =>
    cases P with
    | stop =>
      exact False.elim (trivial_transcript_impossible hI .stop (fun _ => rfl) hinj)
    | query a next =>
      have hf (i : I) (s : Option {j : I // j ≠ i}) :
          (transcript (next a) (family a i s)).length ≤ m := by
        simpa [transcript, runPassiveProtocol, family_at_anchor] using hlen (family a i s)
      have hi (i : I) : Function.Injective (transcript (next a) ∘ family a i) := by
        intro s t he
        apply family_injective a i
        apply hinj
        simpa [transcript, runPassiveProtocol, family_at_anchor] using he
      generalize h : next a = Q at hf hi
      cases Q with
      | stop =>
        let read (x : State I) (s : Option {j : I // j ≠ i₀}) := (family a i₀ s).val x
        have hc := binary_capacity read (reply i₀) .stop Finset.univ 0
          (fun x s _ => ⟨signature a x (sourceEmbedding i₀ s), rfl⟩)
          (fun _ _ => by simp [runPassiveProtocol])
          (fun _ _ _ _ e => hi i₀ e)
        simp only [Finset.card_univ, source_card, pow_zero] at hc
        omega
      | query x next =>
        cases m with
        | zero =>
          have he := hf i₀ none
          simp [transcript, runPassiveProtocol] at he
        | succ k =>
          exact after_anchor a x next k hI hf hi


private def sourceAt (e : Option (Edge I)) (i : I) : Option I :=
  e.bind fun edge => if i = edge.val.1 then some edge.val.2 else none

private theorem extra_signature (a x : State I) (e : Option (Edge I)) (i : I) :
    (extra e x i ^^ extra e a i) = signature a x (sourceAt e i) := by
  cases e with
  | none => rfl
  | some edge =>
    by_cases h : i = edge.val.1 <;> simp [extra, sourceAt, signature, h]

private theorem eval_compare {a : State I} {b c : State I}
    {e f : Option (Edge I)} (ha : evaluate b e a = evaluate c f a) (x : State I) :
    evaluate b e x = evaluate c f x ↔
      ∀ i, signature a x (sourceAt e i) = signature a x (sourceAt f i) := by
  simp only [← extra_signature a x e, ← extra_signature a x f]
  rw [funext_iff] at ha ⊢
  constructor <;> intro h i <;> have hi := h i <;> have hai := ha i <;>
    simp only [evaluate] at hi hai ⊢ <;>
    revert hi hai <;> cases a i <;> cases x i <;> cases b i <;> cases c i <;>
    cases extra e a i <;> cases extra f a i <;>
    cases extra e x i <;> cases extra f x i <;> decide

private theorem exists_target [Fintype I] (hI : 3 ≤ Fintype.card I) (s t : Option I) :
    ∃ i : I, some i ≠ s ∧ some i ≠ t := by
  classical
  let E : Finset (Option I) := {none,s,t}
  have hc : E.card ≤ 3 := by
    calc
      E.card ≤ ({s,t} : Finset (Option I)).card + 1 := Finset.card_insert_le _ _
      _ ≤ 2 + 1 := Nat.add_le_add_right (Finset.card_le_two) _
  have hproper : E ⊂ Finset.univ := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, ?_⟩
    intro h
    rw [h, Finset.card_univ, Fintype.card_option] at hc
    omega
  obtain ⟨v,hv,hv'⟩ := Finset.exists_of_ssubset hproper
  cases v with
  | none => exact False.elim (hv' (by simp [E]))
  | some i => exact ⟨i,fun h => hv' (by simp [E,h]),fun h => hv' (by simp [E,h])⟩

private def recode (i : I) (s : Option I) (hs : some i ≠ s) : Option {j : I // j ≠ i} :=
  match s with
  | none => none
  | some j => some ⟨j,fun h => hs (congrArg some h.symm)⟩

private theorem recode_map (i : I) (s : Option I) (hs : some i ≠ s) :
    (recode i s hs).map Subtype.val = s := by
  cases s <;> rfl

private theorem fixed_signature [Fintype I] (hI : 3 ≤ Fintype.card I)
    (S : Set (State I)) (a q : State I) (ha : a ∈ S) :
    (∀ f g : Model I, S.EqOn f.val g.val → f.val q = g.val q) ↔
      ∀ s t : Option I, (∀ x ∈ S, signature a x s = signature a x t) →
        signature a q s = signature a q t := by
  constructor
  · intro h s t he
    obtain ⟨i,hi,hj⟩ := exists_target hI s t
    let f := family a i (recode i s hi)
    let g := family a i (recode i t hj)
    have hf (x : State I) : f.val x = reply i x (signature a x s) := by
      change reply i x (signature a x ((recode i s hi).map Subtype.val)) = _
      rw [recode_map]
    have hg (x : State I) : g.val x = reply i x (signature a x t) := by
      change reply i x (signature a x ((recode i t hj).map Subtype.val)) = _
      rw [recode_map]
    have hh := h f g (fun x hx => by rw [hf,hg,he x hx])
    rw [hf,hg] at hh
    exact reply_injective i q hh
  · intro h f g he
    obtain ⟨b,eb,hb⟩ := f.property
    obtain ⟨c,ec,hc⟩ := g.property
    have hS (x : State I) (hx : x ∈ S) :
        evaluate b eb x = evaluate c ec x := by
      rw [hb,hc]
      exact he hx
    rw [← hb,← hc,eval_compare (hS a ha)]
    intro i
    exact h _ _ (fun x hx => (eval_compare (hS a ha) x).mp (hS x hx) i)

/-- All evaluations at the fixed sample. -/
def Observations (S : Set (State I)) (f : Model I) : S → State I :=
  fun x => f.val x.val

private theorem model_nonempty : Nonempty (Model I) :=
  ⟨⟨evaluate (fun _ => false) none, ⟨_,_,rfl⟩⟩⟩

private theorem xor_eq_iff (x y a b : Bool) :
    (x ^^ a) = (y ^^ b) ↔ (x ^^ y) = (a ^^ b) := by
  cases x <;> cases y <;> cases a <;> cases b <;> decide

/-- Recoverability of one query from all fixed-sample evaluations. -/
theorem fixed_output_iff [Fintype I] (hI : 3 ≤ Fintype.card I)
    (S : Set (State I)) (a q : State I) (ha : a ∈ S) :
    (∃ recover : (S → State I) → State I,
      (fun f : Model I => f.val q) = recover ∘ Observations S) ↔
      (∀ i, (∀ x ∈ S, x i = a i) → q i = a i) ∧
      (∀ i j, (∀ x ∈ S, (x i ^^ x j) = (a i ^^ a j)) →
        (q i ^^ q j) = (a i ^^ a j)) := by
  let inst := model_nonempty (I := I)
  open D5.S3.ConceptDynamics.Restoration.TargetRecoveryCriterion in
  refine (target_recovery_criterion (Observations S) (fun f : Model I => f.val q)).1.trans ?_
  have aux : (∀ ⦃f g : Model I⦄, Observations S f = Observations S g → f.val q = g.val q) ↔
      ∀ f g : Model I, S.EqOn f.val g.val → f.val q = g.val q := by
    constructor
    · intro h f g he
      exact h (funext fun x => he x.property)
    · intro h f g he
      exact h f g (fun x hx => congrFun he ⟨x,hx⟩)
  rw [aux, fixed_signature hI S a q ha]
  constructor
  · intro h
    constructor
    · intro i hi
      have hh := h (some i) none (fun x hx => by simp [signature, hi x hx])
      simpa [signature] using hh
    · intro i j hij
      apply (xor_eq_iff _ _ _ _).mp
      exact h (some i) (some j) (fun x hx => (xor_eq_iff _ _ _ _).mpr (hij x hx))
  · rintro ⟨h1,h2⟩ s t he
    cases s with
    | none =>
      cases t with
      | none => rfl
      | some j =>
        have hj := h1 j (fun x hx => by simpa [signature] using (he x hx).symm)
        simp [signature, hj]
    | some i =>
      cases t with
      | none =>
        have hi := h1 i (fun x hx => by simpa [signature] using he x hx)
        simp [signature, hi]
      | some j => exact (xor_eq_iff _ _ _ _).mpr (h2 i j (fun x hx =>
          (xor_eq_iff _ _ _ _).mp (he x hx)))


/-- Fixed samples identify the map exactly when their normalized columns distinguish all sources and the zero column. -/
theorem fixed_identifiability_iff [Fintype I] (hI : 3 ≤ Fintype.card I)
    (S : Set (State I)) (a : State I) (ha : a ∈ S) :
    Function.Injective (Observations S) ↔
      (∀ i, ∃ x ∈ S, x i ≠ a i) ∧
      (∀ i j, i ≠ j → ∃ x ∈ S, (x i ^^ x j) ≠ (a i ^^ a j)) := by
  classical
  have equivalence :
      Function.Injective (Observations S) ↔
        Function.Injective (fun s : Option I => fun x : S => signature a x.val s) := by
    constructor
    · intro h s t he
      by_contra hn
      obtain ⟨q,hq⟩ := signature_ne a hn
      apply hq
      apply (fixed_signature hI S a q ha).mp
        (fun f g hfg => congrArg (fun u : Model I => u.val q) (h (funext fun x => hfg x.property)))
      exact fun x hx => congrFun he ⟨x,hx⟩
    · intro h f g he
      apply Subtype.ext
      funext q
      apply (fixed_signature hI S a q ha).mpr _ f g
        (fun x hx => congrFun he ⟨x,hx⟩)
      intro s t hs
      rw [h (funext fun x => hs x.val x.property)]
  rw [equivalence]
  constructor
  · intro h
    constructor
    · intro i
      by_contra! H
      exact Option.some_ne_none i (h (funext fun x => by simp [signature,H x.val x.property]))
    · intro i j hij
      by_contra! H
      apply hij
      apply Option.some.inj
      exact h (funext fun x => (xor_eq_iff _ _ _ _).mpr (H x.val x.property))
  · rintro ⟨hc,hp⟩ s t he
    cases s with
    | none =>
      cases t with
      | none => rfl
      | some j =>
        obtain ⟨x,hx,hxj⟩ := hc j
        have hh := (congrFun he ⟨x,hx⟩).symm
        exact False.elim (hxj (by simpa [signature] using hh))
    | some i =>
      cases t with
      | none =>
        obtain ⟨x,hx,hxi⟩ := hc i
        have hh := congrFun he ⟨x,hx⟩
        exact False.elim (hxi (by simpa [signature] using hh))
      | some j =>
        congr 1
        by_contra hij
        obtain ⟨x,hx,hn⟩ := hp i j hij
        exact hn ((xor_eq_iff _ _ _ _).mp (congrFun he ⟨x,hx⟩))

/-- Query a fixed list of points in order. -/
def fixed (xs : List (State I)) : Protocol I :=
  match xs with
  | [] => .stop
  | x :: rest => .query x (fun _ => fixed rest)

private theorem fixed_length (xs : List (State I)) (f : Model I) :
    (transcript (fixed xs) f).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    change (transcript (fixed rest) f).length + 1 = rest.length + 1
    rw [ih]

private theorem fixed_eq (xs : List (State I)) (f g : Model I) :
    transcript (fixed xs) f = transcript (fixed xs) g ↔
      ∀ x ∈ xs, f.val x = g.val x := by
  induction xs with
  | nil => simp [fixed, transcript, runPassiveProtocol]
  | cons x rest ih =>
    change (⟨x, f.val x⟩ :: transcript (fixed rest) f =
      ⟨x, g.val x⟩ :: transcript (fixed rest) g) ↔ _
    rw [List.cons.injEq, ih]
    simp

private theorem fixed_upper [Fintype I] (hI : 3 ≤ Fintype.card I) (k : ℕ)
    (hn : Fintype.card I < 2 ^ k) :
    ∃ xs : List (State I), xs.length = k + 1 ∧ Function.Injective (transcript (fixed xs)) := by
  classical
  have hcard : Fintype.card (Option I) ≤ Fintype.card (Fin k → Bool) := by
    simpa using Nat.succ_le_of_lt hn
  obtain ⟨code⟩ := (Function.Embedding.nonempty_of_card_le hcard)
  let a : State I := fun _ => false
  let probe (b : Fin k) : State I := fun i => code (some i) b ^^ code none b
  let xs := a :: List.ofFn probe
  let S : Set (State I) := {x | x ∈ xs}
  have ha : a ∈ S := List.mem_cons_self
  have mem (b : Fin k) : probe b ∈ S := by
    apply List.mem_cons_of_mem
    exact List.mem_ofFn.mpr ⟨b,rfl⟩
  have normalize (b : Fin k) (s : Option I) :
      (signature a (probe b) s ^^ code none b) = code s b := by
    cases s with
    | none => exact Bool.false_xor _
    | some i =>
      change (((code (some i) b ^^ code none b) ^^ false) ^^ code none b) = code (some i) b
      rw [Bool.xor_false, Bool.xor_assoc, Bool.xor_self, Bool.xor_false]
  refine ⟨xs,by simp [xs],?_⟩
  intro f g he
  apply Subtype.ext
  funext q
  apply (fixed_signature hI S a q ha).mpr _ f g
    (fun x hx => (fixed_eq xs f g).mp he x hx)
  intro s t h
  have hcode : code s = code t := by
    funext b
    rw [← normalize b s,← normalize b t,h _ (mem b)]
  rw [code.injective hcode]

/-- The same sharp threshold governs fixed and deterministic adaptive identification. -/
theorem sharp_budget [Fintype I] (hI : 3 ≤ Fintype.card I) (m : ℕ) :
    ((∃ P : Protocol I, (∀ f : Model I, (transcript P f).length ≤ m) ∧
      Function.Injective (transcript P)) ↔ Fintype.card I < 2 ^ (m - 1)) ∧
    ((∃ xs : List (State I), xs.length ≤ m ∧ Function.Injective (transcript (fixed xs))) ↔
      Fintype.card I < 2 ^ (m - 1)) := by
  have existence (h : Fintype.card I < 2 ^ (m-1)) :
      ∃ xs : List (State I), xs.length ≤ m ∧ Function.Injective (transcript (fixed xs)) := by
    cases m with
    | zero => simp at h; omega
    | succ k =>
      obtain ⟨xs,hxs,hrec⟩ := fixed_upper hI k h
      exact ⟨xs,hxs.le,hrec⟩
  have fixed_is_adaptive (xs : List (State I)) (hx : xs.length ≤ m) :
      ∀ f : Model I, (transcript (fixed xs) f).length ≤ m :=
    fun f => (fixed_length xs f).trans_le hx
  refine ⟨⟨?_,?_⟩, ⟨?_,existence⟩⟩
  · rintro ⟨P,h,h'⟩
    exact adaptive_lower hI m P h h'
  · intro h
    obtain ⟨xs,hx,hi⟩ := existence h
    exact ⟨fixed xs,fixed_is_adaptive xs hx,hi⟩
  · rintro ⟨xs,hx,hi⟩
    exact adaptive_lower hI m (fixed xs) (fixed_is_adaptive xs hx) hi

end

end D5.S3.ConceptDynamics.Coding.DecisionTrees.BinaryShearIdentification
