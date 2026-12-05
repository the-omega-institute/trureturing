/- GID: D5/S3/Combinatorics/Nadler/NadlerSuccessorCode
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Nadler/NadlerSuccessorCode
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Value-indexed codes for bounded-jump pattern-avoiding permutations. -/

import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Int.Interval
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Logic.Function.Iterate
import Mathlib.Logic.Relation
import Mathlib.SetTheory.Cardinal.Finite

/-! Local successor codes for Nadler's bounded-jump permutation classes. -/

namespace Nadler

abbrev Letter (m : ℕ) := ↥(Finset.Icc (-(m : ℤ)) (m : ℤ))

abbrev Code (m n : ℕ) := Fin n → Letter m
abbrev Pattern := Σ k : ℕ, Equiv.Perm (Fin k)

def Edge {m n : ℕ} (w : Code m n) (x y : Fin n) : Prop :=
  (w x : ℤ) ≠ 0 ∧ (y.val : ℤ) = (x.val : ℤ) + (w x : ℤ)

def Reach {α : Type} (E : α → α → Prop) (x y : α) : Prop :=
  ∀ X : α → Prop, X x → (∀ u v, E u v → X u → X v) → X y

private theorem reach_iff {α : Type} {E : α → α → Prop} {x y : α} :
    Reach E x y ↔ Relation.ReflTransGen E x y := by
  constructor
  · intro h
    exact h _ .refl (fun _ _ e r => r.tail e)
  · intro h X hx hX
    induction h with
    | refl => exact hx
    | tail _ e ih => exact hX _ _ e ih

def PathCode {m n : ℕ} (w : Code m n) : Prop :=
  n = 0 ∨
    (∃! t, (w t : ℤ) = 0) ∧
    (∀ x, (w x : ℤ) ≠ 0 → ∃ y, Edge w x y) ∧
    (∃ s, ∀ y, Reach (Edge w) s y)

private theorem edge_functional {m n : ℕ} {w : Code m n} {x y z : Fin n}
    (h : Edge w x y) (h' : Edge w x z) : y = z := by
  apply Fin.ext
  have hy := h.2
  have hz := h'.2
  omega

private theorem orbit_reach {α : Type} (E : α → α → Prop) (f : α → α)
    (hf : ∀ x y, E x y → f x = y)
    (hg : ∀ x, f x = x ∨ E x (f x)) (x y : α) :
    Reach E x y ↔ ∃ k, f^[k] x = y := by
  rw [reach_iff]
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, rfl⟩
    | tail _ e ih =>
      obtain ⟨k, rfl⟩ := ih
      exact ⟨k + 1, by rw [Function.iterate_succ_apply', hf _ _ e]⟩
  · rintro ⟨k, rfl⟩
    induction k with
    | zero => exact .refl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      rcases hg (f^[k] x) with hs | he
      · rwa [hs]
      · exact ih.tail he

/-- A deterministic successor graph reached from one vertex and having a
terminal is exhausted by the orbit up to its first visit to the terminal. -/
private theorem orbit_path {m n : ℕ} {w : Code m n} (hn : n ≠ 0) (hw : PathCode w) :
    ∃ p : Equiv.Perm (Fin n), ∀ i j, Edge w (p i) (p j) ↔ j.val = i.val + 1 := by
  classical
  obtain ⟨⟨t, ht, ht_unique⟩, hnext, s, hs⟩ := hw.resolve_left hn
  let f (x : Fin n) : Fin n :=
    if h : (w x : ℤ) ≠ 0 then (hnext x h).choose else x
  have step (x : Fin n) (hx : (w x : ℤ) ≠ 0) : Edge w x (f x) := by
    simpa [f, hx] using (hnext x hx).choose_spec
  have agree (x y : Fin n) (h : Edge w x y) : f x = y :=
    edge_functional (step x h.1) h
  have reach (x y : Fin n) : Reach (Edge w) x y ↔ ∃ k, f^[k] x = y :=
    orbit_reach _ f agree (fun x => by
      by_cases hx : (w x : ℤ) = 0
      · exact Or.inl (by simp [f, hx])
      · exact Or.inr (step x hx)) x y
  have hfix : f t = t := by simp [f, ht]
  have hhit := (reach s t).mp (hs t)
  let k := Nat.find hhit
  have hk : f^[k] s = t := Nat.find_spec hhit
  have stable (l : ℕ) (hl : k ≤ l) : f^[l] s = t := by
    rw [show l = l - k + k by omega, Function.iterate_add_apply, hk]
    exact Function.iterate_fixed hfix _
  let g (i : Fin (k + 1)) := f^[i.val] s
  have inj : Function.Injective g := by
    have no_repeat (i j : Fin (k + 1)) (hij : i < j) (h : g i = g j) : False := by
      have hi : i.val < j.val := hij
      have hj := j.isLt
      have he : f^[k - j.val + i.val] s = t := by
        rw [Function.iterate_add_apply]
        change f^[k - j.val] (g i) = t
        rw [h, show f^[k - j.val] (g j) = f^[k - j.val + j.val] s by
          rw [Function.iterate_add_apply]]
        rwa [show k - j.val + j.val = k by omega]
      have := Nat.find_min' hhit he
      change k ≤ k - j.val + i.val at this
      omega
    intro i j h
    rcases lt_trichotomy i j with hij | hij | hij
    · exact (no_repeat i j hij h).elim
    · exact hij
    · exact (no_repeat j i hij h.symm).elim
  have surj : Function.Surjective g := by
    intro y
    obtain ⟨l, hl⟩ := (reach s y).mp (hs y)
    by_cases h : l ≤ k
    · exact ⟨⟨l, by omega⟩, hl⟩
    · exact ⟨⟨k, Nat.lt_succ_self _⟩, hk.trans ((stable l (by omega)).symm.trans hl)⟩
  let e := Equiv.ofBijective g ⟨inj, surj⟩
  have hlen : n = k + 1 := by
    simpa using (Fintype.card_congr e).symm
  let p := (finCongr hlen).trans e
  have hp (i : Fin n) : p i = f^[i.val] s := rfl
  refine ⟨p, fun i j => ?_⟩
  have hi := i.isLt
  have hj := j.isLt
  have si : f (p i) = f^[i.val + 1] s := by rw [hp, Function.iterate_succ_apply']
  constructor
  · intro h
    have hik : i.val < k := by
      by_contra! hn
      exact h.1 (by rw [hp, stable _ hn]; exact ht)
    let next : Fin n := ⟨i.val + 1, by omega⟩
    have eq : p next = p j := (hp next).trans (si.symm.trans (agree _ _ h))
    exact congrArg Fin.val (p.injective eq).symm
  · intro h
    have hk' : i.val < k := by omega
    have nz : (w (p i) : ℤ) ≠ 0 := by
      intro hz
      have hit : f^[i.val] s = t := (hp i).symm.trans (ht_unique _ hz)
      have := Nat.find_min' hhit hit
      change k ≤ i.val at this
      omega
    have eq : f (p i) = p j := by rw [si, hp, h]
    exact eq ▸ step _ nz

private theorem path_reach {m n : ℕ} {w : Code m n} {p : Equiv.Perm (Fin n)}
    (hp : ∀ i j, Edge w (p i) (p j) ↔ j.val = i.val + 1) (i j : Fin n) :
    Reach (Edge w) (p i) (p j) ↔ i ≤ j := by
  rw [reach_iff]
  constructor
  · intro h
    have step : ∀ x y, Edge w x y → p.symm x ≤ p.symm y := by
      intro x y hxy
      have he := (hp (p.symm x) (p.symm y)).mp (by simpa using hxy)
      exact Nat.le_of_lt (he ▸ Nat.lt_succ_self _)
    have lift {x y} (r : Relation.ReflTransGen (Edge w) x y) : p.symm x ≤ p.symm y := by
      induction r with
      | refl => exact le_rfl
      | tail _ e ih => exact ih.trans (step _ _ e)
    simpa using lift h
  · intro hij
    have go (d : ℕ) (v : Fin n) (hv : v.val = i.val + d) :
        Relation.ReflTransGen (Edge w) (p i) (p v) := by
      induction d generalizing v with
      | zero =>
        have : v = i := Fin.ext (by simpa using hv)
        subst v
        exact .refl
      | succ d ih =>
        let u : Fin n := ⟨i.val + d, by have := v.isLt; omega⟩
        exact (ih u rfl).tail ((hp u v).mpr hv)
    exact go (j.val - i.val) j (by have : i.val ≤ j.val := hij; omega)

def Jump {n : ℕ} (p : Equiv.Perm (Fin n)) (i : Fin n) : ℤ :=
  if h : i.val + 1 < n then ((p ⟨i.val + 1, h⟩).val : ℤ) - (p i).val else 0

def Bounded {n : ℕ} (m : ℕ) (p : Equiv.Perm (Fin n)) : Prop :=
  ∀ i, -(m : ℤ) ≤ Jump p i ∧ Jump p i ≤ (m : ℤ)

def Occurs {n : ℕ} (p : Equiv.Perm (Fin n)) (τ : Pattern) : Prop :=
  ∃ f : Fin τ.1 → Fin n, StrictMono f ∧
    ∀ i j, p (f i) < p (f j) ↔ τ.2 i < τ.2 j

def CodeOccurs {m n : ℕ} (w : Code m n) (τ : Pattern) : Prop :=
  ∃ f : Fin τ.1 → Fin n,
    (∀ i j, i < j → f i ≠ f j ∧ Reach (Edge w) (f i) (f j)) ∧
    ∀ i j, f i < f j ↔ τ.2 i < τ.2 j

def Permutations (m n : ℕ) (forbidden : List Pattern) :=
  {p : Equiv.Perm (Fin n) // Bounded m p ∧ ∀ τ ∈ forbidden, ¬ Occurs p τ}

def ValidCode (forbidden : List Pattern) {m n : ℕ} (w : Code m n) : Prop :=
  PathCode w ∧ ∀ τ ∈ forbidden, ¬ CodeOccurs w τ

def encode {m n : ℕ} (p : Equiv.Perm (Fin n)) (hp : Bounded m p) : Code m n :=
  fun x => ⟨Jump p (p.symm x), Finset.mem_Icc.mpr (hp (p.symm x))⟩

private theorem label_encode {m n : ℕ} (p : Equiv.Perm (Fin n)) (h : Bounded m p) (i : Fin n) :
    (encode p h (p i) : ℤ) = Jump p i := by
  simp [encode]

private theorem edge_encode {m n : ℕ} (p : Equiv.Perm (Fin n)) (h : Bounded m p) (i j : Fin n) :
    Edge (encode p h) (p i) (p j) ↔ j.val = i.val + 1 := by
  unfold Edge
  rw [label_encode]
  unfold Jump
  split
  · rename_i hi
    let u : Fin n := ⟨i.val + 1, hi⟩
    have neu : u ≠ i := fun eq => by have := congrArg Fin.val eq; simp [u] at this
    have neval : (p u).val ≠ (p i).val := fun eq => neu (p.injective (Fin.ext eq))
    have he : ((p u).val : ℤ) - (p i).val ≠ 0 := by omega
    change _ ≠ 0 ∧ (p j).val = (p i).val + ((p u).val - (p i).val : ℤ) ↔ _
    constructor
    · rintro ⟨_, hj⟩
      have eq : (p j).val = (p u).val := by omega
      exact congrArg Fin.val (p.injective (Fin.ext eq))
    · intro hj
      have eq : j = u := Fin.ext hj
      subst j
      exact ⟨he, by omega⟩
  · rename_i hi
    have hj := j.isLt
    simp only [ne_eq, not_true_eq_false, false_and, false_iff]
    omega

private theorem zero_jump {n : ℕ} (p : Equiv.Perm (Fin n)) (i : Fin n) :
    Jump p i = 0 ↔ ¬ i.val + 1 < n := by
  unfold Jump
  split
  · rename_i h
    let j : Fin n := ⟨i.val + 1, h⟩
    have hv : (p j).val ≠ (p i).val := by
      intro h
      have := congrArg Fin.val (p.injective (Fin.ext h))
      simp [j] at this
    change ((p j).val : ℤ) - (p i).val = 0 ↔ _
    omega
  · simp_all

private theorem path_encode {m n : ℕ} (p : Equiv.Perm (Fin n)) (hp : Bounded m p) :
    PathCode (encode p hp) := by
  rcases n with _ | n
  · exact Or.inl rfl
  · refine Or.inr ⟨⟨p (Fin.last n), ?_, ?_⟩, ?_, p 0, ?_⟩
    · change (encode p hp (p (Fin.last n)) : ℤ) = 0
      rw [label_encode, zero_jump]
      simp
    · intro y hy
      obtain ⟨i, rfl⟩ := p.surjective y
      rw [label_encode, zero_jump] at hy
      congr 1
      apply Fin.ext
      have := i.isLt
      simp only [Fin.val_last]
      omega
    · intro x hx
      obtain ⟨i, rfl⟩ := p.surjective x
      rw [label_encode, ne_eq, zero_jump, not_not] at hx
      exact ⟨p ⟨i.val + 1, hx⟩, (edge_encode p hp _ _).mpr rfl⟩
    · intro y
      obtain ⟨i, rfl⟩ := p.surjective y
      exact (path_reach (edge_encode p hp) 0 i).mpr (Fin.zero_le i)

private theorem occurs_iff {m n : ℕ} {w : Code m n} {p : Equiv.Perm (Fin n)}
    (hp : ∀ i j, Edge w (p i) (p j) ↔ j.val = i.val + 1) (τ : Pattern) :
    Occurs p τ ↔ CodeOccurs w τ := by
  constructor
  · rintro ⟨f, hm, ho⟩
    exact ⟨p ∘ f, fun _ _ h => ⟨fun eq => (hm h).ne (p.injective eq),
      (path_reach hp _ _).mpr (hm h).le⟩, ho⟩
  · rintro ⟨g, hm, ho⟩
    refine ⟨p.symm ∘ g, ?_, by simpa [Function.comp_def] using ho⟩
    intro i j hij
    obtain ⟨hne, hr⟩ := hm i j hij
    have hh := (path_reach hp (p.symm (g i)) (p.symm (g j))).mp (by simpa using hr)
    exact lt_of_le_of_ne hh (fun eq => hne (p.symm.injective eq))

private theorem path_code_label {m n : ℕ} {w : Code m n} {p : Equiv.Perm (Fin n)}
    (hw : PathCode w) (hp : ∀ i j, Edge w (p i) (p j) ↔ j.val = i.val + 1) (i : Fin n) :
    (w (p i) : ℤ) = Jump p i := by
  have hn := i.isLt
  unfold Jump
  split
  · rename_i hi
    have h := ((hp i ⟨i.val + 1, hi⟩).mpr rfl).2
    omega
  · rename_i hi
    by_contra hz
    obtain ⟨_, hnext, _⟩ := hw.resolve_left (by omega)
    obtain ⟨y, hy⟩ := hnext _ hz
    obtain ⟨j, rfl⟩ := p.surjective y
    have hj := j.isLt
    have := (hp _ _).mp hy
    omega

private theorem path_unique {m n : ℕ} {w : Code m n} {p q : Equiv.Perm (Fin n)}
    (hp : ∀ i j, Edge w (p i) (p j) ↔ j.val = i.val + 1)
    (hq : ∀ i j, Edge w (q i) (q j) ↔ j.val = i.val + 1) : p = q := by
  let e := p.trans q.symm
  have hm : StrictMono e := by
    intro i j hij
    have hr := (path_reach hp i j).mpr hij.le
    have hr' := (path_reach hq (e i) (e j)).mp (by simpa [e] using hr)
    exact lt_of_le_of_ne hr' (fun eq => hij.ne (e.injective eq))
  have eq := (Equiv.Perm.monotone_iff e).mp hm.monotone
  apply Equiv.ext
  intro i
  have hi : q.symm (p i) = i := Equiv.congr_fun eq i
  exact (q.symm_apply_eq).mp hi

/-- Each bounded-jump avoiding permutation has one value-indexed word, with
zero as the terminal letter. The empty permutation uses the empty word. -/
noncomputable def successorCodeEquiv (m n : ℕ) (forbidden : List Pattern) :
    Permutations m n forbidden ≃ {w : Code m n // ValidCode forbidden w} := by
  classical
  let encode' (p : Permutations m n forbidden) :
      {w : Code m n // ValidCode forbidden w} :=
    ⟨encode p.1 p.2.1, path_encode p.1 p.2.1, fun τ hτ h =>
      p.2.2 τ hτ ((occurs_iff (edge_encode p.1 p.2.1) τ).mpr h)⟩
  refine Equiv.ofBijective encode' ⟨?_, ?_⟩
  · intro p q h
    have eq := congrArg Subtype.val h
    apply Subtype.ext
    apply path_unique (edge_encode p.1 p.2.1)
    change encode p.1 p.2.1 = encode q.1 q.2.1 at eq
    rw [eq]
    exact edge_encode q.1 q.2.1
  · rintro ⟨w, hw, havoid⟩
    have ex : ∃ p : Equiv.Perm (Fin n),
        ∀ i j, Edge w (p i) (p j) ↔ j.val = i.val + 1 := by
      by_cases hn : n = 0
      · subst n
        exact ⟨Equiv.refl _, fun i => Fin.elim0 i⟩
      · exact orbit_path hn hw
    obtain ⟨p, hp⟩ := ex
    have hb : Bounded m p := by
      intro i
      rw [← path_code_label hw hp]
      exact Finset.mem_Icc.mp (w (p i)).property
    refine ⟨⟨p, hb, fun τ hτ h => havoid τ hτ ((occurs_iff hp τ).mp h)⟩, ?_⟩
    apply Subtype.ext
    funext x
    obtain ⟨i, rfl⟩ := p.surjective x
    apply Subtype.ext
    exact (label_encode p hb i).trans (path_code_label hw hp i).symm

end Nadler
