/- GID: D5/S3/Observer/Separation/BooleanAnchorExtension
   generality: G
   mirror-B: D5/B/S3/Observer/Separation/BooleanAnchorExtension
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Extend Boolean labels on separated anchors and two extra points with one free coordinate. -/

import D5.S3.Observer.Separation.FixedBlockBoolean

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Observer.Separation.BooleanAnchorExtension

open Function
open FixedBlockBoolean (evaluate)

universe u v

variable {I : Type u} {X : I → Type v}

abbrev Point (X : I → Type v) := (i : I) → X i
abbrev Encoder (X : I → Type v) := (i : I) → X i → Bool

/-- Any two anchors are separated by every allowed encoder in two distinct coordinates. -/
def Separated (A : Set (Point X)) (B : (i : I) → Set (X i → Bool)) : Prop :=
  ∀ a ∈ A, ∀ a' ∈ A, a ≠ a' →
    ∃ i j : I, i ≠ j ∧
      (∀ b ∈ B i, b (a i) ≠ b (a' i)) ∧ (∀ b ∈ B j, b (a j) ≠ b (a' j))

/-- At most one coordinate uses an encoder outside its prescribed family. -/
def OneFree (B : (i : I) → Set (X i → Bool)) (b : Encoder X) : Prop :=
  ({i | b i ∉ B i} : Set I).Subsingleton

private theorem two_edges {T : Type*} {a b c d : T} (hab : a ≠ b) (hcd : c ≠ d) :
    ∃ p : T → Bool, p a ≠ p b ∧ p c ≠ p d := by
  classical
  by_cases hca : c = a
  · subst c
    exact ⟨fun t => decide (t = a), by simp [hab.symm], by simp [hcd.symm]⟩
  by_cases hda : d = a
  · subst d
    exact ⟨fun t => decide (t = a), by simp [hab.symm], by simp [hca]⟩
  by_cases hcb : c = b
  · subst c
    exact ⟨fun t => decide (t = a ∨ t = d), by simp [hab.symm, hcd],
      by simp [hab.symm, hcd]⟩
  · exact ⟨fun t => decide (t = a ∨ t = c), by simp [hab.symm, (Ne.symm hcb)],
      by simp [hda, hcd.symm]⟩

variable (A : Set (Point X)) (x y : Point X) (L : Point X → Bool)

private def sample : Set (Point X) := A ∪ {x, y}

private theorem sample_cases {p : Point X} (h : p ∈ sample A x y) :
    p ∈ A ∨ p = x ∨ p = y := by
  simpa [sample, or_comm, or_left_comm, or_assoc] using h

private def hybrid (s : Set I) (b : Encoder X) (p q : Point X) : Prop := by
  classical
  exact ∀ j, if j ∈ s then b j (p j) = b j (q j) else p j = q j

private def background (s : Set I) (b : Encoder X) (i : I) (p q : Point X) : Prop := by
  classical
  exact ∀ j, j ≠ i → if j ∈ s then b j (p j) = b j (q j) else p j = q j

private def bitBackground (b : Encoder X) (i : I) (p q : Point X) : Prop :=
  ∀ j, j ≠ i → b j (p j) = b j (q j)

private theorem bg_symm {s : Set I} {b : Encoder X} {i : I} {p q : Point X}
    (h : background s b i p q) : background s b i q p := by
  classical
  intro j hj
  have e := h j hj
  by_cases mem : j ∈ s
  · simp only [ite_eq_left mem] at e ⊢
    exact e.symm
  · simp only [ite_eq_right mem] at e ⊢
    exact e.symm

private theorem bg_trans {s : Set I} {b : Encoder X} {i : I} {p q r : Point X}
    (h : background s b i p q) (h' : background s b i q r) : background s b i p r := by
  classical
  intro j hj
  have a := h j hj
  have b := h' j hj
  by_cases mem : j ∈ s
  · simp only [ite_eq_left mem] at a b ⊢
    exact a.trans b
  · simp only [ite_eq_right mem] at a b ⊢
    exact a.trans b

private theorem bg_to_bits {s : Set I} {b : Encoder X} {i : I} {p q : Point X}
    (h : background s b i p q) : bitBackground b i p q := by
  classical
  intro j hj
  have e := h j hj
  by_cases mem : j ∈ s
  · simpa [mem] using e
  · simp only [ite_eq_right mem] at e
    exact congrArg (b j) e

private theorem anchor_bits {B : (j : I) → Set (X j → Bool)} {b : Encoder X}
    (hA : Separated A B) (hb : ∀ j, b j ∈ B j) {i : I} {p q : Point X}
    (hp : p ∈ A) (hq : q ∈ A) (he : bitBackground b i p q) : p = q := by
  by_contra hn
  obtain ⟨j, k, hjk, hj, hk⟩ := hA p hp q hq hn
  by_cases hji : j = i
  · exact (hk (b k) (hb k)) (he k (fun hki => hjk (hji.trans hki.symm)))
  · exact (hj (b j) (hb j)) (he j hji)

private theorem hybrid_value {s : Set I} {b : Encoder X} {i : I}
    (hi : i ∉ s) {p q : Point X}
    (hr : ∀ p ∈ sample A x y, ∀ q ∈ sample A x y, hybrid s b p q → L p = L q)
    (hp : p ∈ sample A x y) (hq : q ∈ sample A x y)
    (he : background s b i p q) (hv : p i = q i) : L p = L q := by
  classical
  apply hr p hp q hq
  intro j
  by_cases hj : j = i
  · subst j
    simpa [hi] using hv
  · exact he j hj

private theorem sample_anchor {p : Point X} (hp : p ∈ A) : p ∈ sample A x y :=
  Or.inl hp

private theorem sample_left : x ∈ sample A x y := by
  simp [sample]

private theorem sample_right : y ∈ sample A x y := by
  simp [sample]

private theorem bg_refl (s : Set I) (b : Encoder X) (i : I) (p : Point X) :
    background s b i p p := by
  classical
  intro j _
  split <;> rfl

private theorem bit_symm {b : Encoder X} {i : I} {p q : Point X}
    (h : bitBackground b i p q) : bitBackground b i q p :=
  fun j hj => (h j hj).symm

private theorem bit_trans {b : Encoder X} {i : I} {p q r : Point X}
    (h : bitBackground b i p q) (h' : bitBackground b i q r) : bitBackground b i p r :=
  fun j hj => (h j hj).trans (h' j hj)

private def attached (s : Set I) (b : Encoder X) (i : I) (p : Point X) : Prop :=
  ∃ a ∈ A, background s b i p a

private theorem label_edges {T : Type*} (p q r s : T) (a b c d : Bool)
    (h₁ : p = q → a = b) (h₂ : r = s → c = d) :
    ∃ f : T → Bool, (f p = f q → a = b) ∧ (f r = f s → c = d) := by
  classical
  by_cases e₁ : a = b
  · by_cases e₂ : c = d
    · exact ⟨fun _ => false, fun _ => e₁, fun _ => e₂⟩
    · have hr : r ≠ s := mt h₂ e₂
      exact ⟨fun t => decide (t = r), fun _ => e₁, by simp [hr.symm]⟩
  · have hp : p ≠ q := mt h₁ e₁
    by_cases e₂ : c = d
    · exact ⟨fun t => decide (t = p), by simp [hp.symm], fun _ => e₂⟩
    · obtain ⟨g, hg₁, hg₂⟩ := two_edges hp (mt h₂ e₂)
      exact ⟨g, fun h => (hg₁ h).elim, fun h => (hg₂ h).elim⟩

private theorem cluster_color (s : Set I) (b : Encoder X) (i : I)
    (hi : i ∉ s) (a : Point X) (ha : a ∈ A)
    (hx : background s b i x a) (hy : background s b i y a)
    (hr : ∀ p ∈ sample A x y, ∀ q ∈ sample A x y, hybrid s b p q → L p = L q) :
    ∃ g : X i → Bool, ∀ p, p = a ∨ p = x ∨ p = y → g (p i) = L p := by
  classical
  let C : Set (Point X) := {p | p = a ∨ p = x ∨ p = y}
  have hp (p : Point X) (h : p ∈ C) :
      p ∈ sample A x y ∧ background s b i p a := by
    change p = a ∨ p = x ∨ p = y at h
    rcases h with e | e | e
    · subst p
      exact ⟨sample_anchor A x y ha, bg_refl s b i a⟩
    · subst p
      exact ⟨sample_left A x y, hx⟩
    · subst p
      exact ⟨sample_right A x y, hy⟩
  have hc : FactorsThrough (fun p : C => L p.val) (fun p : C => p.val i) := by
    intro p q h
    exact hybrid_value A x y L hi hr (hp _ p.property).1 (hp _ q.property).1
      (bg_trans (hp _ p.property).2 (bg_symm (hp _ q.property).2)) h
  obtain ⟨g, hg⟩ := (factorsThrough_iff (fun p : C => L p.val)).mp hc
  exact ⟨g, fun p h => (congrFun hg ⟨p,h⟩).symm⟩

private theorem finish_of_two_attachments {s : Set I} {B : (j : I) → Set (X j → Bool)}
    {b : Encoder X} {i : I} (hA : Separated A B) (hb : ∀ j, b j ∈ B j) (hi : i ∉ s)
    (hx : attached A s b i x) (hy : attached A s b i y)
    (hr : ∀ p ∈ sample A x y, ∀ q ∈ sample A x y, hybrid s b p q → L p = L q) :
    ∃ g : X i → Bool, ∀ p ∈ sample A x y, ∀ q ∈ sample A x y,
      bitBackground b i p q → g (p i) = g (q i) → L p = L q := by
  classical
  obtain ⟨a, ha, hxa⟩ := hx
  obtain ⟨c, hc, hyc⟩ := hy
  have cls (p : Point X) (hp : p ∈ sample A x y) :
      ∃ z ∈ A, bitBackground b i p z ∧ (p = z ∨ (p = x ∧ z = a) ∨ (p = y ∧ z = c)) := by
    rcases sample_cases A x y hp with hp | rfl | rfl
    · exact ⟨p, hp, fun _ _ => rfl, Or.inl rfl⟩
    · exact ⟨a, ha, bg_to_bits hxa, Or.inr (Or.inl ⟨rfl,rfl⟩)⟩
    · exact ⟨c, hc, bg_to_bits hyc, Or.inr (Or.inr ⟨rfl,rfl⟩)⟩
  have joined {p q z z' : Point X} (hz : z ∈ A) (hz' : z' ∈ A)
      (hpz : bitBackground b i p z) (hqz : bitBackground b i q z')
      (he : bitBackground b i p q) : z = z' :=
    anchor_bits A hA hb hz hz' (bit_trans (bit_symm hpz) (bit_trans he hqz))
  by_cases hac : a = c
  · subst c
    obtain ⟨g, hg⟩ := cluster_color A x y L s b i hi a ha hxa hyc hr
    refine ⟨g, ?_⟩
    intro p hp q hq he hb'
    obtain ⟨z, hz, hpz, cp⟩ := cls p hp
    obtain ⟨z', hz', hqz, cq⟩ := cls q hq
    have eq := joined hz hz' hpz hqz he
    subst z'
    by_cases e : z = a
    · subst z
      have hpc : p = a ∨ p = x ∨ p = y := by tauto
      have hqc : q = a ∨ q = x ∨ q = y := by tauto
      exact (hg p hpc).symm.trans (hb'.trans (hg q hqc))
    · have ep : p = z := by tauto
      have eq : q = z := by tauto
      rw [ep, eq]
  · have hleft : x i = a i → L x = L a :=
      hybrid_value A x y L hi hr (sample_left A x y) (sample_anchor A x y ha) hxa
    have hright : y i = c i → L y = L c :=
      hybrid_value A x y L hi hr (sample_right A x y) (sample_anchor A x y hc) hyc
    obtain ⟨g, gleft, gright⟩ := label_edges (x i) (a i) (y i) (c i)
      (L x) (L a) (L y) (L c) hleft hright
    refine ⟨g, ?_⟩
    intro p hp q hq he hb'
    obtain ⟨z, hz, hpz, cp⟩ := cls p hp
    obtain ⟨z', hz', hqz, cq⟩ := cls q hq
    have eq := joined hz hz' hpz hqz he
    subst z'
    by_cases hza : z = a
    · subst z
      have hpc : p = a ∨ p = x := by tauto
      have hqc : q = a ∨ q = x := by tauto
      rcases hpc with rfl | rfl <;> rcases hqc with rfl | rfl
      · rfl
      · exact (gleft hb'.symm).symm
      · exact gleft hb'
      · rfl
    · by_cases hzc : z = c
      · subst z
        have hc' (t : Point X)
            (ht : t = c ∨ (t = x ∧ c = a) ∨ (t = y ∧ c = c)) : t = c ∨ t = y := by
          rcases ht with h | h | h
          · exact Or.inl h
          · exact (hac h.2.symm).elim
          · exact Or.inr h.1
        have hpc := hc' p cp
        have hqc := hc' q cq
        rcases hpc with rfl | rfl <;> rcases hqc with rfl | rfl
        · rfl
        · exact (gright hb'.symm).symm
        · exact gright hb'
        · rfl
      · have only (t : Point X)
            (ht : t = z ∨ (t = x ∧ z = a) ∨ (t = y ∧ z = c)) : t = z := by
          rcases ht with eq | eq | eq
          · exact eq
          · exact (hza eq.2).elim
          · exact (hzc eq.2).elim
        rw [only p cp, only q cq]

private theorem unique_attached_anchor {s : Set I} {B : (j : I) → Set (X j → Bool)}
    {b : Encoder X} {i : I} (hA : Separated A B) (hb : ∀ j, b j ∈ B j)
    {p a c : Point X} (ha : a ∈ A) (hc : c ∈ A)
    (hpa : background s b i p a) (hpc : background s b i p c) : a = c :=
  anchor_bits A hA hb ha hc (bg_to_bits (bg_trans (bg_symm hpa) hpc))

private theorem next_encoder {s : Set I} {B : (j : I) → Set (X j → Bool)}
    {b : Encoder X} {i : I} (hA : Separated A B) (hb : ∀ j, b j ∈ B j)
    (split : ∀ a c : X i, a ≠ c → ∃ g ∈ B i, g a ≠ g c)
    (hi : i ∉ s) (hn : ¬ (attached A s b i x ∧ attached A s b i y))
    (hr : ∀ p ∈ sample A x y, ∀ q ∈ sample A x y, hybrid s b p q → L p = L q) :
    ∃ g ∈ B i, ∀ p ∈ sample A x y, ∀ q ∈ sample A x y,
      background s b i p q → g (p i) = g (q i) → L p = L q := by
  classical
  have choose_pair (p q : Point X) (hp : p ∈ sample A x y) (hq : q ∈ sample A x y)
      (he : background s b i p q) :
      ∃ g ∈ B i, g (p i) = g (q i) → L p = L q := by
    by_cases eq : L p = L q
    · exact ⟨b i, hb i, fun _ => eq⟩
    · have hd : p i ≠ q i := fun eq' => eq (hybrid_value A x y L hi hr hp hq he eq')
      obtain ⟨g, hg, hneq⟩ := split _ _ hd
      exact ⟨g, hg, fun e => (hneq e).elim⟩
  have attach_case (p q : Point X) (hp : p ∈ sample A x y) (hq : q ∈ sample A x y)
      (he : background s b i p q) (hne : L p ≠ L q) :
      (∃ a ∈ A, attached A s b i x ∧
        ((p = x ∧ q = a) ∨ (p = a ∧ q = x))) ∨
      (∃ a ∈ A, attached A s b i y ∧
        ((p = y ∧ q = a) ∨ (p = a ∧ q = y))) ∨
      ((p = x ∧ q = y) ∨ (p = y ∧ q = x)) := by
    have hp' : p ∈ A ∨ p = x ∨ p = y := sample_cases A x y hp
    have hq' : q ∈ A ∨ q = x ∨ q = y := sample_cases A x y hq
    rcases hp' with hpA | ep | ep
    · rcases hq' with hqA | eq | eq
      · have heq := anchor_bits A hA hb hpA hqA (bg_to_bits he)
        exact (hne (congrArg L heq)).elim
      · subst q
        exact Or.inl ⟨p, hpA, ⟨p,hpA,bg_symm he⟩, Or.inr ⟨rfl,rfl⟩⟩
      · subst q
        exact Or.inr (Or.inl ⟨p, hpA, ⟨p,hpA,bg_symm he⟩, Or.inr ⟨rfl,rfl⟩⟩)
    · subst p
      rcases hq' with hqA | eq | eq
      · exact Or.inl ⟨q, hqA, ⟨q,hqA,he⟩, Or.inl ⟨rfl,rfl⟩⟩
      · subst q
        exact (hne rfl).elim
      · exact Or.inr (Or.inr (Or.inl ⟨rfl,eq⟩))
    · subst p
      rcases hq' with hqA | eq | eq
      · exact Or.inr (Or.inl ⟨q, hqA, ⟨q,hqA,he⟩, Or.inl ⟨rfl,rfl⟩⟩)
      · exact Or.inr (Or.inr (Or.inr ⟨rfl,eq⟩))
      · subst q
        exact (hne rfl).elim
  have not_both (hxy : background s b i x y) : ¬ attached A s b i x := by
    rintro ⟨a, ha, hx⟩
    exact hn ⟨⟨a,ha,hx⟩, ⟨a,ha,bg_trans (bg_symm hxy) hx⟩⟩
  have not_both' (hxy : background s b i x y) : ¬ attached A s b i y := by
    rintro ⟨a, ha, hy⟩
    exact hn ⟨⟨a,ha,bg_trans hxy hy⟩, ⟨a,ha,hy⟩⟩
  by_cases hxy : background s b i x y
  · obtain ⟨g, hg, proof⟩ := choose_pair x y (sample_left A x y) (sample_right A x y) hxy
    refine ⟨g,hg,?_⟩
    intro p hp q hq he eq
    by_contra hne
    rcases attach_case p q hp hq he hne with ⟨a, ha, hax, h⟩ | ⟨a, ha, hay, h⟩ | h | h
    · exact not_both hxy hax
    · exact not_both' hxy hay
    · obtain ⟨rfl, rfl⟩ := h
      exact hne (proof eq)
    · obtain ⟨rfl, rfl⟩ := h
      exact hne (proof eq.symm).symm
  · have transfer (p a : Point X) (ha : a ∈ A)
        (hp : p ∈ sample A x y) (hpa : background s b i p a) :
        ∃ g ∈ B i, ∀ d ∈ A, background s b i p d → g (p i) = g (d i) → L p = L d := by
      obtain ⟨g, hg, proof⟩ := choose_pair p a hp (sample_anchor A x y ha) hpa
      refine ⟨g,hg, fun d hd hpd eq => ?_⟩
      have e := unique_attached_anchor A hA hb ha hd hpa hpd
      subst d
      exact proof eq
    by_cases hx : attached A s b i x
    · have hy : ¬ attached A s b i y := fun h => hn ⟨hx,h⟩
      obtain ⟨a,ha,hxa⟩ := hx
      obtain ⟨g,hg,proof⟩ := transfer x a ha (sample_left A x y) hxa
      refine ⟨g,hg,?_⟩
      intro p hp q hq he eq
      by_contra hne
      rcases attach_case p q hp hq he hne with ⟨d,hd,_,h|h⟩ | ⟨a',ha',h',_⟩ | h | h
      · obtain ⟨ep, eq'⟩ := h
        subst p q
        exact hne (proof d hd he eq)
      · obtain ⟨ep, eq'⟩ := h
        subst p q
        exact hne (proof d hd (bg_symm he) eq.symm).symm
      · exact hy h'
      · obtain ⟨rfl,rfl⟩ := h
        exact hxy he
      · obtain ⟨rfl,rfl⟩ := h
        exact hxy (bg_symm he)
    · by_cases hy : attached A s b i y
      · obtain ⟨a,ha,hya⟩ := hy
        obtain ⟨g,hg,proof⟩ := transfer y a ha (sample_right A x y) hya
        refine ⟨g,hg,?_⟩
        intro p hp q hq he eq
        by_contra hne
        rcases attach_case p q hp hq he hne with ⟨a',ha',h',_⟩ | ⟨d,hd,_,h|h⟩ | h | h
        · exact hx h'
        · obtain ⟨ep, eq'⟩ := h
          subst p q
          exact hne (proof d hd he eq)
        · obtain ⟨ep, eq'⟩ := h
          subst p q
          exact hne (proof d hd (bg_symm he) eq.symm).symm
        · obtain ⟨rfl,rfl⟩ := h
          exact hxy he
        · obtain ⟨rfl,rfl⟩ := h
          exact hxy (bg_symm he)
      · refine ⟨b i,hb i,?_⟩
        intro p hp q hq he _
        by_contra hne
        rcases attach_case p q hp hq he hne with ⟨a,ha,h',_⟩ | ⟨a,ha,h',_⟩ | h | h
        · exact hx h'
        · exact hy h'
        · obtain ⟨rfl,rfl⟩ := h
          exact hxy he
        · obtain ⟨rfl,rfl⟩ := h
          exact hxy (bg_symm he)

private theorem finish {b : Encoder X}
    (good : ∀ p ∈ sample A x y, ∀ q ∈ sample A x y,
      (∀ j, b j (p j) = b j (q j)) → L p = L q) :
    ∃ H, ∀ p ∈ A ∪ {x,y}, evaluate b H p = L p := by
  let R := sample A x y
  have hf : FactorsThrough (fun p : R => L p.val) (fun (p : R) j => b j (p.val j)) :=
    fun {p q} h => good p p.property q q.property (congrFun h)
  obtain ⟨H,hH⟩ := (factorsThrough_iff (fun p : R => L p.val)).mp hf
  exact ⟨H, fun p hp => (congrFun hH ⟨p,hp⟩).symm⟩

private theorem complete_from {B : (j : I) → Set (X j → Bool)}
    (hA : Separated A B) (split : ∀ i (a c : X i), a ≠ c → ∃ g ∈ B i, g a ≠ g c)
    (b : Encoder X) (hb : ∀ i, b i ∈ B i) (remaining : Finset I)
    (ok : ∀ p ∈ sample A x y, ∀ q ∈ sample A x y,
      hybrid {j | j ∉ remaining} b p q → L p = L q) :
    ∃ c : Encoder X, ∃ H, (∀ p ∈ A ∪ {x,y}, evaluate c H p = L p) ∧
      ∀ i j, c i ∉ B i → c j ∉ B j → i = j := by
  classical
  induction remaining using Finset.induction_on generalizing b with
  | empty =>
    obtain ⟨H, hH⟩ := finish A x y L (b := b) fun p hp q hq he =>
      ok p hp q hq (fun i => by simpa using he i)
    exact ⟨b,H,hH,fun i _ h _ => (h (hb i)).elim⟩
  | insert i t hi ih =>
    let s : Set I := {j | j ∉ insert i t}
    have his : i ∉ s := by simp [s]
    by_cases both : attached A s b i x ∧ attached A s b i y
    · obtain ⟨g, hgood⟩ :=
        finish_of_two_attachments A x y L hA hb his both.1 both.2 ok
      let c := Function.update b i g
      have hceq (j : I) (hj : j ≠ i) : c j = b j := Function.update_of_ne hj g b
      obtain ⟨H, hH⟩ := finish A x y L (b := c) fun p hp q hq he => by
        have bg : bitBackground b i p q := by
          intro j hj
          simpa only [hceq j hj] using he j
        have ec : g (p i) = g (q i) := by simpa [c] using he i
        exact hgood p hp q hq bg ec
      refine ⟨c, H, hH, fun j k hj hk => ?_⟩
      have force (z : I) (hz : c z ∉ B z) : z = i := by
        by_contra e
        exact hz (hceq z e ▸ hb z)
      exact (force j hj).trans (force k hk).symm
    · obtain ⟨g,hg,hgood⟩ := next_encoder A x y L hA hb (split i) his both ok
      let c := Function.update b i g
      have hceq (j : I) (hj : j ≠ i) : c j = b j := Function.update_of_ne hj g b
      have hc (j : I) : c j ∈ B j := by
        rcases eq_or_ne j i with rfl | hj
        · simpa [c] using hg
        · exact (hceq j hj).symm ▸ hb j
      apply ih c hc
      intro p hp q hq he
      have bg : background s b i p q := by
        intro j hj
        have same := he j
        simpa [s, hj, hceq j hj] using same
      have ec : g (p i) = g (q i) := by
        have same := he i
        simpa [hi, c] using same
      exact hgood p hp q hq bg ec

/-- Boolean labels on separated anchors and two additional points can be
realized with the given encoder families except at at most one coordinate. -/
theorem two_point_extension [Finite I] (B : (i : I) → Set (X i → Bool))
    (nonempty : ∀ i, (B i).Nonempty)
    (split : ∀ i (a c : X i), a ≠ c → ∃ g ∈ B i, g a ≠ g c)
    (hA : Separated A B) :
    ∃ b : Encoder X, ∃ H : (I → Bool) → Bool,
      (∀ p ∈ A ∪ {x,y}, evaluate b H p = L p) ∧
      OneFree B b := by
  classical
  let finiteIndex := Fintype.ofFinite I
  choose b hb using nonempty
  obtain ⟨c, H, hH, hfree⟩ := complete_from A x y L hA split b hb (@Finset.univ I finiteIndex) fun p _ q _ he => by
    have ep : p = q := by
      funext j
      simpa using he j
    exact congrArg L ep
  refine ⟨c, H, hH, ?_⟩
  intro i hi j hj
  exact hfree i j hi hj

end D5.S3.Observer.Separation.BooleanAnchorExtension
