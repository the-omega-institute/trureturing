/- GID: D5/S3/ConceptDynamics/Sufficiency/ExtensiveObservation
   generality: G
   mirror-B: D5/B/S3/ConceptDynamics/Sufficiency/ExtensiveObservation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact observation support for extensive full-block descent, including empty blocks. -/
module

public import D5.S3.ConceptDynamics.Sufficiency.NonlinearOctantLocality

/-! A negative target with one input hole fixes the only possible output
hole of every extensive realizing map. The information requirement is
therefore a coordinate support condition rather than movable hole coverage. -/

@[expose] public section

set_option autoImplicit false

namespace D5.S3.ConceptDynamics.Sufficiency.ExtensiveObservation

open D5.S3.ConceptDynamics.Sufficiency.NonlinearOctantLocality (Local)

variable {X I : Type*}

def full (b : X → I) (x : X → Bool) (i : I) : Prop :=
  ∀ q, b q = i → x q = true

def coarse (b : X → I) (J : I → I → Prop) (x : X → Bool) (i : I) : Prop :=
  ∃ j, J i j ∧ full b x j

def Commutes (b : X → I) (J : I → I → Prop) (T : (X → Bool) → X → Bool) : Prop :=
  ∀ x i, full b (T x) i ↔ coarse b J x i

def Extensive (T : (X → Bool) → X → Bool) : Prop :=
  ∀ x p, x p = true → T x p = true

def EmptyParticipant (b : X → I) (J : I → I → Prop) (i : I) : Prop :=
  ∃ j, J i j ∧ ∀ q, b q ≠ j

def Support (b : X → I) (J : I → I → Prop) (N : X → Set X) : Prop :=
  ∀ i, EmptyParticipant b J i ∨
    (J i i ∧ ∀ p, b p = i → p ∈ N p ∧
      ∀ q, b q ≠ i → J i (b q) → q ∈ N p)

def ObservationSupport (b : X → I) (J : I → I → Prop) (N : X → Set X) : Prop :=
  ∀ p, ¬ EmptyParticipant b J (b p) →
    p ∈ N p ∧ ∀ q, b q ≠ b p → J (b p) (b q) → q ∈ N p

def AdmissibleParticipation (b : X → I) (J : I → I → Prop) : Prop :=
  ∀ i, EmptyParticipant b J i ∨ J i i

private theorem support_split (b : X → I) (J : I → I → Prop) (N : X → Set X) :
    Support b J N ↔ ObservationSupport b J N ∧ AdmissibleParticipation b J := by
  classical
  constructor
  · intro h
    refine ⟨?_, fun i => (h i).imp_right And.left⟩
    intro p hem
    exact ((h (b p)).resolve_left hem).2 p rfl
  · rintro ⟨hobs,hpart⟩ i
    by_cases hem : EmptyParticipant b J i
    · exact Or.inl hem
    · refine Or.inr ⟨(hpart i).resolve_left hem, ?_⟩
      rintro p rfl
      exact hobs p hem

private theorem participant_nonempty (b : X → I) (J : I → I → Prop) {i j : I}
    (hne : ¬ EmptyParticipant b J i) (hj : J i j) : ∃ q, b q = j := by
  classical
  by_contra! h
  exact hne ⟨j,hj,h⟩

private theorem own_participates (b : X → I) (J : I → I → Prop)
    (T : (X → Bool) → X → Bool) (hc : Commutes b J T) (he : Extensive T)
    (i : I) (hne : ¬ EmptyParticipant b J i) : J i i := by
  classical
  let x : X → Bool := fun z => decide (b z = i)
  have hf : full b (T x) i := by
    intro p hp
    apply he
    simp [x, hp]
  obtain ⟨j,hj,hfull⟩ := (hc x i).mp hf
  obtain ⟨q,hq⟩ := participant_nonempty b J hne hj
  have hqi := hfull q hq
  change decide (b q = i) = true at hqi
  have hji : j = i := hq.symm.trans (of_decide_eq_true hqi)
  rwa [hji] at hj

private theorem forced_coordinate (b : X → I) (J : I → I → Prop) (N : X → Set X)
    (T : (X → Bool) → X → Bool) (hl : Local N T) (hc : Commutes b J T) (he : Extensive T)
    {i j : I} (hne : ¬ EmptyParticipant b J i) (hj : J i j)
    {p q : X} (hp : b p = i) (hq : b q = j) (hcase : j ≠ i ∨ q = p) :
    q ∈ N p := by
  classical
  let x : X → Bool := fun z =>
    decide ((b z = i ∧ z ≠ p) ∨ (b z = j ∧ z ≠ q))
  let y : X → Bool := fun z => if z = q then true else x z
  have hxp : x p = false := by
    change decide ((b p = i ∧ p ≠ p) ∨ (b p = j ∧ p ≠ q)) = false
    apply decide_eq_false
    rcases hcase with hji | hqp
    · simp [hp,Ne.symm hji]
    · simp [hp,hqp]
  have hxq : x q = false := by
    change decide ((b q = i ∧ q ≠ p) ∨ (b q = j ∧ q ≠ q)) = false
    apply decide_eq_false
    rcases hcase with hji | hqp
    · simp [hq,hji]
    · simp [hqp]
  have hn : ¬ coarse b J x i := by
    rintro ⟨k,hk,hfull⟩
    by_cases hki : k = i
    · have h := hfull p (hp.trans hki.symm)
      rw [hxp] at h
      contradiction
    by_cases hkj : k = j
    · have h := hfull q (hq.trans hkj.symm)
      rw [hxq] at h
      contradiction
    obtain ⟨z,hz⟩ := participant_nonempty b J hne hk
    have h := hfull z hz
    change decide ((b z = i ∧ z ≠ p) ∨ (b z = j ∧ z ≠ q)) = true at h
    simp [hz,hki,hkj] at h
  have hneg : T x p = false := by
    cases h : T x p
    · rfl
    · exfalso
      apply hn
      apply (hc x i).mp
      intro z hz
      by_cases hzp : z = p
      · rwa [hzp]
      · apply he
        change decide ((b z = i ∧ z ≠ p) ∨ (b z = j ∧ z ≠ q)) = true
        exact decide_eq_true (Or.inl ⟨hz,hzp⟩)
  have hy : full b y j := by
    intro z hz
    by_cases hzq : z = q
    · simp [y,hzq]
    · have hx : x z = true := decide_eq_true (Or.inr ⟨hz,hzq⟩)
      simp [y,hzq,hx]
  have hpos : T y p = true := (hc y i).mpr ⟨j,hj,hy⟩ p hp
  by_contra hnot
  have hlocal : T x p = T y p := by
    apply hl
    intro z hz
    have hzq : z ≠ q := fun h => hnot (h ▸ hz)
    simp [y,hzq]
  rw [hneg,hpos] at hlocal
  contradiction

private theorem support_required (b : X → I) (J : I → I → Prop) (N : X → Set X)
    (T : (X → Bool) → X → Bool) (hl : Local N T) (hc : Commutes b J T) (he : Extensive T) :
    Support b J N := by
  classical
  intro i
  by_cases h : EmptyParticipant b J i
  · exact Or.inl h
  · have hii := own_participates b J T hc he i h
    refine Or.inr ⟨hii, fun p hp => ⟨?_, ?_⟩⟩
    · exact forced_coordinate b J N T hl hc he h hii hp hp (Or.inr rfl)
    · intro q hq hj
      exact forced_coordinate b J N T hl hc he h hj hp rfl (Or.inl hq)

noncomputable def rule (b : X → I) (J : I → I → Prop) (x : X → Bool) (p : X) : Bool := by
  classical
  exact decide (EmptyParticipant b J (b p) ∨ x p = true ∨
    ∃ j, J (b p) j ∧ j ≠ b p ∧ full b x j)

private theorem rule_true (b : X → I) (J : I → I → Prop) (x : X → Bool) (p : X) :
    rule b J x p = true ↔ EmptyParticipant b J (b p) ∨ x p = true ∨
      ∃ j, J (b p) j ∧ j ≠ b p ∧ full b x j := by
  classical
  simp [rule]

private theorem rule_local (b : X → I) (J : I → I → Prop) (N : X → Set X)
    (h : ObservationSupport b J N) : Local N (rule b J) := by
  classical
  intro p x y he
  by_cases hempty : EmptyParticipant b J (b p)
  · have hx := (rule_true b J x p).mpr (Or.inl hempty)
    have hy := (rule_true b J y p).mpr (Or.inl hempty)
    rw [hx,hy]
  · obtain ⟨hself,hothers⟩ := h p hempty
    have hfull (j : I) (hj : J (b p) j) (hne : j ≠ b p) :
        full b x j ↔ full b y j := by
      constructor <;> intro hf q hq
      · rw [← he q (hothers q (hq.trans_ne hne) (hq.symm ▸ hj))]
        exact hf q hq
      · rw [he q (hothers q (hq.trans_ne hne) (hq.symm ▸ hj))]
        exact hf q hq
    apply Bool.eq_iff_iff.mpr
    rw [rule_true,rule_true,he p hself]
    constructor
    · rintro (h | h | ⟨j,hj,hn,hf⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨j,hj,hn,(hfull j hj hn).mp hf⟩)
    · rintro (h | h | ⟨j,hj,hn,hf⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr ⟨j,hj,hn,(hfull j hj hn).mpr hf⟩)

private theorem rule_commutes (b : X → I) (J : I → I → Prop)
    (h : AdmissibleParticipation b J) : Commutes b J (rule b J) := by
  classical
  intro x i
  constructor
  · intro hf
    rcases h i with he | hii
    · obtain ⟨j,hj,hempty⟩ := he
      exact ⟨j,hj,fun q hq => False.elim (hempty q hq)⟩
    · by_contra hn
      have hnf : ¬ full b x i := fun hi => hn ⟨i,hii,hi⟩
      unfold full at hnf
      push Not at hnf
      obtain ⟨p,hp,hpx⟩ := hnf
      have hpos := (rule_true b J x p).mp (hf p hp)
      rw [hp] at hpos
      rcases hpos with ⟨j,hj,hempty⟩ | hpx' | ⟨j,hj,_,hjf⟩
      · exact hn ⟨j,hj,fun q hq => False.elim (hempty q hq)⟩
      · exact hpx hpx'
      · exact hn ⟨j,hj,hjf⟩
  · rintro ⟨j,hj,hf⟩ p hp
    apply (rule_true b J x p).mpr
    by_cases hji : j = i
    · exact Or.inr (Or.inl (hf p (hp.trans hji.symm)))
    · exact Or.inr (Or.inr ⟨j,hp.symm ▸ hj,hp.symm ▸ hji,hf⟩)

private theorem rule_local_required (b : X → I) (J : I → I → Prop) (N : X → Set X)
    (h : Local N (rule b J)) : ObservationSupport b J N := by
  classical
  intro p hem
  have distinguish (q : X) (x : X → Bool)
      (hx : rule b J x p = false) (hy : rule b J (fun z => if z = q then true else x z) p = true) :
      q ∈ N p := by
    by_contra hn
    have he := h p x (fun z => if z = q then true else x z) (by
      intro z hz
      have hnq : z ≠ q := fun hh => hn (hh ▸ hz)
      simp [hnq])
    rw [hx,hy] at he
    contradiction
  constructor
  · apply distinguish p (fun _ => false)
    · apply Bool.eq_false_iff.mpr
      intro hr
      rcases (rule_true b J _ _).mp hr with hh | hh | ⟨j,hj,_,hf⟩
      · exact hem hh
      · contradiction
      · obtain ⟨q,hq⟩ := participant_nonempty b J hem hj
        exact Bool.false_ne_true (hf q hq)
    · exact (rule_true b J _ _).mpr (Or.inr (Or.inl (by simp)))
  · intro q hq hj
    let x : X → Bool := fun z => decide (b z = b q ∧ z ≠ q)
    apply distinguish q x
    · apply Bool.eq_false_iff.mpr
      intro hr
      rcases (rule_true b J _ _).mp hr with hh | hp | ⟨j,hj',_,hf⟩
      · exact hem hh
      · exact hq ((of_decide_eq_true hp).1.symm)
      · by_cases hje : j = b q
        · have hh := hf q hje.symm
          simp [x] at hh
        · obtain ⟨z,hz⟩ := participant_nonempty b J hem hj'
          have hh := hf z hz
          simp [x,hz,hje] at hh
    · refine (rule_true b J _ _).mpr (Or.inr (Or.inr ⟨b q,hj,hq,?_⟩))
      intro z hz
      by_cases h : z = q <;> simp [h,x,hz]

private theorem rule_extensive (b : X → I) (J : I → I → Prop) : Extensive (rule b J) :=
  fun x p h => (rule_true b J x p).mpr (Or.inr (Or.inl h))

private theorem rule_monotone (b : X → I) (J : I → I → Prop) (x y : X → Bool)
    (h : ∀ q, x q = true → y q = true) (p : X) (hp : rule b J x p = true) :
    rule b J y p = true := by
  apply (rule_true b J y p).mpr
  rcases (rule_true b J x p).mp hp with he | hx | ⟨j,hj,hn,hf⟩
  · exact Or.inl he
  · exact Or.inr (Or.inl (h p hx))
  · exact Or.inr (Or.inr ⟨j,hj,hn,fun q hq => h q (hf q hq)⟩)

private theorem rule_dominance (b : X → I) (J : I → I → Prop)
    (T : (X → Bool) → X → Bool) :
    (∀ x p, rule b J x p = true → T x p = true) ↔
      Extensive T ∧ ∀ x i, coarse b J x i → full b (T x) i := by
  classical
  constructor
  · intro h
    refine ⟨fun x p hp => h x p (rule_extensive b J x p hp), ?_⟩
    rintro x i ⟨j,hj,hfull⟩ p hp
    apply h x p
    apply (rule_true b J x p).mpr
    by_cases hji : j = i
    · exact Or.inr (Or.inl (hfull p (hp.trans hji.symm)))
    · exact Or.inr (Or.inr ⟨j,hp.symm ▸ hj,hp.symm ▸ hji,hfull⟩)
  · rintro ⟨he,hpos⟩ x p hp
    rcases (rule_true b J x p).mp hp with hemp | h | ⟨j,hj,_,hf⟩
    · obtain ⟨j,hj,hne⟩ := hemp
      exact hpos x (b p) ⟨j,hj,fun q hq => False.elim (hne q hq)⟩ p rfl
    · exact he x p h
    · exact hpos x (b p) ⟨j,hj,hf⟩ p rfl

private theorem rule_unique (b : X → I) (J : I → I → Prop) (T : (X → Bool) → X → Bool)
    (hc : Commutes b J T) (he : Extensive T)
    (hm : ∀ x y, (∀ q, x q = true → y q = true) → ∀ p, T x p = true → T y p = true) :
    T = rule b J := by
  classical
  funext x p
  apply Bool.eq_iff_iff.mpr
  refine ⟨?_, (rule_dominance b J T).mpr ⟨he,fun y i => (hc y i).mpr⟩ x p⟩
  intro htp
  by_contra hr
  have hnot : ¬ coarse b J x (b p) := fun hn =>
    hr ((rule_dominance b J (rule b J)).mp (fun _ _ h => h) |>.2 x (b p) hn p rfl)
  have hp : x p ≠ true := fun hx => hr (rule_extensive b J x p hx)
  let y : X → Bool := fun q => if b q = b p ∧ q ≠ p then true else x q
  have hxy (q : X) (hq : x q = true) : y q = true := by
    simp [y,hq]
  have hty : T y p = true := hm x y hxy p htp
  apply hnot
  obtain ⟨j,hj,hfull⟩ := (hc y (b p)).mp (by
    intro q hq
    by_cases hqp : q = p
    · rwa [hqp]
    · apply he
      simp [y,hq,hqp])
  refine ⟨j,hj,?_⟩
  intro q hq
  by_cases hji : j = b p
  · have hyp := hfull p hji.symm
    exact False.elim (hp (by simpa [y] using hyp))
  · simpa [y,hq,hji] using hfull q hq

/-- The canonical rule has exact separate criteria for locality and commutation.
Its domination condition uses only the positive coarse implication, and every
monotone extensive exact commutor equals it. -/
theorem canonical_rule (b : X → I) (J : I → I → Prop) (N : X → Set X) :
    (Local N (rule b J) ↔ ObservationSupport b J N) ∧
      (Commutes b J (rule b J) ↔ AdmissibleParticipation b J) ∧
      Extensive (rule b J) ∧
      (∀ x y, (∀ q, x q = true → y q = true) → ∀ p, rule b J x p = true → rule b J y p = true) ∧
      (∀ T, (∀ x p, rule b J x p = true → T x p = true) ↔
        Extensive T ∧ ∀ x i, coarse b J x i → full b (T x) i) ∧
      (∀ T, Commutes b J T → Extensive T →
        (∀ x y, (∀ q, x q = true → y q = true) → ∀ p, T x p = true → T y p = true) →
        T = rule b J) := by
  classical
  refine ⟨⟨rule_local_required b J N,rule_local b J N⟩, ⟨?_,rule_commutes b J⟩,
    rule_extensive b J,rule_monotone b J,rule_dominance b J,rule_unique b J⟩
  intro hc i
  by_cases hem : EmptyParticipant b J i
  · exact Or.inl hem
  · exact Or.inr (own_participates b J _ hc (rule_extensive b J) i hem)

/-- Exact support is necessary and sufficient for arbitrary block maps,
participation relations and observation sets, with vacuous fullness for
empty blocks. -/
theorem realizes_iff (b : X → I) (J : I → I → Prop) (N : X → Set X) :
    ((∃ T, Local N T ∧ Commutes b J T ∧ Extensive T) ↔ Support b J N) ∧
      ((∃! T, Local N T ∧ Commutes b J T ∧ Extensive T ∧
        (∀ x y, (∀ q, x q = true → y q = true) → ∀ p, T x p = true → T y p = true)) ↔
        Support b J N) := by
  have canonical := canonical_rule b J N
  have hex : (∃ T, Local N T ∧ Commutes b J T ∧ Extensive T) ↔ Support b J N := by
    constructor
    · rintro ⟨T,hl,hc,he⟩
      exact support_required b J N T hl hc he
    · intro h
      obtain ⟨hl,hr⟩ := (support_split b J N).mp h
      exact ⟨rule b J,canonical.1.mpr hl,canonical.2.1.mpr hr,canonical.2.2.1⟩
  refine ⟨hex,?_⟩
  constructor
  · rintro ⟨T,⟨hl,hc,he,_⟩,_⟩
    exact hex.mp ⟨T,hl,hc,he⟩
  · intro h
    obtain ⟨hl,hr⟩ := (support_split b J N).mp h
    exact ⟨rule b J,⟨canonical.1.mpr hl,canonical.2.1.mpr hr,
      canonical.2.2.1,canonical.2.2.2.1⟩,
      fun T ht => canonical.2.2.2.2.2 T ht.2.1 ht.2.2.1 ht.2.2.2⟩

#print axioms canonical_rule
#print axioms realizes_iff

end D5.S3.ConceptDynamics.Sufficiency.ExtensiveObservation
