/- GID: D5/S3/ConceptDynamics/Sufficiency/ExtensiveObservationUniqueness
   generality: G
   mirror-B: D5/B/S3/ConceptDynamics/Sufficiency/ExtensiveObservationUniqueness
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Separate observation and participation criteria and uniqueness for monotone extensive descent. -/
module

public import D5.S3.ConceptDynamics.Sufficiency.ExtensiveObservation

/-! Separate the observation requirement of the canonical rule from
its exactness under the coarse operation. Monotonicity then forces every
extensive exact realizer to agree with the canonical rule. -/

@[expose] public section

set_option autoImplicit false

namespace D5.S3.ConceptDynamics.Sufficiency.ExtensiveObservationUniqueness

open D5.S3.ConceptDynamics.Sufficiency.ExtensiveObservation
open D5.S3.ConceptDynamics.Sufficiency.NonlinearOctantLocality (Local)

variable {X I : Type*}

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

private theorem rule_unique (b : X → I) (J : I → I → Prop) (T : (X → Bool) → X → Bool)
    (hc : Commutes b J T) (he : Extensive T)
    (hm : ∀ x y, (∀ q, x q = true → y q = true) → ∀ p, T x p = true → T y p = true) :
    T = rule b J := by
  classical
  funext x p
  apply Bool.eq_iff_iff.mpr
  refine ⟨?_, ((canonical_rule b J (fun _ => Set.univ)).2.2.2 T).mpr ⟨he,fun y i => (hc y i).mpr⟩ x p⟩
  intro htp
  by_contra hr
  have hnot : ¬ coarse b J x (b p) := fun hn =>
    hr (((canonical_rule b J (fun _ => Set.univ)).2.2.2 (rule b J)).mp (fun _ _ h => h) |>.2 x (b p) hn p rfl)
  have hp : x p ≠ true := fun hx => hr ((canonical_rule b J (fun _ => Set.univ)).2.1 x p hx)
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

/-- The canonical rule has independent exact conditions for locality and
commutation, even when one of them fails. -/
theorem canonical_conditions (b : X → I) (J : I → I → Prop) (N : X → Set X) :
    (Local N (rule b J) ↔ ObservationSupport b J N) ∧
      (Commutes b J (rule b J) ↔ AdmissibleParticipation b J) := by
  classical
  refine ⟨⟨rule_local_required b J N,rule_local b J N⟩,?_⟩
  have hcanon := canonical_rule b J (fun _ => Set.univ)
  have hlocal : Local (fun _ => Set.univ) (rule b J) := by
    apply rule_local
    intro p _
    exact ⟨Set.mem_univ p,fun q _ _ => Set.mem_univ q⟩
  constructor
  · intro hc
    have hs := hcanon.1.mp ⟨hlocal,hc⟩
    exact ((support_split b J _).mp hs).2
  · intro hp
    have hs : Support b J (fun _ => Set.univ) :=
      (support_split b J _).mpr ⟨fun p _ => ⟨Set.mem_univ p,fun q _ _ => Set.mem_univ q⟩,hp⟩
    exact (hcanon.1.mpr hs).2

/-- Every monotone extensive exact commutor equals the canonical rule,
and local monotone extensive realizers exist uniquely under Support. -/
theorem unique_realizer (b : X → I) (J : I → I → Prop) (N : X → Set X) :
    (∀ T, Commutes b J T → Extensive T →
      (∀ x y, (∀ q, x q = true → y q = true) → ∀ p, T x p = true → T y p = true) →
        T = rule b J) ∧
    ((∃! T, Local N T ∧ Commutes b J T ∧ Extensive T ∧
      (∀ x y, (∀ q, x q = true → y q = true) → ∀ p, T x p = true → T y p = true)) ↔
      Support b J N) := by
  refine ⟨rule_unique b J,?_⟩
  constructor
  · rintro ⟨T,⟨hl,hc,he,_⟩,_⟩
    exact (realizes_iff b J N).mp ⟨T,hl,hc,he⟩
  · intro h
    have hcanon := canonical_rule b J N
    obtain ⟨hl,hc⟩ := hcanon.1.mpr h
    exact ⟨rule b J,⟨hl,hc,hcanon.2.1,hcanon.2.2.1⟩,
      fun T ht => rule_unique b J T ht.2.1 ht.2.2.1 ht.2.2.2⟩

#print axioms canonical_conditions
#print axioms unique_realizer

end D5.S3.ConceptDynamics.Sufficiency.ExtensiveObservationUniqueness
