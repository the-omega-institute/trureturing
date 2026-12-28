/- GID: D5/S3/Observer/Separation/BooleanBlockUnseenPoint
   generality: G
   mirror-B: D5/B/S3/Observer/Separation/BooleanBlockUnseenPoint
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: [D5/S3/Observer/Separation/FixedBlockBoolean]
   utility: none
   digest: Determine the sharp number of labels that can force one unseen output. -/

import D5.S3.Observer.Separation.FixedBlockBoolean

/-! Unseen-point inference for fixed Boolean block compositions. -/

set_option autoImplicit false

namespace D5.S3.Observer.Separation.BooleanBlockUnseenPoint

open Function
open D5.S3.Observer.Separation.FixedBlockBoolean (Realized evaluate)

universe u v w

variable {I : Type u} {X : I → Type v} {Y : Type w}

private abbrev Word (X : I → Type v) := ∀ i, X i

private abbrev Encoder := ∀ i, X i → Bool

private def address (b : Encoder (X := X)) (p : Word X) : I → Bool := fun i => b i (p i)

/-- Outputs of all realized functions agreeing with the given labels on the sample. -/
def answers (S : Set (Word X)) (L : Word X → Y) (q : Word X) : Set Y :=
  {y | ∃ F : Realized X Y, (∀ p ∈ S, F.val p = L p) ∧ F.val q = y}

private theorem answer_of_bits {S : Set (Word X)} {L : Word X → Y} {q : Word X} {y : Y}
    (b : Encoder (X := X)) (H : (I → Bool) → Y)
    (hS : ∀ p ∈ S, H (address b p) = L p) (hq : H (address b q) = y) :
    y ∈ answers S L q :=
  ⟨⟨evaluate b H, b, H, rfl⟩, hS, hq⟩

private theorem answer_of_code {S : Set (Word X)} {L : Word X → Y} {q : Word X}
    (b : Encoder (X := X))
    (hS : ∀ p ∈ S, ∀ r ∈ S, address b p = address b r → L p = L r)
    (y : Y) (hq : ∀ p ∈ S, address b p = address b q → L p = y) :
    y ∈ answers S L q := by
  classical
  let obs (p : S) := address b p.val
  let labels (p : S) := L p.val
  have hf : labels.FactorsThrough obs := fun p r e => hS p p.prop r r.prop e
  refine answer_of_bits b (extend obs labels (fun _ => y)) (fun p hp => ?_) ?_
  · exact hf.extend_apply (fun _ => y) ⟨p, hp⟩
  · by_cases h : ∃ p : S, obs p = address b q
    · obtain ⟨p, hp⟩ := h
      have hv := hf.extend_apply (fun _ => y) p
      rw [hp] at hv
      exact hv.trans (hq p p.prop hp)
    · exact extend_apply' labels (fun _ => y) _ h

private theorem answer_of_free {S : Set (Word X)} {L : Word X → Y} {q : Word X}
    (b : Encoder (X := X))
    (hS : ∀ p ∈ S, ∀ r ∈ S, address b p = address b r → L p = L r)
    (hq : ∀ p ∈ S, address b p ≠ address b q) (y : Y) :
    y ∈ answers S L q :=
  answer_of_code b hS y (fun p hp h => (hq p hp h).elim)

private theorem two_of_all [Nontrivial Y] {T : Set Y} (h : ∀ y, y ∈ T) :
    ∃ a ∈ T, ∃ b ∈ T, a ≠ b := by
  obtain ⟨a, b, hab⟩ := exists_pair_ne Y
  exact ⟨a, h a, b, h b, hab⟩

private theorem card_le_three_triple {S : Finset (Word X)} (hcard : S.card ≤ 3)
    {p r s : Word X} (hp : p ∈ S) (hr : r ∈ S) (hs : s ∈ S)
    (hpr : p ≠ r) (hps : p ≠ s) (hrs : r ≠ s) :
    ∀ t ∈ S, t = p ∨ t = r ∨ t = s := by
  classical
  have hsub : ({p, r, s} : Finset (Word X)) ⊆ S := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> assumption
  have he := Finset.eq_of_subset_of_card_le hsub
    (show S.card ≤ ({p, r, s} : Finset (Word X)).card by simpa [hpr, hps, hrs] using hcard)
  intro t ht
  simpa [← he] using ht

private noncomputable def mark (q : Word X) : Encoder (X := X) :=
  fun i a => @decide (a ≠ q i) (Classical.propDecidable _)

private theorem mark_true (q p : Word X) (i : I) :
    address (mark q) p i = true ↔ p i ≠ q i := by
  classical
  simp [address, mark]

private theorem mark_q (q : Word X) (i : I) :
    address (mark q) q i = false := by
  classical
  simp [address, mark]

private theorem mark_free {p q : Word X} (h : p ≠ q) :
    address (mark q) p ≠ address (mark q) q := by
  intro he
  apply h
  funext i
  by_contra hn
  have hv := congrFun he i
  rw [(mark_true q p i).2 hn, mark_q] at hv
  cases hv

private theorem unseen_axis [Nontrivial Y] {S : Finset (Word X)} {L : Word X → Y} {q : Word X}
    (hcard : S.card ≤ 3) (i : I) (hi : ∀ p ∈ S, p i ≠ q i)
    (F : Realized X Y) (hF : ∀ p ∈ S, F.val p = L p) :
    (answers (↑S) L q).Nontrivial := by
  classical
  obtain ⟨b, H, hEq⟩ := F.prop
  have hFit (p) (hp : p ∈ S) : H (address b p) = L p :=
    (congrFun hEq p).trans (hF p hp)
  let bn (t : Bool) : Encoder (X := X) :=
    Function.update b i (fun a => if a = q i then t else b i a)
  let atQ (t : Bool) := address (bn t) q
  have sample_addr (t) (p) (hp : p ∈ S) : address (bn t) p = address b p := by
    funext j
    by_cases h : j = i
    · subst j
      simp [bn, address, hi p hp]
    · simp [bn, address, Function.update_of_ne h]
  have same_rest (t) (j) (hj : j ≠ i) : atQ t j = address b q j := by
    simp [atQ, bn, address, Function.update_of_ne hj]
  have at_i (t) : atQ t i = t := by simp [atQ, bn, address]
  have distinct : atQ false ≠ atQ true := by
    intro e
    have h := congrFun e i
    rw [at_i, at_i] at h
    cases h
  have realize (t) : H (atQ t) ∈ answers (↑S) L q :=
    answer_of_bits (bn t) H (fun p hp => (congrArg H (sample_addr t p hp)).trans (hFit p hp)) rfl
  by_cases hdiff : H (atQ false) ≠ H (atQ true)
  · exact ⟨_, realize false, _, realize true, hdiff⟩
  push Not at hdiff
  by_cases occupied : ∀ t, ∃ p ∈ S, address b p = atQ t
  · obtain ⟨p, hp, hpa⟩ := occupied false
    obtain ⟨r, hr, hra⟩ := occupied true
    have hpr : p ≠ r := fun e => distinct (hpa.symm.trans (e ▸ hra))
    have hl : L p = L r := by rw [← hFit p hp, ← hFit r hr, hpa, hra, hdiff]
    let b' : Encoder (X := X) := Function.update b i (mark q i)
    have rest (x) (j) (hj : j ≠ i) : address b' x j = address b x j := by
      simp [b', address, Function.update_of_ne hj]
    have site (x) : address b' x i = address (mark q) x i := by simp [b', address]
    have hasSite (x) (hx : x ∈ S) : address b' x i = true := by
      rw [site, mark_true]
      exact hi x hx
    have leading (x) (t : Bool)
        (e : address b' x = address b' p) (ht : address b x i = t) :
        address b x = atQ t := by
      funext j
      by_cases hj : j = i
      · subst j
        exact ht.trans (at_i t).symm
      · rw [← rest x j hj, e, rest p j hj, hpa, same_rest false j hj, same_rest t j hj]
    have same_label (x) (hx : x ∈ S) (e : address b' x = address b' p) : L x = L p := by
      cases ht : address b x i
      · rw [← hFit x hx, ← hFit p hp, leading x false e ht, hpa]
      · rw [← hFit x hx, leading x true e ht, ← hra, hFit r hr, hl]
    have hrp : address b' r = address b' p := by
      funext j
      by_cases hj : j = i
      · subst j
        rw [hasSite r hr, hasSite p hp]
      · rw [rest r j hj, rest p j hj, hra, hpa, same_rest false j hj, same_rest true j hj]
    have good (x) (hx : x ∈ S) (y) (hy : y ∈ S)
        (e : address b' x = address b' y) : L x = L y := by
      by_cases hxp : address b' x = address b' p
      · exact (same_label x hx hxp).trans (same_label y hy (e.symm.trans hxp)).symm
      · have hne (z) (hz : address b' z ≠ address b' p) : z ≠ p ∧ z ≠ r :=
          ⟨fun h => hz (h ▸ rfl), fun h => hz (h ▸ hrp)⟩
        obtain ⟨hxp', hxr'⟩ := hne x hxp
        obtain ⟨hyp', hyr'⟩ := hne y (fun h => hxp (e.trans h))
        rcases card_le_three_triple hcard hp hr hx hpr hxp'.symm hxr'.symm y hy with he | he | he
        · exact (hyp' he).elim
        · exact (hyr' he).elim
        · exact congrArg L he.symm
    apply two_of_all
    intro y
    apply answer_of_free b' good _ y
    intro x hx e
    have h := congrFun e i
    rw [hasSite x hx, site q, mark_q] at h
    cases h
  · push Not at occupied
    obtain ⟨t, ht⟩ := occupied
    apply two_of_all
    intro y
    refine answer_of_free (bn t) (fun p hp r hr e => ?_) (fun p hp e => ?_) y
    · rw [sample_addr t p hp, sample_addr t r hr] at e
      rw [← hFit p hp, ← hFit r hr, e]
    · exact ht p hp ((sample_addr t p hp).symm.trans e)

private theorem third_outside_support {S : Finset (Word X)} {q p r s : Word X}
    (hcard : S.card ≤ 3) (seen : ∀ j, ∃ t ∈ S, t j = q j)
    (hp : p ∈ S) (hr : r ∈ S) (hs : s ∈ S)
    (hpr : p ≠ r) (hsp : s ≠ p) (hsr : s ≠ r)
    (he : address (mark q) p = address (mark q) r)
    {j : I} (hj : p j ≠ q j) : s j = q j := by
  obtain ⟨t, ht, htv⟩ := seen j
  have hrj : r j ≠ q j := (mark_true q r j).1 (by
    rw [← congrFun he j]
    exact (mark_true q p j).2 hj)
  rcases card_le_three_triple hcard hp hr hs hpr hsp.symm hsr.symm t ht with h | h | h
  · exact (hj (h ▸ htv)).elim
  · exact (hrj (h ▸ htv)).elim
  · exact h ▸ htv

private theorem split_support {S : Finset (Word X)} {L : Word X → Y}
    {q p r : Word X} (hcard : S.card ≤ 3) (hq : q ∉ S)
    (seen : ∀ j, ∃ t ∈ S, t j = q j) (hp : p ∈ S) (hr : r ∈ S) (hpr : p ≠ r)
    (he : address (mark q) p = address (mark q) r) :
    L r ∈ answers (↑S) L q := by
  classical
  obtain ⟨i, hi⟩ : ∃ i, p i ≠ r i := by
    by_contra hn
    push Not at hn
    exact hpr (funext hn)
  have hpi : p i ≠ q i := by
    intro h
    have hri : r i ≠ q i := by simpa [h] using hi.symm
    have hm := congrFun he i
    rw [(mark_true q r i).2 hri] at hm
    exact ((mark_true q p i).1 hm) h
  let b : Encoder (X := X) := Function.update (mark q) i (fun a => decide (a = p i))
  have at_rest (z : Word X) (j : I) (hj : j ≠ i) :
      address b z j = address (mark q) z j := by
    simp [b, address, Function.update_of_ne hj]
  have pb : address b p i = true := by simp [address, b]
  have rb : address b r i = false := by simp [address, b, hi.symm]
  have qb : address b q i = false := by simp [address, b, hpi.symm]
  have p_ne_r : address b p ≠ address b r := by
    intro e
    have h := congrFun e i
    rw [pb, rb] at h
    cases h
  have p_ne_q : address b p ≠ address b q := by
    intro e
    have h := congrFun e i
    rw [pb, qb] at h
    cases h
  have third_separated (s : Word X) (hs : s ∈ S) (hsp : s ≠ p) (hsr : s ≠ r) :
      address b s ≠ address b p ∧ address b s ≠ address b r ∧ address b s ≠ address b q := by
    obtain ⟨j, hj⟩ : ∃ j, s j ≠ q j := by
      by_contra hn
      push Not at hn
      exact hq (funext hn ▸ hs)
    have hpj : p j = q j := by
      by_contra hn
      exact hj (third_outside_support hcard seen hp hr hs hpr hsp hsr he hn)
    have hji : j ≠ i := fun e => hpi (e ▸ hpj)
    have hz : address b q j = false := by rw [at_rest q j hji, mark_q]
    have hpb : address b p j = false := by
      rw [at_rest p j hji]
      simp [address, mark, hpj]
    have hrb : address b r j = false := by
      rwa [at_rest r j hji, ← congrFun he j, ← at_rest p j hji]
    have hsb : address b s j = true :=
      (at_rest s j hji).trans ((mark_true q s j).2 hj)
    refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
    · have h := congrFun e j
      rw [hsb, hpb] at h
      cases h
    · have h := congrFun e j
      rw [hsb, hrb] at h
      cases h
    · have h := congrFun e j
      rw [hsb, hz] at h
      cases h
  refine answer_of_code b (fun x hx y hy e => ?_) (L r) (fun x hx e => ?_)
  · by_cases h : ∃ s ∈ S, s ≠ p ∧ s ≠ r
    · obtain ⟨s, hs, hsp, hsr⟩ := h
      have hsne := third_separated s hs hsp hsr
      have hxt := card_le_three_triple hcard hp hr hs hpr hsp.symm hsr.symm x hx
      have hyt := card_le_three_triple hcard hp hr hs hpr hsp.symm hsr.symm y hy
      grind
    · have only (z) (hz : z ∈ S) : z = p ∨ z = r := by
        by_contra hn
        push Not at hn
        exact h ⟨z, hz, hn⟩
      have hxt := only x hx
      have hyt := only y hy
      grind
  · by_cases hxp : x = p
    · exact (p_ne_q (hxp ▸ e)).elim
    · by_cases hxr : x = r
      · exact congrArg L hxr
      · exact ((third_separated x hx hxp hxr).2.2 e).elim

/-- At most three realizable point labels leave at least two answers at any omitted input. -/
theorem three_samples_ambiguous [Nontrivial Y]
    (S : Finset (Word X)) (L : Word X → Y) (q : Word X)
    (hq : q ∉ S) (hcard : S.card ≤ 3)
    (F : Realized X Y) (hF : ∀ p ∈ S, F.val p = L p) :
    (answers (↑S) L q).Nontrivial := by
  classical
  by_cases seen : ∀ i, ∃ p ∈ S, p i = q i
  · by_cases compat : ∀ p ∈ S, ∀ r ∈ S,
        address (mark q) p = address (mark q) r → L p = L r
    · exact two_of_all (answer_of_free (mark q) compat (fun p hp =>
        mark_free (fun e => hq (e ▸ hp))))
    · push Not at compat
      obtain ⟨p, hp, r, hr, he, hne⟩ := compat
      have hpr : p ≠ r := fun e => hne (congrArg L e)
      exact ⟨_, split_support hcard hq seen hr hp hpr.symm he.symm,
        _, split_support hcard hq seen hp hr hpr he, hne⟩
  · push Not at seen
    obtain ⟨i, hi⟩ := seen
    exact unseen_axis hcard i hi F hF

/-- A block with three distinct values and a different block with two. -/
def HasForcingBlocks (X : I → Type v) : Prop :=
  ∃ i j : I, i ≠ j ∧ (∃ a b c : X i, a ≠ b ∧ a ≠ c ∧ b ≠ c) ∧ Nontrivial (X j)

private theorem marker_injective_of_no_triple {i : I} (q : Word X)
    (h : ¬∃ a b c : X i, a ≠ b ∧ a ≠ c ∧ b ≠ c) : Injective (mark q i) := by
  intro a b he
  by_contra hab
  have comp (v : X i) : mark q i v = true ↔ v ≠ q i := by
    classical
    simp [mark]
  by_cases ha : a = q i
  · have hb : b ≠ q i := fun e => hab (ha.trans e.symm)
    exact ((comp a).1 (he.trans ((comp b).2 hb))) ha
  · have hb : b ≠ q i := (comp b).1 (he.symm.trans ((comp a).2 ha))
    exact h ⟨a, b, q i, hab, ha, hb⟩

/-- If the two requisite blocks are absent, every realizable sample omitting the
query leaves two answers, even if the sample is infinite. -/
theorem ambiguous_without_forcing_blocks [Nontrivial Y] {S : Set (Word X)} {L : Word X → Y}
    {q : Word X} (hq : q ∉ S) (h : ¬HasForcingBlocks X)
    (F : Realized X Y) (hF : ∀ p ∈ S, F.val p = L p) :
    (answers S L q).Nontrivial := by
  classical
  by_cases big : ∃ i, ∃ a b c : X i, a ≠ b ∧ a ≠ c ∧ b ≠ c
  · obtain ⟨i, hi⟩ := big
    have subsingleton (j : I) (hj : j ≠ i) : Subsingleton (X j) := by
      by_contra hs
      exact h ⟨i, j, hj.symm, hi, not_subsingleton_iff_nontrivial.mp hs⟩
    have ext (p r : Word X) (e : p i = r i) : p = r := by
      funext j
      by_cases hj : j = i
      · subst j
        exact e
      · exact (subsingleton j hj).allEq _ _
    obtain ⟨b, H, hEq⟩ := F.prop
    let atBit (t : Bool) : I → Bool := Function.update (address b q) i t
    have rest (x : Word X) (j : I) (hj : j ≠ i) : x j = q j :=
      (subsingleton j hj).allEq _ _
    have enc (x : Word X) : address b x = atBit (b i (x i)) := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [address, atBit]
      · simp [address, atBit, Function.update_of_ne hj, rest x j hj]
    let b' (v : Bool) : Encoder (X := X) :=
      Function.update b i (fun a => if a = q i then v else b i a)
    have fit (v : Bool) (x : Word X) (hx : x ∈ S) :
        H (address (b' v) x) = L x := by
      have hv : x i ≠ q i := fun e => hq (ext x q e ▸ hx)
      have hb : address (b' v) x = address b x := by
        funext j
        by_cases hj : j = i
        · subst j
          simp [address, b', hv]
        · simp [address, b', Function.update_of_ne hj]
      rw [hb]
      exact (congrFun hEq x).trans (hF x hx)
    have at_q (v : Bool) : address (b' v) q = atBit v := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [address, b', atBit]
      · simp [address, b', atBit, Function.update_of_ne hj]
    by_cases hn : H (atBit false) = H (atBit true)
    · have same (x) (hx : x ∈ S) : L x = H (atBit false) := by
        rw [← hF x hx, ← congrFun hEq x]
        change H (address b x) = _
        rw [enc x]
        cases b i (x i) <;> simp_all
      exact two_of_all (answer_of_free (mark q) (fun x hx y hy _ =>
        (same x hx).trans (same y hy).symm) (fun x hx => mark_free (fun e => hq (e ▸ hx))))
    · exact ⟨_, answer_of_bits (b' false) H (fit false) (congrArg H (at_q false)),
        _, answer_of_bits (b' true) H (fit true) (congrArg H (at_q true)), hn⟩
  · have hinj : Injective (address (mark q)) := by
      intro p r he
      funext i
      exact marker_injective_of_no_triple q (fun hi => big ⟨i, hi⟩) (congrFun he i)
    exact two_of_all (answer_of_free (mark q) (fun p _ r _ e => congrArg L (hinj e))
      (fun p hp e => hq (hinj e ▸ hp)))

private theorem triple_at {A : Type*} {a b c : A}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (q : A) :
    ∃ u v : A, u ≠ v ∧ u ≠ q ∧ v ≠ q := by
  by_cases ha : a = q
  · exact ⟨b, c, hbc, ha ▸ hab.symm, ha ▸ hac.symm⟩
  · by_cases hb : b = q
    · exact ⟨a, c, hac, ha, hb ▸ hbc.symm⟩
    · exact ⟨a, b, hab, ha, hb⟩

private theorem four_force [Nontrivial Y] (q : Word X) (y₁ : Y) (h : HasForcingBlocks X) :
    ∃ (S : Finset (Word X)), S.card = 4 ∧ q ∉ S ∧
      ∃ L : Word X → Y, answers (↑S) L q = {y₁} := by
  classical
  obtain ⟨i, j, hij, ⟨a₀, a₁, a₂, h₀₁, h₀₂, h₁₂⟩, ht⟩ := h
  obtain ⟨a, b, hab, haq, hbq⟩ := triple_at h₀₁ h₀₂ h₁₂ (q i)
  obtain ⟨c, hc⟩ := @exists_ne (X j) ht (q j)
  obtain ⟨y₀, hy⟩ := exists_ne y₁
  let base := Function.update q j c
  let p₀ := Function.update base i a
  let p₁ := Function.update base i b
  let p₂ := base
  let p₃ := Function.update q i a
  have at_i :
      p₀ i = a ∧ p₁ i = b ∧ p₂ i = q i ∧ p₃ i = a := by
    simp [p₀, p₁, p₂, p₃, base, Function.update_of_ne hij]
  have at_j :
      p₀ j = c ∧ p₁ j = c ∧ p₂ j = c ∧ p₃ j = q j := by
    simp [p₀, p₁, p₂, p₃, base, Function.update_of_ne hij.symm]
  have h01 : p₀ ≠ p₁ := fun e => hab (at_i.1.symm.trans
    ((congrFun e i).trans at_i.2.1))
  have h02 : p₀ ≠ p₂ := fun e => haq (at_i.1.symm.trans
    ((congrFun e i).trans at_i.2.2.1))
  have h12 : p₁ ≠ p₂ := fun e => hbq (at_i.2.1.symm.trans
    ((congrFun e i).trans at_i.2.2.1))
  have before (p : Word X) (hp : p j = c) : p ≠ q ∧ p ≠ p₃ :=
    ⟨fun e => hc (hp.symm.trans (congrFun e j)),
     fun e => hc (hp.symm.trans ((congrFun e j).trans at_j.2.2.2))⟩
  have h0 := before p₀ at_j.1
  have h1 := before p₁ at_j.2.1
  have h2 := before p₂ at_j.2.2.1
  have h3 : p₃ ≠ q := fun e => haq (at_i.2.2.2.symm.trans (congrFun e i))
  let S : Finset (Word X) := {p₀, p₁, p₂, p₃}
  let bits : Encoder (X := X) :=
    Function.update (mark q) i (fun x => decide (x = b))
  let H (e : I → Bool) := if e i = e j then y₁ else y₀
  let L := evaluate bits H
  have ei (x : X i) : bits i x = decide (x = b) := by simp [bits]
  have ej (x : X j) : bits j x = decide (x ≠ q j) := by
    simp [bits, mark, Function.update_of_ne hij.symm]
  have vp₀ : L p₀ = y₀ := by simp [L, evaluate, H, ei, ej, at_i.1, at_j.1, hab, hc]
  have vp₁ : L p₁ = y₁ := by simp [L, evaluate, H, ei, ej, at_i.2.1, at_j.2.1, hc]
  have vp₂ : L p₂ = y₀ := by
    simp [L, evaluate, H, ei, ej, at_i.2.2.1, at_j.2.2.1, hbq.symm, hc]
  have vp₃ : L p₃ = y₁ := by simp [L, evaluate, H, ei, ej, at_i.2.2.2, at_j.2.2.2, hab]
  have vq : L q = y₁ := by simp [L, evaluate, H, ei, ej, hbq.symm]
  refine ⟨S, by simp [S, h01, h02, h0.2, h12, h1.2, h2.2],
    by simp [S, h0.1.symm, h1.1.symm, h2.1.symm, h3.symm], L, ?_⟩
  ext y
  constructor
  · rintro ⟨F, hF, hyq⟩
    obtain ⟨d, K, hde⟩ := F.prop
    have v₀ : evaluate d K p₀ = y₀ :=
      (congrFun hde p₀).trans ((hF p₀ (by simp [S])).trans vp₀)
    have v₁ : evaluate d K p₁ = y₁ :=
      (congrFun hde p₁).trans ((hF p₁ (by simp [S])).trans vp₁)
    have v₂ : evaluate d K p₂ = y₀ :=
      (congrFun hde p₂).trans ((hF p₂ (by simp [S])).trans vp₂)
    have v₃ : evaluate d K p₃ = y₁ :=
      (congrFun hde p₃).trans ((hF p₃ (by simp [S])).trans vp₃)
    have first : d i a ≠ d i b := by
      intro e
      apply hy
      rw [← v₀, ← v₁]
      apply congrArg K
      funext k
      by_cases hk : k = i
      · subst k
        simpa [at_i.1, at_i.2.1] using e
      · simp [p₀, p₁, Function.update_of_ne hk]
    have second : d i (q i) ≠ d i b := by
      intro e
      apply hy
      rw [← v₂, ← v₁]
      apply congrArg K
      funext k
      by_cases hk : k = i
      · subst k
        simpa [at_i.2.2.1, at_i.2.1] using e
      · simp [p₂, p₁, Function.update_of_ne hk]
    have same : d i (q i) = d i a := by
      cases hb : d i b <;> cases hq' : d i (q i) <;> cases ha : d i a <;> simp_all
    have e : evaluate d K q = evaluate d K p₃ := by
      apply congrArg K
      funext k
      by_cases hk : k = i
      · subst k
        simpa [at_i.2.2.2] using same
      · simp [p₃, Function.update_of_ne hk]
    exact hyq.symm.trans ((congrFun hde q).symm.trans (e.trans v₃))
  · intro h
    have e : y = y₁ := h
    subst y
    exact answer_of_bits bits H (fun _ _ => rfl) vq

/-- A budget can force one unseen output exactly at four or more samples and
with a three-valued block and a different nontrivial block. -/
theorem sharp_point_budget [Nontrivial Y] (q : Word X) (y : Y) (k : ℕ) :
    (∃ (S : Finset (Word X)), S.card ≤ k ∧ q ∉ S ∧
      ∃ L : Word X → Y, answers (↑S) L q = {y}) ↔
        4 ≤ k ∧ HasForcingBlocks X := by
  classical
  constructor
  · rintro ⟨S, hS, hq, L, he⟩
    have hy : y ∈ answers (↑S) L q := by simp [he]
    obtain ⟨F, hF, _⟩ := hy
    have hsingle : ¬(answers (↑S) L q).Nontrivial := by simp [he]
    constructor
    · by_contra h
      exact hsingle (three_samples_ambiguous S L q hq (by omega) F hF)
    · by_contra h
      exact hsingle (ambiguous_without_forcing_blocks hq h F hF)
  · rintro ⟨hk, hb⟩
    obtain ⟨S, hS, hq, L, he⟩ := four_force q y hb
    exact ⟨S, hS.le.trans hk, hq, L, he⟩

end D5.S3.Observer.Separation.BooleanBlockUnseenPoint
