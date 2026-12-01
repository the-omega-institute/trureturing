/- GID: D5/S1/Words/Complexity/SturmianBalance
   generality: G
   mirror-B: D5/B/S1/Words/Complexity/SturmianBalance
   mirror-E: none(waiver:pure-word-combinatorics)
   anchors: []
   utility: none
   digest: A one-sided binary word with factor complexity n + 1 is balanced. -/

import D5.S1.Words.Complexity.MorseHedlundConverse

/-!
# Balance from Sturmian factor complexity

This is the complexity-to-balance direction of the classical Morse–Hedlund
characterization of Sturmian words. A shortest unbalanced pair has a common
palindromic interior. Its two right extensions determine a unique right-special
factor. Between successive occurrences of this factor, the intervening factors
of its length are distinct. The complexity bound makes the return short enough
that the palindrome identifies the letters leaving and entering the two occurrences.

Reference: M. Morse and G. A. Hedlund, *Symbolic Dynamics II. Sturmian
Trajectories*, American Journal of Mathematics 62 (1940), 1–42.
-/

namespace D5.S1.Words.Complexity

open scoped BigOperators

/-- The number of true letters in the length-`n` factor starting at `i`. -/
def factorTrueCount (u : ℕ → Bool) (i n : ℕ) : ℤ :=
  ∑ k ∈ Finset.range n, if u (i + k) then 1 else 0

private theorem count_split (u : ℕ → Bool) (i m n : ℕ) :
    factorTrueCount u i (m + n) = factorTrueCount u i m + factorTrueCount u (i + m) n := by
  simp only [factorTrueCount, Finset.sum_range_add, Nat.add_assoc]

private theorem count_one (u : ℕ → Bool) (i : ℕ) :
    factorTrueCount u i 1 = if u i then 1 else 0 := by
  simp only [factorTrueCount, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.add_zero]

private theorem right_special_unique_of_complexity
    (u : ℕ → Bool) (n : ℕ)
    (h₀ : (wordFactorSet u n).card = n + 1)
    (h₁ : (wordFactorSet u (n + 1)).card = n + 2)
    (a b c d : Fin (n + 1) → Bool)
    (ha : a ∈ wordFactorSet u (n + 1)) (hb : b ∈ wordFactorSet u (n + 1))
    (hc : c ∈ wordFactorSet u (n + 1)) (hd : d ∈ wordFactorSet u (n + 1))
    (hab : a ≠ b) (hcd : c ≠ d)
    (habPrefix : (fun k : Fin n => a k.castSucc) = fun k : Fin n => b k.castSucc)
    (hcdPrefix : (fun k : Fin n => c k.castSucc) = fun k : Fin n => d k.castSucc) :
    (fun k : Fin n => a k.castSucc) = fun k : Fin n => c k.castSucc := by
  classical
  by_contra hne
  let shorten (w : Fin (n + 1) → Bool) (k : Fin n) : Bool := w k.castSucc
  change shorten a ≠ shorten c at hne
  change shorten a = shorten b at habPrefix
  change shorten c = shorten d at hcdPrefix
  have hac : a ≠ c := fun h => hne (congrArg shorten h)
  have hbc : b ≠ c := fun h => hne (habPrefix.trans (congrArg shorten h))
  have hda : d ≠ a := fun h => hne ((congrArg shorten h.symm).trans hcdPrefix.symm)
  let t := (wordFactorSet u (n + 1)).erase a |>.erase c
  have ht : t.card = n := by
    have hcm : c ∈ (wordFactorSet u (n + 1)).erase a :=
      Finset.mem_erase.mpr ⟨hac.symm, hc⟩
    rw [show t = ((wordFactorSet u (n + 1)).erase a).erase c by rfl,
      Finset.card_erase_of_mem hcm, Finset.card_erase_of_mem ha, h₁]
    omega
  have hs : wordFactorSet u n ⊆ t.image shorten := by
    intro w hw
    obtain ⟨i, rfl⟩ := mem_wordFactorSet.mp hw
    let v := wordFactor u (n + 1) i
    have hv : v ∈ wordFactorSet u (n + 1) := mem_wordFactorSet.mpr ⟨i, rfl⟩
    have hvPrefix : shorten v = wordFactor u n i := rfl
    rw [← hvPrefix]
    by_cases eva : v = a
    · exact Finset.mem_image.mpr ⟨b, Finset.mem_erase.mpr ⟨hbc,
        Finset.mem_erase.mpr ⟨hab.symm, hb⟩⟩, habPrefix.symm.trans (congrArg shorten eva.symm)⟩
    by_cases evc : v = c
    · exact Finset.mem_image.mpr ⟨d, Finset.mem_erase.mpr ⟨hcd.symm,
        Finset.mem_erase.mpr ⟨hda, hd⟩⟩, hcdPrefix.symm.trans (congrArg shorten evc.symm)⟩
    exact Finset.mem_image.mpr ⟨v, Finset.mem_erase.mpr ⟨evc, Finset.mem_erase.mpr ⟨eva, hv⟩⟩, rfl⟩
  have hcard := (Finset.card_le_card hs).trans (Finset.card_image_le (f := shorten))
  rw [h₀, ht] at hcard
  omega

private theorem right_special_unique {u : ℕ → Bool}
    (h : ∀ n, (wordFactorSet u n).card = n + 1) {n i j p q : ℕ}
    (hij : wordFactor u n i = wordFactor u n j) (hne : u (i + n) ≠ u (j + n))
    (hpq : wordFactor u n p = wordFactor u n q) (hne' : u (p + n) ≠ u (q + n)) :
    wordFactor u n i = wordFactor u n p := by
  have occurs (s : ℕ) : wordFactor u (n + 1) s ∈ wordFactorSet u (n + 1) :=
    mem_wordFactorSet.mpr ⟨s, rfl⟩
  have distinct {s t : ℕ} (hst : u (s + n) ≠ u (t + n)) :
      wordFactor u (n + 1) s ≠ wordFactor u (n + 1) t :=
    fun eq => hst (congrFun eq (Fin.last n))
  exact right_special_unique_of_complexity u n (h n) (h (n + 1))
    _ _ _ _ (occurs i) (occurs j) (occurs p) (occurs q)
    (distinct hne) (distinct hne') hij hpq

private theorem occurs_after {u : ℕ → Bool}
    (h : ∀ n, (wordFactorSet u n).card = n + 1) (s n i : ℕ) :
    ∃ j, s ≤ j ∧ wordFactor u n j = wordFactor u n i := by
  classical
  let v := fun k => u (s + k)
  have hv : ¬ EventuallyPeriodicWord v := by
    intro hp
    have hp' : EventuallyPeriodicWord u := by
      obtain ⟨start, period, hperiod, heq⟩ := hp
      exact ⟨s + start, period, hperiod, fun t => by
        simpa only [v, Nat.add_assoc] using heq t⟩
    obtain ⟨C, hC⟩ :=
      MorseHedlundConverse.factor_complexity_bddAbove_of_eventuallyPeriodic u hp'
    have hbound := hC C
    rw [h C] at hbound
    omega
  have hsub : wordFactorSet v n ⊆ wordFactorSet u n := by
    intro w hw
    obtain ⟨j, rfl⟩ := mem_wordFactorSet.mp hw
    exact mem_wordFactorSet.mpr ⟨s + j, funext fun k => by simp [wordFactor, v, Nat.add_assoc]⟩
  have heq := Finset.eq_of_subset_of_card_le hsub
    ((h n).le.trans (factor_complexity_ge_add_one_of_not_eventuallyPeriodic v hv n))
  have hw : wordFactor u n i ∈ wordFactorSet v n := by
    rw [heq]
    exact mem_wordFactorSet.mpr ⟨i, rfl⟩
  obtain ⟨j, hj⟩ := mem_wordFactorSet.mp hw
  refine ⟨s + j, by omega, ?_⟩
  funext k
  simpa only [wordFactor, v, Nat.add_assoc] using congrFun hj.symm k

private theorem short_return {u : ℕ → Bool}
    (h : ∀ n, (wordFactorSet u n).card = n + 1) {m i j p q : ℕ}
    (hspecial : wordFactor u m i = wordFactor u m j) (hletters : u (i + m) ≠ u (j + m))
    (hq : wordFactor u m q = wordFactor u m i)
    (hpq : p < q) (hfirst : ∀ t, p < t → t < q → wordFactor u m t ≠ wordFactor u m i) :
    q - p ≤ m + 1 := by
  classical
  have step {a b : ℕ} (ha : p < a) (haq : a < q)
      (he : wordFactor u m a = wordFactor u m b) :
      wordFactor u m (a + 1) = wordFactor u m (b + 1) := by
    have hl : u (a + m) = u (b + m) := by
      by_contra hn
      exact hfirst a ha haq (right_special_unique h he hn hspecial hletters)
    funext k
    have hk : k.val < m := k.isLt
    by_cases hkm : k.val + 1 < m
    · simpa only [wordFactor, Nat.add_assoc, Nat.add_comm 1 k.val] using
        congrFun he ⟨k.val + 1, hkm⟩
    · have hkm' : 1 + k.val = m := by omega
      simpa only [wordFactor, Nat.add_assoc, hkm'] using hl
  let interior := (wordFactorSet u m).erase (wordFactor u m i)
  let f : Fin (q - p - 1) → ↥interior := fun k =>
    ⟨wordFactor u m (p + 1 + k.val), Finset.mem_erase.mpr
      ⟨hfirst _ (by omega) (by have := k.isLt; omega), mem_wordFactorSet.mpr ⟨_, rfl⟩⟩⟩
  have hinj : Function.Injective f := by
    intro a b he
    have ordered {a b : Fin (q - p - 1)} (hab : a < b) (he : f a = f b) : False := by
      let l := p + 1 + a.val
      let r := p + 1 + b.val
      have hab' : a.val < b.val := hab
      have hlr : l < r := by dsimp [l, r]; omega
      have hpl : p < l := by dsimp [l]; omega
      have hrq : r < q := by dsimp [r]; have := b.isLt; omega
      have halign (d : ℕ) (hd : d ≤ q - r) :
          wordFactor u m (l + d) = wordFactor u m (r + d) := by
        induction d with
        | zero => simpa only [Nat.add_zero] using congrArg Subtype.val he
        | succ d ih =>
            have hn := step (a := l + d) (b := r + d) (by omega) (by omega) (ih (by omega))
            simpa only [Nat.add_assoc] using hn
      have heq := halign (q - r) le_rfl
      rw [show r + (q - r) = q by omega, hq] at heq
      exact hfirst (l + (q - r)) (by omega) (by omega) heq
    rcases lt_trichotomy a b with hab | hab | hba
    · exact (ordered hab he).elim
    · exact hab
    · exact (ordered hba he.symm).elim
  have hc := Fintype.card_le_of_injective f hinj
  rw [Fintype.card_fin, Fintype.card_coe, Finset.card_erase_of_mem
    (mem_wordFactorSet.mpr ⟨i, rfl⟩), h m] at hc
  omega

private theorem return_letters_eq {u : ℕ → Bool} {m i p q : ℕ}
    (hpal : ∀ k < m, u (i + k) = u (i + (m - 1 - k)))
    (hp : wordFactor u m p = wordFactor u m i) (hq : wordFactor u m q = wordFactor u m i)
    (hpq : p < q) (hshort : q - p ≤ m + 1) :
    u (p + m) = u (q - 1) := by
  by_cases hm : q ≤ p + m
  · let k := p + m - q
    let l := q - 1 - p
    have hk : k < m := by dsimp [k]; omega
    have hl : l < m := by dsimp [l]; omega
    have he : m - 1 - k = l := by dsimp [k, l]; omega
    have ha := congrFun hq (⟨k, hk⟩ : Fin m)
    have hb := congrFun hp (⟨l, hl⟩ : Fin m)
    have hqk : q + k = p + m := by dsimp [k]; omega
    have hpl : p + l = q - 1 := by dsimp [l]; omega
    change u (q + k) = u (i + k) at ha
    change u (p + l) = u (i + l) at hb
    rw [← hqk, ha, hpal k hk, he, ← hb, hpl]
  · congr 1
    omega

private theorem mixed_extension {u : ℕ → Bool}
    (h : ∀ n, (wordFactorSet u n).card = n + 1) {m i j : ℕ}
    (hcenter : wordFactor u m i = wordFactor u m j)
    (hletters : u (i + m) ≠ u (j + m))
    (hpal : ∀ k < m, u (i + k) = u (i + (m - 1 - k))) :
    ∃ q, u q = u (i + m) ∧ wordFactor u m (q + 1) = wordFactor u m i ∧
      u (q + 1 + m) = u (j + m) := by
  classical
  have hex : ∃ q, i < q ∧ wordFactor u m q = wordFactor u m i ∧
      u (q + m) = u (j + m) := by
    obtain ⟨q, hq, he⟩ := occurs_after h (i + 1) (m + 1) j
    have hprefix : wordFactor u m q = wordFactor u m j := by
      funext k
      exact congrFun he k.castSucc
    exact ⟨q, by omega, hprefix.trans hcenter.symm, congrFun he (Fin.last m)⟩
  let q := Nat.find hex
  obtain ⟨hiq, hq, hqletter⟩ := Nat.find_spec hex
  let earlier := (Finset.range q).filter fun r => i ≤ r ∧ wordFactor u m r = wordFactor u m i
  have hi : i ∈ earlier := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hiq, le_rfl, rfl⟩
  let r := earlier.max' ⟨i, hi⟩
  have hr : r ∈ earlier := Finset.max'_mem _ _
  obtain ⟨hrq, hir, hre⟩ := Finset.mem_filter.mp hr
  have hlt : r < q := Finset.mem_range.mp hrq
  have hfirst (t : ℕ) (hrt : r < t) (htq : t < q) :
      wordFactor u m t ≠ wordFactor u m i := by
    intro ht
    have hm : t ∈ earlier := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr htq, by omega, ht⟩
    exact (not_lt_of_ge (earlier.le_max' t hm)) hrt
  have hl : u (r + m) = u (i + m) := by
    by_contra hn
    have hir' : i < r := by
      refine lt_of_le_of_ne hir ?_
      intro he
      exact hn (by rw [he])
    have hother : u (r + m) = u (j + m) := by
      revert hn hletters
      cases u (r + m) <;> cases u (i + m) <;> cases u (j + m) <;> simp
    exact (Nat.find_min hex hlt) ⟨hir', hre, hother⟩
  have hshort := short_return h hcenter hletters hq hlt hfirst
  have hret := return_letters_eq hpal hre hq hlt hshort
  refine ⟨q - 1, hret.symm.trans hl, ?_, ?_⟩
  · rwa [show q - 1 + 1 = q by omega]
  · rwa [show q - 1 + 1 = q by omega]

private theorem same_letter_of_count_one {u : ℕ → Bool} {i j : ℕ}
    (he : factorTrueCount u i 1 = factorTrueCount u j 1) : u i = u j := by
  simp only [count_one] at he
  revert he
  cases u i <;> cases u j <;> decide

private theorem letters_of_count_one_diff {u : ℕ → Bool} {i j : ℕ}
    (he : factorTrueCount u j 1 = factorTrueCount u i 1 + 1) :
    u i = false ∧ u j = true := by
  simp only [count_one] at he
  revert he
  cases u i <;> cases u j <;> decide

private theorem shortest_unbalanced_pair {u : ℕ → Bool} {n i j : ℕ}
    (hbad : factorTrueCount u i n + 1 < factorTrueCount u j n)
    (hshorter : ∀ t < n, ∀ a b, factorTrueCount u a t ≤ factorTrueCount u b t + 1) :
    ∃ m, n = m + 2 ∧ u i = false ∧ u j = true ∧
      u (i + 1 + m) = false ∧ u (j + 1 + m) = true ∧
      wordFactor u m (i + 1) = wordFactor u m (j + 1) ∧
      ∀ k < m, u (i + 1 + k) = u (i + 1 + (m - 1 - k)) := by
  have hn : 2 ≤ n := by
    by_contra! hn
    interval_cases n
    · simp [factorTrueCount] at hbad
    · simp only [count_one] at hbad
      revert hbad
      cases u i <;> cases u j <;> decide
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hn
  have he : n = m + 2 := by omega
  clear hm
  subst n
  let suffix (a t : ℕ) := factorTrueCount u (a + (m + 2 - t)) t
  have split (a t : ℕ) (ht : t ≤ m + 2) :
      factorTrueCount u a (m + 2) = factorTrueCount u a t + suffix a (m + 2 - t) := by
    have h₁ : t + (m + 2 - t) = m + 2 := by omega
    have h₂ : m + 2 - (m + 2 - t) = t := by omega
    simpa only [suffix, h₁, h₂] using count_split u a t (m + 2 - t)
  have pref (t : ℕ) (ht : 0 < t) (ht' : t < m + 2) :
      factorTrueCount u j t = factorTrueCount u i t + 1 := by
    have h₁ := split i t ht'.le
    have h₂ := split j t ht'.le
    have h₃ := hshorter (m + 2 - t) (by omega)
      (j + (m + 2 - (m + 2 - t))) (i + (m + 2 - (m + 2 - t)))
    change suffix j (m + 2 - t) ≤ suffix i (m + 2 - t) + 1 at h₃
    have h₄ := hshorter t ht' j i
    omega
  have suff (t : ℕ) (ht : 0 < t) (ht' : t < m + 2) :
      suffix j t = suffix i t + 1 := by
    have h₁ := split i (m + 2 - t) (by omega)
    have h₂ := split j (m + 2 - t) (by omega)
    rw [show m + 2 - (m + 2 - t) = t by omega] at h₁ h₂
    have h₃ := pref (m + 2 - t) (by omega) (by omega)
    have h₄ := hshorter t ht' (j + (m + 2 - t)) (i + (m + 2 - t))
    change suffix j t ≤ suffix i t + 1 at h₄
    omega
  have pref_eq_suff (t : ℕ) (ht : 0 < t) (ht' : t < m + 2) :
      factorTrueCount u i t = suffix i t := by
    have h₁ := hshorter t ht' j (i + (m + 2 - t))
    have h₂ := hshorter t ht' (j + (m + 2 - t)) i
    change factorTrueCount u j t ≤ suffix i t + 1 at h₁
    change suffix j t ≤ factorTrueCount u i t + 1 at h₂
    have h₃ := pref t ht ht'
    have h₄ := suff t ht ht'
    omega
  obtain ⟨hi, hj⟩ := letters_of_count_one_diff (pref 1 (by omega) (by omega))
  have hlast := suff 1 (by omega) (by omega)
  change factorTrueCount u (j + (m + 2 - 1)) 1 =
    factorTrueCount u (i + (m + 2 - 1)) 1 + 1 at hlast
  obtain ⟨hi', hj'⟩ := letters_of_count_one_diff hlast
  rw [show i + (m + 2 - 1) = i + 1 + m by omega] at hi'
  rw [show j + (m + 2 - 1) = j + 1 + m by omega] at hj'
  refine ⟨m, rfl, hi, hj, hi', hj', ?_, ?_⟩
  · funext k
    have hk := k.isLt
    have h₁ := pref (1 + k.val) (by omega) (by omega)
    have h₂ := pref (1 + k.val + 1) (by omega) (by omega)
    rw [count_split u i (1 + k.val) 1, count_split u j (1 + k.val) 1] at h₂
    exact same_letter_of_count_one (by
      rw [Nat.add_assoc i, Nat.add_assoc j]
      omega)
  · intro k hk
    have h₁ := pref_eq_suff (1 + k) (by omega) (by omega)
    have h₂ := pref_eq_suff (1 + k + 1) (by omega) (by omega)
    have hs : suffix i (1 + k + 1) =
        factorTrueCount u (i + 1 + (m - 1 - k)) 1 + suffix i (1 + k) := by
      have h₃ : i + (m + 2 - (1 + k + 1)) = i + 1 + (m - 1 - k) := by omega
      have h₄ : i + (m + 2 - (1 + k + 1)) + 1 = i + (m + 2 - (1 + k)) := by omega
      have hsplit := count_split u (i + (m + 2 - (1 + k + 1))) 1 (1 + k)
      rw [Nat.add_comm 1 (1 + k), h₄] at hsplit
      exact hsplit.trans (congrArg (· + suffix i (1 + k)) (congrArg (factorTrueCount u · 1) h₃))
    rw [count_split, hs] at h₂
    apply same_letter_of_count_one
    rw [Nat.add_assoc i]
    omega

/-- A binary word with exactly `n + 1` factors of each length is balanced. -/
theorem balanced_of_factor_complexity {u : ℕ → Bool}
    (h : ∀ n, (wordFactorSet u n).card = n + 1) (i j n : ℕ) :
    |factorTrueCount u i n - factorTrueCount u j n| ≤ 1 := by
  classical
  by_contra hn
  have hex : ∃ n, ∃ i j, factorTrueCount u i n + 1 < factorTrueCount u j n := by
    rw [abs_le] at hn
    exact ⟨n, by
      by_cases hi : factorTrueCount u i n + 1 < factorTrueCount u j n
      · exact ⟨i, j, hi⟩
      · exact ⟨j, i, by omega⟩⟩
  let len := Nat.find hex
  obtain ⟨a, b, hab⟩ := Nat.find_spec hex
  have hshorter (k : ℕ) (hk : k < len) (x y : ℕ) :
      factorTrueCount u x k ≤ factorTrueCount u y k + 1 := by
    by_contra! hbad
    exact (Nat.find_min hex hk) ⟨y, x, hbad⟩
  obtain ⟨m, _, ha, hb, hal, hbl, hcenter, hpal⟩ := shortest_unbalanced_pair hab hshorter
  have hletters : u (a + 1 + m) ≠ u (b + 1 + m) := by simp [hal, hbl]
  obtain ⟨p, hp, hpcenter, hpl⟩ := mixed_extension h hcenter hletters hpal
  have hpal' (k : ℕ) (hk : k < m) :
      u (b + 1 + k) = u (b + 1 + (m - 1 - k)) := by
    have hk' : m - 1 - k < m := by omega
    have h₁ := congrFun hcenter (⟨k, hk⟩ : Fin m)
    have h₂ := congrFun hcenter (⟨m - 1 - k, hk'⟩ : Fin m)
    exact h₁.symm.trans ((hpal k hk).trans h₂)
  obtain ⟨q, hq, hqcenter, hql⟩ := mixed_extension h hcenter.symm hletters.symm hpal'
  have prepend {s t : ℕ} (hst : u s = u t)
      (he : wordFactor u m (s + 1) = wordFactor u m (t + 1)) :
      wordFactor u (m + 1) s = wordFactor u (m + 1) t := by
    funext k
    refine Fin.cases ?_ (fun l => ?_) k
    · simpa only [wordFactor, Fin.val_zero, Nat.add_zero] using hst
    · simpa only [wordFactor, Fin.val_succ, Nat.add_assoc, Nat.add_comm 1 l.val] using
        congrFun he l
  have he := right_special_unique h
    (prepend (ha.trans (hp.trans hal).symm) hpcenter.symm)
    (by simpa [Nat.add_assoc, Nat.add_comm 1 m, hal, hbl] using
      (show u (a + 1 + m) ≠ u (p + 1 + m) by simp [hal, hpl, hbl]))
    (prepend (hb.trans (hq.trans hbl).symm) hqcenter.symm)
    (by simpa [Nat.add_assoc, Nat.add_comm 1 m, hal, hbl] using
      (show u (b + 1 + m) ≠ u (q + 1 + m) by simp [hbl, hql, hal]))
  have hzero := congrFun he (0 : Fin (m + 1))
  simp [wordFactor, ha, hb] at hzero

#print axioms balanced_of_factor_complexity

end D5.S1.Words.Complexity
