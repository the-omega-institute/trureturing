/- GID: D5/S3/Entropy/CsirmazIngleton/FiniteLaw
   generality: G
   mirror-B: D5/B/S3/Entropy/CsirmazIngleton/FiniteLaw
   mirror-E: none(waiver:kernel-checked-proof)
   anchors: []
   utility: none
   digest: Conditionally independent copies prove the finite Csirmaz journal inequality. -/

/-
proof_shape: content for journal_four_finite.
escape_witness: the indexed conditional product realizes the root and both child transports,
all independence premises, and the prefix defect estimate at every depth.
Direct dependencies: the conditioning estimates and finite products in FiniteSupport.
utility:none rationale: `Original`, `journalFour`, and `journal_four_finite` are
symbolic statements over arbitrary finite alphabets and laws. The public endpoint
`journal_four_finite` is consumed by `JournalEquationFour.journal_four_almostEntropic`;
no bounded enumeration, checker, numeric reduction, or certified instance is delivered.
-/

import D5.S3.Entropy.CsirmazIngleton.FiniteSupport

set_option autoImplicit false

namespace D5.S3.Entropy.CsirmazIngleton

open D5.S3.Divergence.ChainRule (marginal conditional)
open D5.S3.Entropy.Forgetting.CapacityMonotone (pushforward)
open D5.S3.Entropy.Forgetting.CompletionEntropyMinimality
  (pushforward_is_law marginal_eq_pushforward_fst)

noncomputable section
open scoped Classical

inductive Original where
  | x | y | a | b | c | d
  deriving DecidableEq

instance : Fintype Original :=
  Fintype.ofList [.x, .y, .a, .b, .c, .d] (by intro l; cases l <;> simp)

private inductive CopyLabel (n : ℕ) where
  | original (l : Original)
  | a (i : Fin n)
  | b (i : Fin n)
  deriving DecidableEq

namespace IndexedCopies

open Original

private abbrev Factor (n : ℕ) := Option (Option (Fin n ⊕ Fin n))
private abbrev ab {n : ℕ} : Factor n := none
private abbrev cd {n : ℕ} : Factor n := some none
private abbrev aFactor {n : ℕ} (i : Fin n) : Factor n := some (some (.inl i))
private abbrev bFactor {n : ℕ} (i : Fin n) : Factor n := some (some (.inr i))

private def owner {n : ℕ} : CopyLabel n → Option (Factor n)
  | .original .x | .original .y => none
  | .original .a | .original .b => some ab
  | .original .c | .original .d => some cd
  | .a i => some (aFactor i)
  | .b i => some (bFactor i)

private def side {n : ℕ} : CopyLabel n → Bool
  | .original .y | .original .b | .original .d | .b _ => true
  | _ => false

private abbrev vars (n : ℕ) (l : Original) : Finset (CopyLabel n) := {CopyLabel.original l}
private abbrev baseVars (n : ℕ) : Finset (CopyLabel n) := vars n x ∪ vars n y

variable {Ω V : Type*} [Fintype Ω] [Fintype V]
variable (p : Ω → ℝ) (f : Ω → Original → V)
variable (hp : (∀ ω, 0 ≤ p ω) ∧ ∑ ω, p ω = 1)

private abbrev xy (f : Ω → Original → V) (s : Ω) : V × V := (f s x, f s y)

private def baseMass := pushforward (xy f) p

private def leftMass := pushforward (fun s => (xy f s, (f s a, f s b))) p

private def rightMass := pushforward (fun s => (xy f s, (f s c, f s d))) p

private theorem left_base : marginal (leftMass p f) = baseMass p f := by
  rw [leftMass, marginal_eq_pushforward_fst, pushforward_comp]
  rfl

private theorem right_base : marginal (rightMass p f) = baseMass p f := by
  rw [rightMass, marginal_eq_pushforward_fst, pushforward_comp]
  rfl

private def kernel (n : ℕ) (z : V × V) (t : Factor n) : V × V → ℝ :=
  if t = cd then conditional (rightMass p f) z else conditional (leftMass p f) z

private def law (n : ℕ) := productLaw (baseMass p f) (kernel p f n)

private abbrev readout (n : ℕ) := productReadout (V := V) (owner (n := n)) side

private abbrev profile (n : ℕ) : Profile (CopyLabel n) := finiteProfile (law p f n) (readout n)

private theorem kernel_normalized (n : ℕ) (z : V × V) (hz : baseMass p f z ≠ 0) (t : Factor n) :
    ∑ u, kernel p f n z t u = 1 := by
  have h (r : (V × V) × (V × V) → ℝ) (hr : marginal r = baseMass p f) :
      ∑ u, conditional r z u = 1 := by
    simp only [conditional, ← Finset.sum_div]
    change marginal r z / marginal r z = 1
    rw [hr, div_self hz]
  by_cases ht : t = cd
  · simpa [kernel, ht] using h _ (right_base p f)
  · simpa [kernel, ht] using h _ (left_base p f)

include hp in
private theorem law_is_law (n : ℕ) :
    (∀ s, 0 ≤ law p f n s) ∧ ∑ s, law p f n s = 1 := by
  apply productLaw_is_law _ _ (pushforward_is_law _ _ hp) _ (kernel_normalized p f n)
  have h (r : (V × V) × (V × V) → ℝ) (hr : ∀ s, 0 ≤ r s) (z u : V × V) :
      0 ≤ conditional r z u := div_nonneg (hr _) (Finset.sum_nonneg fun _ _ => hr _)
  intro z t u
  by_cases ht : t = cd
  · rw [kernel, ite_eq_left ht]
    exact h (rightMass p f) (pushforward_is_law p _ hp).1 z u
  · rw [kernel, ite_eq_right ht]
    exact h (leftMass p f) (pushforward_is_law p _ hp).1 z u

private theorem restore_conditional (r : (V × V) × (V × V) → ℝ)
    (hr : ∀ s, 0 ≤ r s) (z u : V × V) :
    marginal r z * conditional r z u = r (z, u) := by
  by_cases hz : marginal r z = 0
  · have hu := (Finset.sum_eq_zero_iff_of_nonneg (fun v _ => hr (z, v))).mp hz u
      (Finset.mem_univ u)
    simp [hz, hu]
  · rw [conditional, mul_comm, div_mul_eq_mul_div, mul_div_cancel_right₀ _ hz]

include hp in
private theorem law_left (n : ℕ) :
    pushforward (fun s => (s.1, s.2 (ab (n := n)))) (law p f n) = leftMass p f := by
  funext zu
  obtain ⟨z, u⟩ := zu
  rw [law, pushforward_productLaw_pair _ _ (kernel_normalized p f n)]
  simpa [kernel, left_base] using
    restore_conditional (leftMass p f) (pushforward_is_law p _ hp).1 z u

include hp in
private theorem law_right (n : ℕ) :
    pushforward (fun s => (s.1, s.2 (cd (n := n)))) (law p f n) = rightMass p f := by
  funext zu
  obtain ⟨z, u⟩ := zu
  rw [law, pushforward_productLaw_pair _ _ (kernel_normalized p f n)]
  simpa [kernel, right_base] using
    restore_conditional (rightMass p f) (pushforward_is_law p _ hp).1 z u

private def abRead (s : (V × V) × (V × V)) : Original → V
  | .x => s.1.1
  | .y => s.1.2
  | .a => s.2.1
  | .b => s.2.2
  | _ => s.1.1

private def cdRead (s : (V × V) × (V × V)) : Original → V
  | .x => s.1.1
  | .y => s.1.2
  | .c => s.2.1
  | .d => s.2.2
  | _ => s.1.1

include hp in
private theorem profile_left (n : ℕ) (S : Finset Original) (hS : S ⊆ {x, y, a, b}) :
    profile p f n (S.image CopyLabel.original) = finiteProfile p f S := by
  change finiteProfile (law p f n) (readout n) (S.image CopyLabel.original) = _
  rw [finiteProfile_image]
  have hExtended :
      (fun s : (V × V) × (Factor n → V × V) =>
        S.restrict (fun l => readout n s (CopyLabel.original l))) =
        (fun z => S.restrict (abRead z)) ∘ (fun s => (s.1, s.2 (ab (n := n)))) := by
    funext s l
    have hl := hS l.2
    rcases l with ⟨l, _⟩
    cases l <;> first | rfl | simp at hl
  have hInput :
      (fun s => S.restrict (f s)) =
        (fun z => S.restrict (abRead z)) ∘ (fun s => (xy f s, (f s a, f s b))) := by
    funext s l
    have hl := hS l.2
    rcases l with ⟨l, _⟩
    cases l <;> first | rfl | simp at hl
  unfold finiteProfile
  rw [hExtended, hInput, ← pushforward_comp, ← pushforward_comp, law_left p f hp]
  rfl

include hp in
private theorem profile_right (n : ℕ) (S : Finset Original) (hS : S ⊆ {x, y, c, d}) :
    profile p f n (S.image CopyLabel.original) = finiteProfile p f S := by
  change finiteProfile (law p f n) (readout n) (S.image CopyLabel.original) = _
  rw [finiteProfile_image]
  have hExtended :
      (fun s : (V × V) × (Factor n → V × V) =>
        S.restrict (fun l => readout n s (CopyLabel.original l))) =
        (fun z => S.restrict (cdRead z)) ∘ (fun s => (s.1, s.2 (cd (n := n)))) := by
    funext s l
    have hl := hS l.2
    rcases l with ⟨l, _⟩
    cases l <;> first | rfl | simp at hl
  have hInput :
      (fun s => S.restrict (f s)) =
        (fun z => S.restrict (cdRead z)) ∘ (fun s => (xy f s, (f s c, f s d))) := by
    funext s l
    have hl := hS l.2
    rcases l with ⟨l, _⟩
    cases l <;> first | rfl | simp at hl
  unfold finiteProfile
  rw [hExtended, hInput, ← pushforward_comp, ← pushforward_comp, law_right p f hp]
  rfl

private def permuteSample {n : ℕ} (σ : Equiv.Perm (Factor n)) :
    Equiv.Perm ((V × V) × (Factor n → V × V)) :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.arrowCongr σ.symm (Equiv.refl _))

private theorem profile_transport {n : ℕ} (e : Equiv.Perm (CopyLabel n))
    (σ : Equiv.Perm (Factor n)) (hcd : σ cd = cd) (S : Finset (CopyLabel n))
    (ho : ∀ l ∈ S, owner (e l) = (owner l).map σ)
    (hs : ∀ l ∈ S, side (e l) = side l) :
    profile p f n (S.image e) = profile p f n S := by
  change finiteProfile (law p f n) (readout n) (S.image e) = _
  rw [finiteProfile_image]
  have hobs :
      (fun s : (V × V) × (Factor n → V × V) => S.restrict (fun l => readout n s (e l))) =
      (fun s => S.restrict (readout n s)) ∘ permuteSample σ := by
    funext s l
    simp only [Function.comp_apply, Finset.restrict, productReadout, ho _ l.2, hs _ l.2]
    cases hh : owner l.val <;> rfl
  have hpres (s : (V × V) × (Factor n → V × V)) :
      law p f n (permuteSample σ s) = law p f n s := by
    change (baseMass p f s.1) * (∏ t, kernel p f n s.1 t (s.2 (σ t))) = _
    rw [law, productLaw]
    congr 1
    calc
      (∏ t, kernel p f n s.1 t (s.2 (σ t))) =
          ∏ t, kernel p f n s.1 (σ t) (s.2 (σ t)) := by
        apply Finset.prod_congr rfl
        intro t _
        have he : σ t = cd ↔ t = cd :=
          ⟨fun h => σ.injective (h.trans hcd.symm), fun h => h ▸ hcd⟩
        simp [kernel, he]
      _ = _ := Equiv.prod_comp σ (fun t => kernel p f n s.1 t (s.2 t))
  unfold finiteProfile
  rw [hobs, pushforward_congr_of_preserving _ _ hpres]
  rfl

include hp in
set_option maxHeartbeats 600000 in
private theorem independent {n : ℕ} (X Y : Finset (CopyLabel n))
    (hX : ∀ l ∈ X, owner l ≠ none) (hY : ∀ l ∈ Y, owner l ≠ none)
    (hdisj : ∀ a ∈ X, ∀ b ∈ Y, owner a ≠ owner b) :
    cmi (profile p f n) X Y (baseVars n) = 0 := by
  let vx : baseVars n := ⟨.original x, by simp⟩
  let vy : baseVars n := ⟨.original y, by simp⟩
  refine cmi_productReadout_eq_zero _ _ (law_is_law p f hp n) (kernel_normalized p f n)
    owner side X Y (baseVars n) hX hY ?_ (fun w => (w vx, w vy)) ?_ hdisj
  · intro l hl
    simp only [baseVars, vars, Finset.mem_union, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl <;> rfl
  · intro w z
    change (∀ l : baseVars n, owner l.val = none → readPair (side l.val) z = w l) ↔
      z = (w vx, w vy)
    constructor
    · intro h
      exact Prod.ext (h vx rfl) (h vy rfl)
    · intro h l _
      obtain ⟨l, hl⟩ := l
      simp only [baseVars, vars, Finset.mem_union, Finset.mem_singleton] at hl
      rcases hl with rfl | rfl
      · exact congrArg Prod.fst h
      · exact congrArg Prod.snd h

end IndexedCopies
end
end D5.S3.Entropy.CsirmazIngleton

namespace D5.S3.Entropy.CsirmazIngleton

open D5.S3.Entropy.Forgetting.CapacityMonotone (pushforward)
open IndexedCopies

noncomputable section
open scoped Classical

private def aPrefix (n i : ℕ) : Finset (CopyLabel n) :=
  (Finset.univ.filter fun r : Fin n => r.val < i).image CopyLabel.a

private def bPrefix (n j : ℕ) : Finset (CopyLabel n) :=
  (Finset.univ.filter fun r : Fin n => r.val < j).image CopyLabel.b

private def blocks (n i j : ℕ) : Finset (CopyLabel n) :=
  aPrefix n (i + 1) ∪ bPrefix n j

private theorem mem_aPrefix {n i : ℕ} {l : CopyLabel n} :
    l ∈ aPrefix n i ↔ ∃ r : Fin n, r.val < i ∧ CopyLabel.a r = l := by
  simp [aPrefix]

private theorem mem_bPrefix {n j : ℕ} {l : CopyLabel n} :
    l ∈ bPrefix n j ↔ ∃ r : Fin n, r.val < j ∧ CopyLabel.b r = l := by
  simp [bPrefix]

@[simp] private theorem aPrefix_a {n i : ℕ} (r : Fin n) :
    CopyLabel.a r ∈ aPrefix n i ↔ r.val < i := by simp [mem_aPrefix]

@[simp] private theorem bPrefix_b {n j : ℕ} (r : Fin n) :
    CopyLabel.b r ∈ bPrefix n j ↔ r.val < j := by simp [mem_bPrefix]

@[simp] private theorem aPrefix_b {n i : ℕ} (r : Fin n) :
    CopyLabel.b r ∉ aPrefix n i := by simp [mem_aPrefix]

@[simp] private theorem bPrefix_a {n j : ℕ} (r : Fin n) :
    CopyLabel.a r ∉ bPrefix n j := by simp [mem_bPrefix]

@[simp] private theorem aPrefix_original {n i : ℕ} (l : Original) :
    CopyLabel.original l ∉ aPrefix n i := by simp [mem_aPrefix]

@[simp] private theorem bPrefix_original {n j : ℕ} (l : Original) :
    CopyLabel.original l ∉ bPrefix n j := by simp [mem_bPrefix]

private theorem aPrefix_succ {n i : ℕ} (hi : i < n) :
    aPrefix n (i + 1) = {CopyLabel.a ⟨i, hi⟩} ∪ aPrefix n i := by
  ext l
  cases l with
  | original l => simp
  | b r => simp
  | a r =>
    simp only [aPrefix_a, Finset.mem_union, Finset.mem_singleton, CopyLabel.a.injEq]
    rw [Fin.ext_iff]
    change r.val < i + 1 ↔ r.val = i ∨ r.val < i
    omega

private theorem bPrefix_succ {n j : ℕ} (hj : j < n) :
    bPrefix n (j + 1) = {CopyLabel.b ⟨j, hj⟩} ∪ bPrefix n j := by
  ext l
  cases l with
  | original l => simp
  | a r => simp
  | b r =>
    simp only [bPrefix_b, Finset.mem_union, Finset.mem_singleton, CopyLabel.b.injEq]
    rw [Fin.ext_iff]
    change r.val < j + 1 ↔ r.val = j ∨ r.val < j
    omega

@[simp] private theorem aPrefix_zero (n : ℕ) : aPrefix n 0 = ∅ := by
  ext l
  simp [mem_aPrefix]

@[simp] private theorem bPrefix_zero (n : ℕ) : bPrefix n 0 = ∅ := by
  ext l
  simp [mem_bPrefix]

private def swapA {n : ℕ} (r : Fin n) : Equiv.Perm (CopyLabel n) :=
  Equiv.swap (.original .a) (.a r)

private def swapB {n : ℕ} (r : Fin n) : Equiv.Perm (CopyLabel n) :=
  Equiv.swap (.original .b) (.b r)

variable {Ω V : Type*} [Fintype Ω] [Fintype V]
variable (p : Ω → ℝ) (f : Ω → Original → V)
variable (hp : (∀ ω, 0 ≤ p ω) ∧ ∑ ω, p ω = 1)

private theorem profile_swapA {n : ℕ} (r : Fin n) (S : Finset (CopyLabel n))
    (hS : CopyLabel.original .b ∉ S) :
    profile p f n (S.image (swapA r)) = profile p f n S := by
  apply profile_transport p f (swapA r) (Equiv.swap ab (aFactor r))
  · simp [Equiv.swap_apply_def]
  · intro l hl
    cases l with
    | original l =>
      cases l <;> simp [swapA, Equiv.swap_apply_def, owner] at *
      exact hS hl
    | a s =>
      by_cases h : s = r <;> simp [swapA, Equiv.swap_apply_def, owner, h]
    | b s => simp [swapA, Equiv.swap_apply_def, owner]
  · intro l hl
    cases l with
    | original l => cases l <;> simp [swapA, Equiv.swap_apply_def, side]
    | a s => by_cases h : s = r <;> simp [swapA, Equiv.swap_apply_def, side, h]
    | b s => simp [swapA, Equiv.swap_apply_def, side]

private theorem profile_swapB {n : ℕ} (r : Fin n) (S : Finset (CopyLabel n))
    (hS : CopyLabel.original .a ∉ S) :
    profile p f n (S.image (swapB r)) = profile p f n S := by
  apply profile_transport p f (swapB r) (Equiv.swap ab (bFactor r))
  · simp [Equiv.swap_apply_def]
  · intro l hl
    cases l with
    | original l =>
      cases l <;> simp [swapB, Equiv.swap_apply_def, owner] at *
      exact hS hl
    | a s => simp [swapB, Equiv.swap_apply_def, owner]
    | b s =>
      by_cases h : s = r <;> simp [swapB, Equiv.swap_apply_def, owner, h]
  · intro l hl
    cases l with
    | original l => cases l <;> simp [swapB, Equiv.swap_apply_def, side]
    | a s => simp [swapB, Equiv.swap_apply_def, side]
    | b s => by_cases h : s = r <;> simp [swapB, Equiv.swap_apply_def, side, h]

private theorem image_eq_of_fixed {ι : Type*} [DecidableEq ι]
    (e : ι → ι) (S : Finset ι) (h : ∀ l ∈ S, e l = l) : S.image e = S := by
  rw [Finset.image_congr h]
  exact Finset.image_id

private theorem blocks_image_a {n i j : ℕ} (r : Fin n) (hr : i + 1 ≤ r.val) :
    (blocks n i j).image (swapA r) = blocks n i j := by
  apply image_eq_of_fixed
  intro l hl
  apply Equiv.swap_apply_of_ne_of_ne
  · rintro rfl
    simp [blocks] at hl
  · rintro rfl
    exact (Nat.not_lt.mpr hr) (by simpa [blocks] using hl)

private theorem blocks_image_b {n i j : ℕ} (r : Fin n) (hr : j ≤ r.val) :
    (blocks n i j).image (swapB r) = blocks n i j := by
  apply image_eq_of_fixed
  intro l hl
  apply Equiv.swap_apply_of_ne_of_ne
  · rintro rfl
    simp [blocks] at hl
  · rintro rfl
    exact (Nat.not_lt.mpr hr) (by simpa [blocks] using hl)

private theorem cmi_image_eq {ι : Type*} [DecidableEq ι] (H : Profile ι)
    (e : ι → ι) (forbidden : ι)
    (he : ∀ S, forbidden ∉ S → H (S.image e) = H S)
    (X Y W : Finset ι) (hx : forbidden ∉ X) (hy : forbidden ∉ Y) (hw : forbidden ∉ W) :
    cmi H (X.image e) (Y.image e) (W.image e) = cmi H X Y W := by
  simp (disch := simp [hx, hy, hw]) only [cmi, ← Finset.image_union, he]

private theorem minimum_image_eq {ι : Type*} [DecidableEq ι] (H : Profile ι)
    (e : ι → ι) (forbidden : ι)
    (he : ∀ S, forbidden ∉ S → H (S.image e) = H S)
    (X Y C D W : Finset ι)
    (hx : forbidden ∉ X) (hy : forbidden ∉ Y) (hc : forbidden ∉ C)
    (hd : forbidden ∉ D) (hw : forbidden ∉ W) :
    minimum H (X.image e) (Y.image e) (C.image e) (D.image e) (W.image e) =
      minimum H X Y C D W := by
  simp (disch := simp [hx, hy, hc, hd, hw]) only
    [minimum, remainder, ← Finset.image_union, cmi_image_eq H e forbidden he]

private theorem defect_image_eq {ι : Type*} [DecidableEq ι] (H : Profile ι)
    (e : ι → ι) (forbidden : ι)
    (he : ∀ S, forbidden ∉ S → H (S.image e) = H S)
    (X Y Z : Finset ι) (hx : forbidden ∉ X) (hy : forbidden ∉ Y) (hz : forbidden ∉ Z) :
    defect H (X.image e) (Y.image e) (Z.image e) ∅ = defect H X Y Z ∅ := by
  simpa [defect] using congrArg₂ (· + ·)
    (cmi_image_eq H e forbidden he X Z (Y ∪ ∅) hx hz (by simpa using hy))
    (cmi_image_eq H e forbidden he Y Z (X ∪ ∅) hy hz (by simpa using hx))

private theorem zDefect_a {n : ℕ} (r : Fin n) :
    defect (profile p f n) (vars n .x) (vars n .y) {CopyLabel.a r} ∅ =
      defect (profile p f n) (vars n .x) (vars n .y) (vars n .a) ∅ := by
  simpa [swapA, vars, Equiv.swap_apply_def] using
    defect_image_eq _ _ _ (profile_swapA p f r) (vars n .x) (vars n .y) (vars n .a)
      (by simp) (by simp) (by simp)

private theorem zDefect_b {n : ℕ} (r : Fin n) :
    defect (profile p f n) (vars n .x) (vars n .y) {CopyLabel.b r} ∅ =
      defect (profile p f n) (vars n .x) (vars n .y) (vars n .b) ∅ := by
  simpa [swapB, vars, Equiv.swap_apply_def] using
    defect_image_eq _ _ _ (profile_swapB p f r) (vars n .x) (vars n .y) (vars n .b)
      (by simp) (by simp) (by simp)

private theorem root_transport {n : ℕ} (hn : 0 < n) :
    cmi (profile p f n) (vars n .x) (vars n .y) (blocks n 0 0) =
      cmi (profile p f n) (vars n .x) (vars n .y) (vars n .a) := by
  have h := cmi_image_eq _ _ _ (profile_swapA p f ⟨0, hn⟩)
    (vars n .x) (vars n .y) (vars n .a) (by simp) (by simp) (by simp)
  simpa [blocks, aPrefix_succ hn, swapA, vars, Equiv.swap_apply_def] using h

private theorem child_transport_a {n i j : ℕ} (hi : i + 1 < n) :
    minimum (profile p f n) (vars n .x) (vars n .y) (vars n .c) (vars n .d)
        (blocks n (i + 1) j) =
      minimum (profile p f n) (vars n .x) (vars n .y) (vars n .c) (vars n .d)
        (vars n .a ∪ blocks n i j) := by
  have h := minimum_image_eq _ _ _ (profile_swapA p f ⟨i + 1, hi⟩)
    (vars n .x) (vars n .y) (vars n .c) (vars n .d) (vars n .a ∪ blocks n i j)
    (by simp) (by simp) (by simp) (by simp) (by simp [blocks])
  simp only [Finset.image_union, blocks_image_a (i := i) (j := j) ⟨i + 1, hi⟩ le_rfl] at h
  simpa [vars, swapA, Equiv.swap_apply_def, blocks, aPrefix_succ hi, Finset.union_assoc] using h

private theorem child_transport_b {n i j : ℕ} (hj : j < n) :
    minimum (profile p f n) (vars n .x) (vars n .y) (vars n .c) (vars n .d)
        (blocks n i (j + 1)) =
      minimum (profile p f n) (vars n .x) (vars n .y) (vars n .c) (vars n .d)
        (vars n .b ∪ blocks n i j) := by
  have h := minimum_image_eq _ _ _ (profile_swapB p f ⟨j, hj⟩)
    (vars n .x) (vars n .y) (vars n .c) (vars n .d) (vars n .b ∪ blocks n i j)
    (by simp) (by simp) (by simp) (by simp) (by simp [blocks])
  simp only [Finset.image_union, blocks_image_b (i := i) (j := j) ⟨j, hj⟩ le_rfl] at h
  simpa [vars, swapB, Equiv.swap_apply_def, blocks, bPrefix_succ hj,
    Finset.union_assoc, Finset.union_left_comm] using h

private theorem blocks_cases {n i j : ℕ} {l : CopyLabel n} (hl : l ∈ blocks n i j) :
    (∃ r : Fin n, r.val < i + 1 ∧ l = .a r) ∨ (∃ r : Fin n, r.val < j ∧ l = .b r) := by
  simpa [blocks, mem_aPrefix, mem_bPrefix, eq_comm] using hl

private theorem blocks_nonbase {n i j : ℕ} {l : CopyLabel n} (hl : l ∈ blocks n i j) :
    owner l ≠ none := by
  rcases blocks_cases hl with ⟨r, _, rfl⟩ | ⟨r, _, rfl⟩ <;> simp [owner]

include hp in
private theorem aPrefix_defect {n : ℕ} (i : ℕ) (hi : i ≤ n) :
    defect (profile p f n) (vars n .x) (vars n .y) (aPrefix n i) ∅ ≤
      (i : ℝ) * defect (profile p f n) (vars n .x) (vars n .y) (vars n .a) ∅ := by
  have sh := finiteProfile_shannon _ (readout n) (law_is_law p f hp n)
  induction i with
  | zero => simp [defect, cmi]
  | succ i ih =>
    have hil : i < n := Nat.lt_of_succ_le hi
    let r : Fin n := ⟨i, hil⟩
    have hz : cmi (profile p f n) {CopyLabel.a r} (aPrefix n i) (baseVars n) = 0 := by
      apply independent p f hp
      · intro l hl
        obtain rfl := Finset.mem_singleton.mp hl
        simp [owner]
      · intro l hl
        obtain ⟨u, _, rfl⟩ := mem_aPrefix.mp hl
        simp [owner]
      · intro a ha b hb
        obtain rfl := Finset.mem_singleton.mp ha
        obtain ⟨u, hu, rfl⟩ := mem_aPrefix.mp hb
        have hne : r ≠ u := fun h => (Nat.ne_of_lt hu) (congrArg Fin.val h.symm)
        simpa [owner] using hne
    rw [aPrefix_succ hil]
    calc
      _ ≤ _ := defect_union_le _ sh _ _ _ _ hz
      _ ≤ _ := add_le_add (le_of_eq (zDefect_a p f r)) (ih (Nat.le_of_lt hil))
      _ = _ := by push_cast; ring

include hp in
private theorem bPrefix_defect {n : ℕ} (j : ℕ) (hj : j ≤ n) :
    defect (profile p f n) (vars n .x) (vars n .y) (bPrefix n j) ∅ ≤
      (j : ℝ) * defect (profile p f n) (vars n .x) (vars n .y) (vars n .b) ∅ := by
  have sh := finiteProfile_shannon _ (readout n) (law_is_law p f hp n)
  induction j with
  | zero => simp [defect, cmi]
  | succ j ih =>
    have hjl : j < n := Nat.lt_of_succ_le hj
    let r : Fin n := ⟨j, hjl⟩
    have hz : cmi (profile p f n) {CopyLabel.b r} (bPrefix n j) (baseVars n) = 0 := by
      apply independent p f hp
      · intro l hl
        obtain rfl := Finset.mem_singleton.mp hl
        simp [owner]
      · intro l hl
        obtain ⟨u, _, rfl⟩ := mem_bPrefix.mp hl
        simp [owner]
      · intro a ha b hb
        obtain rfl := Finset.mem_singleton.mp ha
        obtain ⟨u, hu, rfl⟩ := mem_bPrefix.mp hb
        have hne : r ≠ u := fun h => (Nat.ne_of_lt hu) (congrArg Fin.val h.symm)
        simpa [owner] using hne
    rw [bPrefix_succ hjl]
    calc
      _ ≤ _ := defect_union_le _ sh _ _ _ _ hz
      _ ≤ _ := add_le_add (le_of_eq (zDefect_b p f r)) (ih (Nat.le_of_lt hjl))
      _ = _ := by push_cast; ring

include hp in
private theorem blocks_defect {n i j : ℕ} (hi : i + 1 ≤ n) (hj : j ≤ n) :
    defect (profile p f n) (vars n .x) (vars n .y) (blocks n i j) ∅ ≤
      ((i : ℝ) + 1) * defect (profile p f n) (vars n .x) (vars n .y) (vars n .a) ∅ +
      (j : ℝ) * defect (profile p f n) (vars n .x) (vars n .y) (vars n .b) ∅ := by
  have hz : cmi (profile p f n) (aPrefix n (i + 1)) (bPrefix n j) (baseVars n) = 0 := by
    apply independent p f hp
    · intro l hl
      obtain ⟨r, _, rfl⟩ := mem_aPrefix.mp hl
      simp [owner]
    · intro l hl
      obtain ⟨r, _, rfl⟩ := mem_bPrefix.mp hl
      simp [owner]
    · intro l hl u hu
      obtain ⟨r, _, rfl⟩ := mem_aPrefix.mp hl
      obtain ⟨s, _, rfl⟩ := mem_bPrefix.mp hu
      simp [owner]
  calc
    _ ≤ _ := defect_union_le _ (finiteProfile_shannon _ _ (law_is_law p f hp n)) _ _ _ _ hz
    _ ≤ _ := by
      exact add_le_add (by simpa using aPrefix_defect p f hp (i + 1) hi)
        (bPrefix_defect p f hp j hj)

include hp in
private theorem blocks_independent_ab {n i j : ℕ} :
    cmi (profile p f n) (blocks n i j) (vars n .a ∪ vars n .b) (baseVars n) = 0 := by
  apply independent p f hp _ _ (fun _ => blocks_nonbase)
  · intro l hl
    simp only [vars, Finset.mem_union, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl <;> simp [owner]
  · intro l hl u hu
    simp only [vars, Finset.mem_union, Finset.mem_singleton] at hu
    rcases blocks_cases hl with ⟨r, _, rfl⟩ | ⟨r, _, rfl⟩ <;>
      rcases hu with rfl | rfl <;> simp [owner]

include hp in
private theorem blocks_independent_cd {n i j : ℕ} (S : Finset (CopyLabel n))
    (hS : ∀ l ∈ S, owner l ≠ none ∧ owner l ≠ some cd) :
    cmi (profile p f n) (S ∪ blocks n i j) (vars n .c ∪ vars n .d) (baseVars n) = 0 := by
  have hleft (l : CopyLabel n) (hl : l ∈ S ∪ blocks n i j) :
      owner l ≠ none ∧ owner l ≠ some cd := by
    rcases Finset.mem_union.mp hl with h | h
    · exact hS l h
    · rcases blocks_cases h with ⟨r, _, rfl⟩ | ⟨r, _, rfl⟩ <;> simp [owner]
  apply independent p f hp _ _ (fun l hl => (hleft l hl).1)
  · intro l hl
    simp only [vars, Finset.mem_union, Finset.mem_singleton] at hl
    rcases hl with rfl | rfl <;> simp [owner]
  · intro l hl u hu
    simp only [vars, Finset.mem_union, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl <;> exact (hleft l hl).2

include hp in
private theorem conditional_independent_cd {n i j : ℕ} (S : Finset (CopyLabel n))
    (hS : ∀ l ∈ S, owner l ≠ none ∧ owner l ≠ some cd) :
    cmi (profile p f n) S (vars n .c ∪ vars n .d) (baseVars n ∪ blocks n i j) = 0 := by
  let H := profile p f n
  let W := blocks n i j
  let CD := vars n .c ∪ vars n .d
  let base := baseVars n
  have sh := finiteProfile_shannon _ (readout n) (law_is_law p f hp n)
  have h := cmi_chain H CD W S base
  rw [Finset.union_comm W S, cmi_comm H CD (S ∪ W), blocks_independent_cd p f hp S hS] at h
  rw [Finset.union_comm base W, cmi_comm H S CD]
  exact le_antisymm (by linarith only [h, sh CD W base]) (sh CD S (W ∪ base))

/-- The exact journal row evaluated on an entropy profile of the six original variables. -/
def journalFour (H : Profile Original) (k : ℕ) : Prop :=
  let X : Finset Original := {.x}
  let Y : Finset Original := {.y}
  let A : Finset Original := {.a}
  let B : Finset Original := {.b}
  let C : Finset Original := {.c}
  let D : Finset Original := {.d}
  0 ≤ (2 ^ k - 1) * (ingleton H X Y A B ∅ + ingleton H X Y C D ∅ + defect H X Y B ∅) +
      (((k : ℝ) + 1) * 2 ^ k - 1) * defect H X Y A ∅ +
      ((k : ℝ) - 1) * (2 ^ k - 1) * defect H X Y B ∅ + cmi H X Y A

include hp in
private theorem journal_four_uniform (k : ℕ) :
    journalFour (finiteProfile p f) k := by
  let n := k + 1
  let H := profile p f n
  have sh : Shannon H := finiteProfile_shannon _ (readout n) (law_is_law p f hp n)
  have row := journal_four_of_conditioning_blocks H sh k
    (vars n .x) (vars n .y) (vars n .a) (vars n .b) (vars n .c) (vars n .d)
    (blocks n) (root_transport p f (by omega)) (by
      intro i j hij
      refine ⟨conditional_independent_cd p f hp _ ?_, conditional_independent_cd p f hp _ ?_,
        blocks_independent_ab p f hp, ?_, child_transport_a p f (by omega),
        child_transport_b p f (by omega), blocks_defect p f hp (by omega) (by omega)⟩
      · intro l hl
        obtain rfl := Finset.mem_singleton.mp hl
        simp [owner]
      · intro l hl
        obtain rfl := Finset.mem_singleton.mp hl
        simp [owner]
      · simpa using blocks_independent_cd p f hp (n := n) (i := i) (j := j) ∅ (by simp))
  let G : Profile Original := fun S => H (S.image CopyLabel.original)
  have rowG : journalFour G k := by
    simpa only [journalFour, G, cmi, ingleton, remainder, defect, Finset.image_union,
      Finset.image_singleton, Finset.image_empty, vars] using row
  have left (S : Finset Original) (hS : S ⊆ {.x, .y, .a, .b}) :
      G S = finiteProfile p f S := profile_left p f hp n S hS
  have right (S : Finset Original) (hS : S ⊆ {.x, .y, .c, .d}) :
      G S = finiteProfile p f S := profile_right p f hp n S hS
  simpa (disch := decide) only [journalFour, cmi, ingleton, remainder, defect, left, right] using rowG

private theorem finiteProfile_sigma {α : Original → Type*} [∀ l, Fintype (α l)]
    (g : Ω → ∀ l, α l) :
    finiteProfile p (fun s l => (⟨l, g s l⟩ : Sigma α)) = finiteProfile p g := by
  funext S
  let encode (u : (l : S) → α l) (l : S) : Sigma α := ⟨l, u l⟩
  have hinj : Function.Injective encode := by
    intro u v h
    funext l
    have hl := congrFun h l
    exact eq_of_heq (Sigma.mk.inj hl).2
  exact entropy_pushforward_injective p (fun s => S.restrict (g s)) encode hinj

include hp in
/-- Csirmaz, Mathematics 14(16), §6 equation (4), for every finite six-variable law.
The entropy profile is the repository Shannon entropy of each restricted pushforward. -/
theorem journal_four_finite {α : Original → Type*} [∀ l, Fintype (α l)]
    (g : Ω → ∀ l, α l) (k : ℕ) :
    journalFour (finiteProfile p g) k := by
  have h := journal_four_uniform p (fun s l => (⟨l, g s l⟩ : Sigma α)) hp k
  rwa [finiteProfile_sigma] at h

end
end D5.S3.Entropy.CsirmazIngleton
