/- GID: D5/S3/ConceptDynamics/Sufficiency/ExtensiveOctantLocality
   generality: G
   mirror-B: D5/B/S3/ConceptDynamics/Sufficiency/ExtensiveOctantLocality
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Sharp voxel locality for extensive all-state octant descent at every positive width. -/
module

public import D5.S3.ConceptDynamics.Sufficiency.WideOctantLocality

/-! Extensivity forces the unique original hole of a target block to carry
the negative coarse result. Locality then requires seeing a hole at the
opposite corner of a face neighbor. -/

@[expose] public section

set_option autoImplicit false

namespace D5.S3.ConceptDynamics.Sufficiency.ExtensiveOctantLocality

open D5.S3.ConceptDynamics.Sufficiency.WideOctantLocality
open D5.S3.ConceptDynamics.Sufficiency.NonlinearOctantLocality (Local update)
open scoped BigOperators

def Extensive {w : ℕ} (T : State w → State w) : Prop :=
  ∀ x p, x p = true → T x p = true

def extensiveRadius (w : ℕ) : ℕ := 4 * w - 3

private theorem radius_le_extensiveRadius (w : ℕ) (hw : 0 < w) :
    radius w ≤ extensiveRadius w := by
  unfold radius extensiveRadius
  omega

private theorem axis_bound {w : ℕ} (hw : 0 < w) (p q : Fin (2 * w)) :
    Nat.dist p.val q.val ≤ w - 1 +
      if decide (w ≤ p.val) = decide (w ≤ q.val) then 0 else w := by
  have hp := p.isLt
  have hq := q.isLt
  by_cases ha : w ≤ p.val <;> by_cases hb : w ≤ q.val <;>
    simp [ha, hb, Nat.dist] <;> omega

private theorem all_visible {w : ℕ} (hw : 0 < w) (p q : Voxel w)
    (h : hammingDist (blockOf p) (blockOf q) ≤ 1) :
    WideOctantLocality.dist p q ≤ extensiveRadius w := by
  unfold WideOctantLocality.dist
  calc
    _ ≤ ∑ k : Fin 3, ((w - 1) + if blockOf p k = blockOf q k then 0 else w) :=
      Finset.sum_le_sum (fun k _ => axis_bound hw (p k) (q k))
    _ = 3 * (w - 1) + w * hammingDist (blockOf p) (blockOf q) := by
      rw [Finset.sum_add_distrib]
      congr 1
      · simp
      · rw [← show (∑ k : Fin 3, if blockOf p k ≠ blockOf q k then (1 : ℕ) else 0) =
            hammingDist (blockOf p) (blockOf q) by
              simp only [hammingDist, Finset.sum_boole, Nat.cast_id], Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        by_cases he : blockOf p k = blockOf q k <;> simp [he]
    _ ≤ extensiveRadius w := by
      have hm := Nat.mul_le_mul_left w h
      rw [Nat.mul_one] at hm
      unfold extensiveRadius
      omega

private def base : Oct := fun _ => false
private def xdir : Oct := fun k => decide (k = 0)
private theorem base_xdir : hammingDist base xdir ≤ 1 := by decide
private theorem base_ne_xdir : base ≠ xdir := by decide

private def anchor {w : ℕ} (hw : 0 < w) (j : Oct) : Voxel w :=
  fun k => ⟨if j = base then 0 else if j k then 2*w-1 else w-1, by
    split <;> (try split) <;> omega⟩

private theorem anchor_block {w : ℕ} (hw : 0 < w) (j : Oct) :
    blockOf (anchor hw j) = j := by
  classical
  funext k
  change decide (w ≤ (if j = base then 0 else if j k then 2*w-1 else w-1)) = j k
  by_cases hj : j = base
  · subst j
    simp [base, Nat.not_le.mpr hw]
  · cases j k <;> simp [hj] <;> omega

private theorem anchor_distance {w : ℕ} (hw : 0 < w) :
    WideOctantLocality.dist (anchor hw base) (anchor hw xdir) = extensiveRadius w := by
  unfold WideOctantLocality.dist extensiveRadius
  rw [Fin.sum_univ_three]
  simp [anchor, xdir, Nat.dist, Ne.symm base_ne_xdir]
  omega

private theorem extensive_lower {w : ℕ} (hw : 0 < w) (r : ℕ)
    (T : State w → State w) (hl : Local (sensing r) T)
    (hc : Commutes T) (he : Extensive T) : extensiveRadius w ≤ r := by
  classical
  let p := anchor hw base
  let q := anchor hw xdir
  have hp : blockOf p = base := anchor_block hw base
  have hq : blockOf q = xdir := anchor_block hw xdir
  let x : State w := fun z => decide (z ≠ anchor hw (blockOf z))
  let y : State w := fun z => if z = q then true else x z
  have hhole (j : Oct) : x (anchor hw j) = false := by
    simp [x, anchor_block]
  have hn : ¬ coarse x base := by
    rintro ⟨i, _, hi⟩
    have hf := hi (anchor hw i) (anchor_block hw i)
    rw [hhole] at hf
    contradiction
  have hpneg : T x p = false := by
    cases ht : T x p
    · rfl
    · exfalso
      apply hn
      apply (hc x base).mp
      intro z hz
      by_cases hzp : z = p
      · rwa [hzp]
      · apply he
        change decide (z ≠ anchor hw (blockOf z)) = true
        rw [hz]
        exact decide_eq_true hzp
  have hyfull : full y xdir := by
    intro z hz
    by_cases hzq : z = q
    · simp [y, hzq]
    · have hx : x z = true := by
        change decide (z ≠ anchor hw (blockOf z)) = true
        rw [hz]
        exact decide_eq_true hzq
      simp [y, hzq, hx]
  have hpos : T y p = true := (hc y base).mpr ⟨xdir, base_xdir, hyfull⟩ p hp
  by_contra! hr
  have hlocal : T x p = T y p := by
    apply hl
    intro z hz
    change WideOctantLocality.dist p z ≤ r at hz
    have hzq : z ≠ q := by
      intro hh
      subst z
      change WideOctantLocality.dist (anchor hw base) (anchor hw xdir) ≤ r at hz
      rw [anchor_distance hw] at hz
      omega
    simp [y, hzq]
  rw [hpneg,hpos] at hlocal
  contradiction

noncomputable def extensiveRule {w : ℕ} (r : ℕ) (x : State w) (p : Voxel w) : Bool :=
  x p || rule r x p

private theorem self_visible {w : ℕ} (r : ℕ) (p : Voxel w) : p ∈ sensing r p := by
  change WideOctantLocality.dist p p ≤ r
  simp [WideOctantLocality.dist]

private theorem rule_true_iff_coarse {w : ℕ} (hw : 0 < w) {r : ℕ}
    (hr : extensiveRadius w ≤ r) (x : State w) (p : Voxel w) :
    rule r x p = true ↔ coarse x (blockOf p) := by
  classical
  unfold rule update
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i.1, i.2, fun q hq => hi q hq ?_⟩
    change WideOctantLocality.dist p q ≤ r
    apply le_trans (all_visible hw p q ?_) hr
    rw [hq]
    exact i.2
  · rintro ⟨i, hi, h⟩
    exact ⟨⟨i, hi⟩, fun q hq _ => h q hq⟩

private theorem extensive_rule {w : ℕ} (r : ℕ) : Extensive (extensiveRule (w := w) r) := by
  intro x p hp
  simp [extensiveRule, hp]

private theorem rule_commutes {w : ℕ} (hw : 0 < w) {r : ℕ}
    (hr : extensiveRadius w ≤ r) : Commutes (extensiveRule (w := w) r) := by
  intro x j
  constructor
  · intro ht
    by_contra hn
    have hnf : ¬ full x j := fun hf => hn ⟨j, by simp, hf⟩
    unfold full at hnf
    push Not at hnf
    obtain ⟨p, hp, hxp⟩ := hnf
    have h := ht p hp
    rw [extensiveRule, Bool.or_eq_true] at h
    rcases h with h | h
    · exact hxp h
    · exact hn (hp ▸ (rule_true_iff_coarse hw hr x p).mp h)
  · intro hc p hp
    have h := (rule_true_iff_coarse hw hr x p).mpr (hp.symm ▸ hc)
    simp [extensiveRule,h]

/-- At every allowed radius the canonical extensive rule attains descent,
preserves both uniform states, is monotone and signed-equivariant, and is
pointwise least among extensive commuting updates. -/
theorem canonical_extensive {w : ℕ} (hw : 0 < w) {r : ℕ}
    (hr : extensiveRadius w ≤ r) :
    Local (sensing r) (extensiveRule (w := w) r) ∧
    Commutes (extensiveRule (w := w) r) ∧ Extensive (extensiveRule (w := w) r) ∧
      (∀ x y : State w, (∀ q, x q = true → y q = true) →
        ∀ p, extensiveRule r x p = true → extensiveRule r y p = true) ∧
      (∀ p : Voxel w, extensiveRule r (fun _ => false) p = false ∧
        extensiveRule r (fun _ => true) p = true) ∧
      (∀ axes s x p, extensiveRule r (x ∘ signedVoxel (w := w) axes s) p =
        extensiveRule r x (signedVoxel axes s p)) ∧
      (∀ T : State w → State w, Commutes T → Extensive T →
        ∀ x p, extensiveRule r x p = true → T x p = true) := by
  obtain ⟨hl, _, hm, hu, hs⟩ :=
    canonical_rule hw ((radius_le_extensiveRadius w hw).trans hr)
  refine ⟨?_, rule_commutes hw hr, extensive_rule r, ?_, ?_, ?_, ?_⟩
  · intro p x y h
    unfold extensiveRule
    rw [h p (self_visible r p), hl p x y h]
  · intro x y h p hp
    rw [extensiveRule, Bool.or_eq_true] at hp ⊢
    rcases hp with hp | hp
    · exact Or.inl (h p hp)
    · exact Or.inr (hm x y h p hp)
  · intro p
    obtain ⟨h0, h1⟩ := hu p
    simp [extensiveRule,h0]
  · intro axes s x p
    change (x (signedVoxel axes s p) || rule r (x ∘ signedVoxel axes s) p) =
      (x (signedVoxel axes s p) || rule r x (signedVoxel axes s p))
    rw [hs]
  · intro T hc he x p h
    rw [extensiveRule, Bool.or_eq_true] at h
    rcases h with hx | hg
    · exact he x p hx
    · exact (hc x (blockOf p)).mpr ((rule_true_iff_coarse hw hr x p).mp hg) p rfl

/-- Extensivity raises the least locality radius to the greatest distance
between a target voxel and a voxel in one of its face-neighbor blocks. -/
theorem extensive_radius_iff {w : ℕ} (hw : 0 < w) (r : ℕ) :
    (∃ T : State w → State w, Local (sensing r) T ∧ Commutes T ∧ Extensive T) ↔
      extensiveRadius w ≤ r := by
  constructor
  · rintro ⟨T, hl, hc, he⟩
    exact extensive_lower hw r T hl hc he
  · intro hr
    obtain ⟨hl, hc, he, _⟩ := canonical_extensive hw hr
    exact ⟨extensiveRule r, hl, hc, he⟩

#print axioms canonical_extensive
#print axioms extensive_radius_iff

end D5.S3.ConceptDynamics.Sufficiency.ExtensiveOctantLocality
