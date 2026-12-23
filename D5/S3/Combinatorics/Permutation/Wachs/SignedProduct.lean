/- GID: D5/S3/Combinatorics/Permutation/Wachs/SignedProduct
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Permutation/Wachs/SignedProduct
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The signed Wachs window hull has independent signed block means and cube corners. -/

import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic

/-! A signed-window proof core for Brenti–Sentinelli, Conjecture 6.4.
The two Bool coordinates are within-block position (false = odd) and
sign (false = positive).  The integer label is the actual signed label. -/

namespace WachsSignedProduct

open Set

noncomputable section

abbrev Slot (m : ℕ) := Fin m × Bool
abbrev Label (m : ℕ) := Slot m × Bool

def rank {m : ℕ} (z : Slot m) : ℕ :=
  2 * z.1.val + if z.2 then 1 else 0

def mate {m : ℕ} (z : Label m) : Label m := ((z.1.1, !z.1.2), z.2)
def negLabel {m : ℕ} (z : Label m) : Label m := (z.1, !z.2)

def signedLabel {m : ℕ} (z : Label m) : ℤ :=
  if z.2 then -((rank z.1 : ℤ) + 1) else (rank z.1 : ℤ) + 1

theorem rank_injective {m : ℕ} : Function.Injective (rank (m := m)) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ h
  cases a <;> cases b <;> simp [rank] at h ⊢ <;> try omega

theorem adjacent_same_sign {m : ℕ} (a b : Label m)
    (h : |signedLabel a - signedLabel b| ≤ 1) : a.2 = b.2 := by
  rcases a with ⟨a, s⟩
  rcases b with ⟨b, t⟩
  cases s <;> cases t <;> simp [signedLabel, abs_le] at h ⊢ <;> omega

theorem adjacent_ranks {m : ℕ} (a b : Label m) (hne : a ≠ b)
    (h : |signedLabel a - signedLabel b| ≤ 1) :
    rank a.1 + 1 = rank b.1 ∨ rank b.1 + 1 = rank a.1 := by
  have hs := adjacent_same_sign a b h
  have hr : rank a.1 ≠ rank b.1 := by
    intro he
    exact hne (Prod.ext (rank_injective he) hs)
  rcases a with ⟨a, s⟩
  rcases b with ⟨b, t⟩
  simp only at hs
  subst t
  change rank a ≠ rank b at hr
  cases s <;> simp [signedLabel, abs_le] at h ⊢ <;> omega

/-- The only matching by nearest neighbours of an even path is the
consecutive odd/even matching. -/
theorem path_matching {m : ℕ} (p : Slot m → Slot m)
    (hp : Function.Involutive p)
    (ha : ∀ z, rank z + 1 = rank (p z) ∨ rank (p z) + 1 = rank z) :
    ∀ z, p z = (z.1, !z.2) := by
  suffices H : ∀ k : ℕ, ∀ i : Fin m, i.val = k →
      p (i, false) = (i, true) ∧ p (i, true) = (i, false) by
    rintro ⟨i, b⟩
    cases b
    · exact (H i.val i rfl).1
    · exact (H i.val i rfl).2
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro i hi
    have h : p (i, false) = (i, true) := by
      have hnear := ha (i, false)
      rcases he : p (i, false) with ⟨j, b⟩
      rw [he] at hnear
      cases b
      · simp [rank] at hnear
        omega
      · simp [rank] at hnear
        have hij : j.val = i.val ∨ j.val + 1 = i.val := by omega
        rcases hij with hij | hij
        · have : j = i := Fin.ext hij
          subst j
          rfl
        · have hj := (ih j.val (by omega) j rfl).2
          have hpi := hp (i, false)
          rw [he, hj] at hpi
          have hval := congrArg (fun z : Slot m => z.1.val) hpi
          simp only at hval
          omega
    exact ⟨h, by simpa only [h] using hp (i, false)⟩

def Signed {m : ℕ} (e : Equiv.Perm (Label m)) : Prop :=
  ∀ z, e (negLabel z) = negLabel (e z)

/-- The paper's inverse-position condition, using the actual integer labels.
Only positive odd members need be tested, since absolute difference is symmetric. -/
def Wachs {m : ℕ} (e : Equiv.Perm (Label m)) : Prop :=
  Signed e ∧ ∀ i : Fin m,
    |signedLabel (e.symm ((i, false), false)) -
     signedLabel (e.symm ((i, true), false))| ≤ 1

theorem signed_symm {m : ℕ} {e : Equiv.Perm (Label m)} (h : Signed e) :
    Signed e.symm := by
  intro z
  apply e.injective
  rw [e.apply_symm_apply, h, e.apply_symm_apply]

theorem mate_ne_self {m : ℕ} (z : Label m) : mate z ≠ z := by
  rcases z with ⟨⟨i, b⟩, s⟩
  cases b <;> simp [mate]

theorem wachs_inverse_adjacent {m : ℕ} {e : Equiv.Perm (Label m)} (h : Wachs e)
    (z : Label m) : |signedLabel (e.symm z) - signedLabel (e.symm (mate z))| ≤ 1 := by
  have hs := signed_symm h.1
  rcases z with ⟨⟨i, b⟩, s⟩
  have h0 := h.2 i
  have h1 : ∀ v : Label m, signedLabel (negLabel v) = -signedLabel v := by
    rintro ⟨a, t⟩
    cases t <;> simp [signedLabel, negLabel]
  cases s <;> cases b
  · exact h0
  · simpa only [mate, Bool.not_true, ← abs_sub_comm] using h0
  · have ha := hs ((i, false), false)
    have hb := hs ((i, true), false)
    change e.symm ((i, false), true) = _ at ha
    change e.symm ((i, true), true) = _ at hb
    simp only [mate, Bool.not_false, ha, hb, h1]
    simpa only [abs_sub_comm, neg_sub_neg] using h0
  · have ha := hs ((i, false), false)
    have hb := hs ((i, true), false)
    change e.symm ((i, false), true) = _ at ha
    change e.symm ((i, true), true) = _ at hb
    simp only [mate, Bool.not_true, ha, hb, h1]
    simpa only [neg_sub_neg] using h0

/-- The inverse-position condition is equivalent to preserving the signed
block matching. This uses the path matching lemma, not cardinalities. -/
theorem wachs_iff_commutes {m : ℕ} (e : Equiv.Perm (Label m)) :
    Wachs e ↔ Signed e ∧ ∀ z, e (mate z) = mate (e z) := by
  constructor
  · intro hw
    refine ⟨hw.1, ?_⟩
    let q : Label m → Label m := fun z => e.symm (mate (e z))
    have hq : Function.Involutive q := by
      intro z
      simp [q, mate]
    have hnear : ∀ z, |signedLabel z - signedLabel (q z)| ≤ 1 := by
      intro z
      simpa only [q, e.symm_apply_apply] using wachs_inverse_adjacent hw (e z)
    have hs : ∀ z, (q z).2 = z.2 := fun z =>
      (adjacent_same_sign z (q z) (hnear z)).symm
    have hne : ∀ z, z ≠ q z := by
      intro z hz
      have hz' := congrArg e hz
      exact mate_ne_self (e z) (by simpa [q] using hz'.symm)
    have hp (s : Bool) : Function.Involutive (fun a : Slot m => (q (a, s)).1) := by
      intro a
      have he : ((q (a, s)).1, s) = q (a, s) := Prod.ext rfl (hs (a, s)).symm
      change (q ((q (a, s)).1, s)).1 = a
      rw [he, hq]
    have hmatch (s : Bool) := path_matching _ (hp s) (fun a =>
      adjacent_ranks (a, s) (q (a, s)) (hne _) (hnear _))
    intro z
    have he : q z = mate z := Prod.ext (hmatch z.2 z.1) (hs z)
    have hh := congrArg e he
    simpa [q] using hh.symm
  · rintro ⟨hs, hm⟩
    refine ⟨hs, fun i => ?_⟩
    have h := hm (e.symm ((i, false), false))
    have he : e.symm ((i, true), false) = mate (e.symm ((i, false), false)) := by
      apply e.injective
      simpa [mate] using h.symm
    rw [he]
    rcases e.symm ((i, false), false) with ⟨⟨j, b⟩, s⟩
    cases b <;> cases s <;> simp [mate, signedLabel, rank]

theorem block_index {m : ℕ} {e : Equiv.Perm (Label m)}
    (hs : Signed e) (hm : ∀ z, e (mate z) = mate (e z))
    (i : Fin m) (b s : Bool) :
    (e ((i, b), s)).1.1 = (e ((i, false), false)).1.1 := by
  cases b <;> cases s
  · rfl
  · simpa only [negLabel, Bool.not_false] using congrArg (fun z : Label m => z.1.1) (hs ((i, false), false))
  · simpa only [mate, Bool.not_false] using congrArg (fun z : Label m => z.1.1) (hm ((i, false), false))
  · calc
      _ = (e ((i, true), false)).1.1 :=
        by simpa only [negLabel, Bool.not_false] using congrArg (fun z : Label m => z.1.1) (hs ((i, true), false))
      _ = _ := by simpa only [mate, Bool.not_false] using congrArg (fun z : Label m => z.1.1) (hm ((i, false), false))

theorem mate_symm {m : ℕ} {e : Equiv.Perm (Label m)}
    (hm : ∀ z, e (mate z) = mate (e z)) :
    ∀ z, e.symm (mate z) = mate (e.symm z) := by
  intro z
  apply e.injective
  rw [e.apply_symm_apply, hm, e.apply_symm_apply]

/-- The induced permutation of absolute block indices. -/
def blockPerm {m : ℕ} (e : Equiv.Perm (Label m))
    (hs : Signed e) (hm : ∀ z, e (mate z) = mate (e z)) : Equiv.Perm (Fin m) where
  toFun i := (e ((i, false), false)).1.1
  invFun j := (e.symm ((j, false), false)).1.1
  left_inv i := by
    have h := block_index (signed_symm hs) (mate_symm hm)
      (e ((i, false), false)).1.1 (e ((i, false), false)).1.2 (e ((i, false), false)).2
    simpa only [Prod.mk.eta, e.symm_apply_apply] using h.symm
  right_inv j := by
    have h := block_index hs hm
      (e.symm ((j, false), false)).1.1 (e.symm ((j, false), false)).1.2
      (e.symm ((j, false), false)).2
    simpa only [Prod.mk.eta, e.apply_symm_apply] using h.symm

/-- Independent signed block permutation and within-block flip. -/
def liftBlocks {m : ℕ} (p : Equiv.Perm (Fin m))
    (s t : Fin m → Bool) : Equiv.Perm (Label m) where
  toFun z := ((p z.1.1, z.1.2 ^^ t z.1.1), z.2 ^^ s z.1.1)
  invFun z := ((p.symm z.1.1, z.1.2 ^^ t (p.symm z.1.1)),
    z.2 ^^ s (p.symm z.1.1))
  left_inv := by
    rintro ⟨⟨i, b⟩, a⟩
    simp
  right_inv := by
    rintro ⟨⟨i, b⟩, a⟩
    simp

theorem liftBlocks_wachs {m : ℕ} (p : Equiv.Perm (Fin m)) (s t : Fin m → Bool) :
    Wachs (liftBlocks p s t) := by
  apply (wachs_iff_commutes _).2
  constructor
  · rintro ⟨⟨i, b⟩, a⟩
    cases a <;> cases hs : s i <;> simp [liftBlocks, negLabel, hs]
  · rintro ⟨⟨i, b⟩, a⟩
    cases b <;> cases ht : t i <;> simp [liftBlocks, mate, ht]

theorem wachs_iff_liftBlocks {m : ℕ} (e : Equiv.Perm (Label m)) :
    Wachs e ↔ ∃ (p : Equiv.Perm (Fin m)) (s t : Fin m → Bool),
      e = liftBlocks p s t := by
  constructor
  · intro h
    obtain ⟨hs, hm⟩ := (wachs_iff_commutes _).1 h
    refine ⟨blockPerm e hs hm, fun i => (e ((i, false), false)).2,
      fun i => (e ((i, false), false)).1.2, ?_⟩
    apply Equiv.ext
    intro z
    rcases z with ⟨⟨i, b⟩, a⟩
    have hb := hm ((i, false), false)
    have ha := hs ((i, false), false)
    have hc := hs ((i, true), false)
    cases b <;> cases a
    · simp [liftBlocks, blockPerm]
    · simpa [liftBlocks, blockPerm, negLabel] using ha
    · simpa [liftBlocks, blockPerm, mate] using hb
    · rw [show e ((i, true), true) = negLabel (e ((i, true), false)) from hc]
      rw [show e ((i, true), false) = mate (e ((i, false), false)) from hb]
      simp [liftBlocks, blockPerm, mate, negLabel]
  · rintro ⟨p, s, t, rfl⟩
    exact liftBlocks_wachs p s t

abbrev Window (m : ℕ) := Slot m → ℝ
abbrev BlockVector (m : ℕ) := Fin m → ℝ

def window {m : ℕ} (e : Equiv.Perm (Label m)) : Window m :=
  fun z => signedLabel (e (z, false))

def generators (m : ℕ) : Set (Window m) :=
  {w | ∃ e : Equiv.Perm (Label m), Wachs e ∧ window e = w}

/-- The positive block means are 3/2, 7/2, ..., 2m-1/2. -/
def weight {m : ℕ} (i : Fin m) : ℝ := 2 * (i.val : ℝ) + 3 / 2

def signedValue (s : Bool) (x : ℝ) : ℝ := if s then -x else x

def signedOrbit {m : ℕ} (a : BlockVector m) : Set (BlockVector m) :=
  {x | ∃ (p : Equiv.Perm (Fin m)) (s : Fin m → Bool),
    x = fun i => signedValue (s i) (a (p i))}

def cubeVertices (m : ℕ) : Set (BlockVector m) :=
  {d | ∀ i, d i = 1 ∨ d i = -1}

/-- A linear equivalence between the window and the pair of mean/difference vectors. -/
def pairMap (m : ℕ) : Window m ≃ₗ[ℝ] BlockVector m × BlockVector m where
  toFun w := (fun i => (w (i, false) + w (i, true)) / 2,
    fun i => w (i, true) - w (i, false))
  invFun x z := if z.2 then x.1 z.1 + x.2 z.1 / 2
    else x.1 z.1 - x.2 z.1 / 2
  left_inv w := by
    funext z
    rcases z with ⟨i, b⟩
    cases b <;> simp <;> ring
  right_inv x := by
    apply Prod.ext <;> funext i <;> simp
  map_add' w v := by
    apply Prod.ext <;> funext i <;> simp <;> ring
  map_smul' c w := by
    apply Prod.ext <;> funext i <;> simp <;> ring

theorem mean_liftBlocks {m : ℕ} (p : Equiv.Perm (Fin m)) (s t : Fin m → Bool)
    (i : Fin m) :
    (pairMap m (window (liftBlocks p s t))).1 i =
      signedValue (s i) (weight (p i)) := by
  cases hs : s i <;> cases ht : t i <;>
    simp [pairMap, window, liftBlocks, signedLabel, rank, weight, signedValue, hs, ht] <;> ring

theorem difference_liftBlocks {m : ℕ} (p : Equiv.Perm (Fin m)) (s t : Fin m → Bool)
    (i : Fin m) :
    (pairMap m (window (liftBlocks p s t))).2 i =
      signedValue (s i ^^ t i) 1 := by
  cases hs : s i <;> cases ht : t i <;>
    simp [pairMap, window, liftBlocks, signedLabel, rank, signedValue, hs, ht]

/-- The exact image of the entire generating set, with independent choices
in both factors. -/
theorem image_generators (m : ℕ) :
    pairMap m '' generators m = signedOrbit (weight (m := m)) ×ˢ cubeVertices m := by
  ext x
  constructor
  · rintro ⟨w, ⟨e, he, rfl⟩, rfl⟩
    obtain ⟨p, s, t, rfl⟩ := (wachs_iff_liftBlocks e).1 he
    refine ⟨⟨p, s, funext (mean_liftBlocks p s t)⟩, fun i => ?_⟩
    rw [difference_liftBlocks]
    cases (s i ^^ t i) <;> simp [signedValue]
  · rintro ⟨⟨p, s, hx⟩, hd⟩
    let t : Fin m → Bool := fun i => s i ^^ decide (x.2 i = -1)
    refine ⟨window (liftBlocks p s t), ⟨liftBlocks p s t, liftBlocks_wachs p s t, rfl⟩, ?_⟩
    apply Prod.ext <;> funext i
    · rw [mean_liftBlocks, hx]
    · rw [difference_liftBlocks]
      have hi := hd i
      rcases hi with hi | hi
      · simp [t, hi, signedValue]; norm_num
      · simp [t, hi, signedValue]

theorem convexHull_product (m : ℕ) :
    pairMap m '' convexHull ℝ (generators m) =
      convexHull ℝ (signedOrbit (weight (m := m))) ×ˢ convexHull ℝ (cubeVertices m) := by
  rw [show pairMap m '' convexHull ℝ (generators m) =
    convexHull ℝ (pairMap m '' generators m) from
      (pairMap m).toLinearMap.image_convexHull _]
  rw [image_generators, convexHull_prod]

open scoped BigOperators

theorem weight_pos {m : ℕ} (i : Fin m) : 0 < weight i := by
  unfold weight
  positivity

theorem weight_strictMono {m : ℕ} : StrictMono (weight (m := m)) := by
  intro i j hij
  have h : (i.val : ℝ) < j.val := by exact_mod_cast hij
  unfold weight
  linarith

theorem base_mem_signedOrbit {m : ℕ} (a : BlockVector m) : a ∈ signedOrbit a :=
  ⟨Equiv.refl _, fun _ => false, by funext i; rfl⟩
/-- Independent coordinate sign flips already span every direction.
Strict ordering of the weights is unnecessary for this dimension fact. -/
theorem signedOrbit_affineSpan {m : ℕ} (a : BlockVector m) (ha : ∀ i, a i ≠ 0) :
    affineSpan ℝ (signedOrbit a) = ⊤ := by
  classical
  rw [AffineSubspace.affineSpan_eq_top_iff_vectorSpan_eq_top_of_nonempty ℝ
    (BlockVector m) (BlockVector m) ⟨a, base_mem_signedOrbit a⟩]
  apply top_unique
  intro v _
  have hsingle (i : Fin m) : Pi.single i (v i) ∈ vectorSpan ℝ (signedOrbit a) := by
    let x : BlockVector m := fun j => signedValue (decide (j = i)) (a j)
    have hx : x ∈ signedOrbit a := ⟨Equiv.refl _, fun j => decide (j = i), rfl⟩
    have hd := vsub_mem_vectorSpan ℝ (base_mem_signedOrbit a) hx
    change a - x ∈ vectorSpan ℝ (signedOrbit a) at hd
    have he : Pi.single i (v i) = (v i / (2 * a i)) • (a - x) := by
      funext j
      by_cases hj : j = i
      · subst j
        simp [x, signedValue]
        field_simp [ha i]
        ring
      · simp [x, signedValue, hj]
    rw [he]
    exact Submodule.smul_mem _ _ hd
  have hsum : (∑ i : Fin m, Pi.single i (v i)) ∈ vectorSpan ℝ (signedOrbit a) :=
    Submodule.sum_mem _ fun i _ => hsingle i
  simpa only [LinearMap.sum_single_apply] using hsum

theorem cubeVertices_eq_signedOrbit (m : ℕ) :
    cubeVertices m = signedOrbit (fun _ : Fin m => (1 : ℝ)) := by
  ext x
  constructor
  · intro h
    refine ⟨Equiv.refl _, fun i => decide (x i = -1), ?_⟩
    funext i
    rcases h i with hi | hi
    · norm_num [hi, signedValue]
    · simp [hi, signedValue]
  · rintro ⟨p, s, rfl⟩ i
    cases hsi : s i <;> simp [signedValue, hsi]

theorem transformed_full_dimension (m : ℕ) :
    affineSpan ℝ (pairMap m '' convexHull ℝ (generators m)) = ⊤ := by
  rw [convexHull_product, affineSpan_prod_eq, affineSpan_convexHull, affineSpan_convexHull,
    cubeVertices_eq_signedOrbit]
  rw [signedOrbit_affineSpan _ (fun i => ne_of_gt (weight_pos i)),
    signedOrbit_affineSpan _ (fun _ => one_ne_zero)]
  exact AffineSubspace.prod_top_top

theorem window_full_dimension (m : ℕ) :
    affineSpan ℝ (convexHull ℝ (generators m)) = ⊤ := by
  let f := (pairMap m).symm.toAffineEquiv.toAffineMap
  have h := transformed_full_dimension m
  have h' := congrArg (AffineSubspace.map f) h
  rw [AffineSubspace.map_span, AffineMap.map_top_of_surjective f
    (show Function.Surjective f from (pairMap m).symm.surjective)] at h'
  change affineSpan ℝ ((pairMap m).symm '' (pairMap m '' convexHull ℝ (generators m))) = ⊤ at h'
  simpa only [Set.image_image, LinearEquiv.symm_apply_apply, Set.image_id'] using h'

theorem window_intrinsic_dimension (m : ℕ) :
    Module.finrank ℝ (affineSpan ℝ (convexHull ℝ (generators m))).direction = 2 * m := by
  rw [window_full_dimension, AffineSubspace.direction_top, finrank_top,
    Module.finrank_pi]
  simp [Fintype.card_prod, Nat.mul_comm]

end
end WachsSignedProduct
