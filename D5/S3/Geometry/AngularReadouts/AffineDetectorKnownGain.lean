/- GID: D5/S3/Geometry/AngularReadouts/AffineDetectorKnownGain
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/AffineDetectorKnownGain
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Matched rotation fibers and fixed-table collisions at known positive gain. -/
import D5.S3.Geometry.AngularReadouts.SingleAxisPhaseInversion
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination

/-! A two-coordinate affine detector with supplied positive gain. -/

noncomputable section

namespace D5.S3.Geometry.AngularReadouts.AffineDetectorKnownGain

open SingleAxisPhaseInversion (Detector Rotation identity halfTurn)

private def normSq (x : ℝ × ℝ) : ℝ := x.1 ^ 2 + x.2 ^ 2
private def dot (x y : ℝ × ℝ) : ℝ := x.1 * y.1 + x.2 * y.2
private def det (x y : ℝ × ℝ) : ℝ := x.1 * y.2 - x.2 * y.1

/-- The squared gain of the linear part of an affine detector. -/
def detectorGainSq (d : Detector) : ℝ := normSq (d.a, d.b)

/-- An ordered shot direction of Euclidean length one. -/
def UnitPointer := {u : ℝ × ℝ // u.1 ^ 2 + u.2 ^ 2 = 1}

private def transported (d : Detector) (q : Rotation) : ℝ × ℝ :=
  (d.a * q.c + d.b * q.s, d.b * q.c - d.a * q.s)

/-- Ordered readings within each route, grouped using the known route of each shot. -/
def fixedReadings (ref out : List UnitPointer) (d : Detector) (q : Rotation) :
    List ℝ × List ℝ :=
  (ref.map (fun u => d.bias + dot (d.a, d.b) u.val),
   out.map (fun u => d.bias + dot (transported d q) u.val))

/-- On each route the two shots use the first and second coordinate pointers, in order. -/
def MatchedFits (g : ℝ) (A B : ℝ × ℝ) (q : Rotation) : Prop :=
  ∃ d : Detector, detectorGainSq d = g ^ 2 ∧
    A = (d.bias + d.a, d.bias + d.b) ∧
    B = (d.bias + (transported d q).1, d.bias + (transported d q).2)

private theorem transported_norm (d : Detector) (q : Rotation) :
    normSq (transported d q) = detectorGainSq d := by
  calc
    _ = detectorGainSq d * (q.c ^ 2 + q.s ^ 2) := by
      unfold transported detectorGainSq normSq
      dsimp
      ring
    _ = _ := by rw [q.unit, mul_one]

private def rotationOf (g : ℝ) (d v : ℝ × ℝ) (hg : 0 < g)
    (hd : normSq d = g ^ 2) (hv : normSq v = g ^ 2) : Rotation where
  c := dot d v / g ^ 2
  s := det v d / g ^ 2
  unit := by
    have h : dot d v ^ 2 + det v d ^ 2 = normSq d * normSq v := by
      unfold dot det normSq
      ring
    rw [div_pow, div_pow, ← add_div, h, hd, hv]
    field_simp [ne_of_gt hg]

private theorem transported_rotationOf (g z : ℝ) (d v : ℝ × ℝ) (hg : 0 < g)
    (hd : normSq d = g ^ 2) (hv : normSq v = g ^ 2) :
    transported ⟨z, d.1, d.2⟩ (rotationOf g d v hg hd hv) = v := by
  apply Prod.ext
  · change d.1 * (dot d v / g ^ 2) + d.2 * (det v d / g ^ 2) = v.1
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff (pow_ne_zero _ (ne_of_gt hg))]
    calc
      _ = v.1 * normSq d := by unfold dot det normSq; ring
      _ = _ := by rw [hd]
  · change d.2 * (dot d v / g ^ 2) - d.1 * (det v d / g ^ 2) = v.2
    rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div, div_eq_iff (pow_ne_zero _ (ne_of_gt hg))]
    calc
      _ = v.2 * normSq d := by unfold dot det normSq; ring
      _ = _ := by rw [hd]

private theorem rotation_coordinates (g : ℝ) (hg : 0 < g) (d : Detector)
    (hd : detectorGainSq d = g ^ 2) (q : Rotation) :
    q.c = dot (d.a, d.b) (transported d q) / g ^ 2 ∧
    q.s = det (transported d q) (d.a, d.b) / g ^ 2 := by
  have hG := pow_ne_zero 2 (ne_of_gt hg)
  constructor <;> apply (eq_div_iff hG).mpr
  · rw [← hd]
    unfold detectorGainSq normSq dot transported
    dsimp
    ring
  · rw [← hd]
    unfold detectorGainSq normSq det transported
    dsimp
    ring

private theorem matched_bias (g : ℝ) (hg : 0 < g) (A B : ℝ × ℝ) (q : Rotation) :
    let w := (A.1 - B.1, A.2 - B.2)
    let m := ((A.1 + B.1) / 2, (A.2 + B.2) / 2)
    let C := g ^ 2 - normSq w / 4
    MatchedFits g A B q ↔ ∃ z : ℝ,
      let n := (m.1 - z, m.2 - z)
      dot n w = 0 ∧ normSq n = C ∧
      q.c = 1 - normSq w / (2 * g ^ 2) ∧ q.s = det n w / g ^ 2 := by
  intro w m C
  let ref (z : ℝ) := (A.1 - z, A.2 - z)
  let out (z : ℝ) := (B.1 - z, B.2 - z)
  have norms (z : ℝ) :
      (normSq (ref z) = g ^ 2 ∧ normSq (out z) = g ^ 2) ↔
      (dot (m.1 - z, m.2 - z) w = 0 ∧ normSq (m.1 - z, m.2 - z) = C) := by
    dsimp [normSq, dot, ref, out, C, m, w]
    constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> linarith only [h₁, h₂]
  have phase (z : ℝ) (hd : normSq (ref z) = g ^ 2) (hv : normSq (out z) = g ^ 2) :
      dot (ref z) (out z) / g ^ 2 = 1 - normSq w / (2 * g ^ 2) ∧
      det (out z) (ref z) / g ^ 2 = det (m.1 - z, m.2 - z) w / g ^ 2 := by
    have h : dot (ref z) (out z) = g ^ 2 - normSq w / 2 := by
      unfold normSq ref at hd
      unfold normSq out at hv
      unfold dot ref out normSq w
      dsimp at *
      linarith only [hd, hv]
    constructor
    · rw [h]
      field_simp [ne_of_gt hg]
    · congr 1
      unfold det out ref m w
      dsimp
      ring
  constructor
  · rintro ⟨d, hd, rfl, rfl⟩
    have hA : ref d.bias = (d.a, d.b) := by ext <;> simp [ref]
    have hB : out d.bias = transported d q := by ext <;> simp [out]
    have hnorm : normSq (ref d.bias) = g ^ 2 ∧ normSq (out d.bias) = g ^ 2 :=
      ⟨by rw [hA]; exact hd, by rw [hB, transported_norm, hd]⟩
    obtain ⟨horth, hn⟩ := (norms d.bias).mp hnorm
    obtain ⟨hc, hs⟩ := phase d.bias hnorm.1 hnorm.2
    obtain ⟨qc, qs⟩ := rotation_coordinates g hg d hd q
    rw [hA, hB] at hc hs
    exact ⟨d.bias, horth, hn, qc.trans hc, qs.trans hs⟩
  · rintro ⟨z, horth, hn, hc, hs⟩
    obtain ⟨hd, hv⟩ := (norms z).mpr ⟨horth, hn⟩
    obtain ⟨cosine, sine⟩ := phase z hd hv
    have hq : q = rotationOf g (ref z) (out z) hg hd hv :=
      Rotation.ext (hc.trans cosine.symm) (hs.trans sine.symm)
    subst q
    refine ⟨⟨z, (ref z).1, (ref z).2⟩, hd, ?_, ?_⟩
    · ext <;> simp [ref]
    · rw [transported_rotationOf g z (ref z) (out z) hg hd hv]
      ext <;> simp [out]

private theorem matched_exists (g : ℝ) (hg : 0 < g) (A B : ℝ × ℝ) (z : ℝ)
    (hd : normSq (A.1 - z, A.2 - z) = g ^ 2)
    (hv : normSq (B.1 - z, B.2 - z) = g ^ 2) :
    ∃ q, MatchedFits g A B q ∧
      q.s = det (B.1 - z, B.2 - z) (A.1 - z, A.2 - z) / g ^ 2 := by
  let d := (A.1 - z, A.2 - z)
  let v := (B.1 - z, B.2 - z)
  refine ⟨rotationOf g d v hg hd hv, ⟨⟨z, d.1, d.2⟩, hd, ?_, ?_⟩, rfl⟩
  · ext <;> simp [d]
  · rw [transported_rotationOf g z d v hg hd hv]
    ext <;> simp [v]

/-- The image and every rotation fiber of the two matched pairs at positive known gain. -/
theorem matched_fit_iff (g : ℝ) (hg : 0 < g) (A B : ℝ × ℝ) :
    let w := (A.1 - B.1, A.2 - B.2)
    let m := ((A.1 + B.1) / 2, (A.2 + B.2) / 2)
    let C := g ^ 2 - (w.1 ^ 2 + w.2 ^ 2) / 4
    let c := 1 - (w.1 ^ 2 + w.2 ^ 2) / (2 * g ^ 2)
    let z₀ := (m.1 * w.1 + m.2 * w.2) / (w.1 + w.2)
    let s₀ := ((m.1 - z₀) * w.2 - (m.2 - z₀) * w.1) / g ^ 2
    let s := Real.sqrt (C / 2) * (w.2 - w.1) / g ^ 2
    (w = (0, 0) →
      ((∃ q, MatchedFits g A B q) ↔ (A.1 - A.2) ^ 2 ≤ 2 * g ^ 2) ∧
      ∀ q, MatchedFits g A B q ↔ (A.1 - A.2) ^ 2 ≤ 2 * g ^ 2 ∧ q = identity) ∧
    (w.1 + w.2 ≠ 0 →
      ((∃ q, MatchedFits g A B q) ↔ (m.1 - z₀) ^ 2 + (m.2 - z₀) ^ 2 = C) ∧
      ∀ q, MatchedFits g A B q ↔
        (m.1 - z₀) ^ 2 + (m.2 - z₀) ^ 2 = C ∧ q.c = c ∧ q.s = s₀) ∧
    (w ≠ (0, 0) → w.1 + w.2 = 0 →
      ((∃ q, MatchedFits g A B q) ↔ m.1 * w.1 + m.2 * w.2 = 0 ∧ 0 ≤ C) ∧
      (∀ q, MatchedFits g A B q ↔
        m.1 * w.1 + m.2 * w.2 = 0 ∧ 0 ≤ C ∧ q.c = c ∧ (q.s = s ∨ q.s = -s)) ∧
      (m.1 * w.1 + m.2 * w.2 = 0 → 0 ≤ C →
        ∃ p r, MatchedFits g A B p ∧ MatchedFits g A B r ∧
          p.c = r.c ∧ p.s = -r.s ∧ (p = r ↔ C = 0) ∧ (p = halfTurn ↔ C = 0))) := by
  intro w m C c z₀ s₀ s
  have fit (q : Rotation) : MatchedFits g A B q ↔ ∃ z : ℝ,
      dot (m.1 - z, m.2 - z) w = 0 ∧ normSq (m.1 - z, m.2 - z) = C ∧
      q.c = c ∧ q.s = det (m.1 - z, m.2 - z) w / g ^ 2 :=
    matched_bias g hg A B q
  have exists_fit (z : ℝ) (ho : dot (m.1 - z, m.2 - z) w = 0)
      (hn : normSq (m.1 - z, m.2 - z) = C) :
      ∃ q, MatchedFits g A B q ∧ q.c = c ∧ q.s = det (m.1 - z, m.2 - z) w / g ^ 2 := by
    have hnorm : normSq (A.1 - z, A.2 - z) = g ^ 2 ∧
        normSq (B.1 - z, B.2 - z) = g ^ 2 := by
      constructor <;> dsimp [C, w, m, dot, normSq] at * <;> linarith only [ho, hn]
    obtain ⟨q, hq, hs⟩ := matched_exists g hg A B z hnorm.1 hnorm.2
    obtain ⟨_, _, _, hc, _⟩ := (fit q).mp hq
    refine ⟨q, hq, hc, hs.trans ?_⟩
    congr 1
    dsimp [det, m, w]
    ring
  refine ⟨?_, ?_, ?_⟩
  · intro hzero
    have hAB : A = B := by
      apply Prod.ext
      · have h := congrArg Prod.fst hzero
        change A.1 - B.1 = 0 at h
        linarith
      · have h := congrArg Prod.snd hzero
        change A.2 - B.2 = 0 at h
        linarith
    have hm : m = A := by
      apply Prod.ext
      · change (A.1 + B.1) / 2 = A.1
        rw [← hAB]
        ring
      · change (A.2 + B.2) / 2 = A.2
        rw [← hAB]
        ring
    have hC : C = g ^ 2 := by change g ^ 2 - normSq w / 4 = _; simp [hzero, normSq]
    have hc : c = 1 := by change 1 - normSq w / (2 * g ^ 2) = _; simp [hzero, normSq]
    have iff_id (q : Rotation) : MatchedFits g A B q ↔
        (A.1 - A.2) ^ 2 ≤ 2 * g ^ 2 ∧ q = identity := by
      rw [fit]
      constructor
      · rintro ⟨z, _, hn, hcos, hsin⟩
        rw [hm, hC] at hn
        refine ⟨?_, Rotation.ext (hcos.trans hc) ?_⟩
        · unfold normSq at hn
          dsimp at hn
          nlinarith only [hn, sq_nonneg (A.1 + A.2 - 2 * z)]
        · simpa [hzero, det, identity] using hsin
      · rintro ⟨hr, rfl⟩
        let t := Real.sqrt (g ^ 2 / 2 - (A.1 - A.2) ^ 2 / 4)
        have ht : t ^ 2 = g ^ 2 / 2 - (A.1 - A.2) ^ 2 / 4 :=
          Real.sq_sqrt (by linarith only [hr])
        refine ⟨(A.1 + A.2) / 2 - t, ?_, ?_, hc.symm, ?_⟩
        · simp [dot, hzero]
        · rw [hm, hC]
          unfold normSq
          dsimp
          linarith only [ht]
        · simp [hzero, det, identity]
    exact ⟨⟨fun ⟨q, h⟩ => ((iff_id q).mp h).1,
      fun h => ⟨identity, (iff_id identity).mpr ⟨h, rfl⟩⟩⟩, iff_id⟩
  · intro hsum
    have orth (z : ℝ) : dot (m.1 - z, m.2 - z) w = 0 ↔ z = z₀ := by
      change (m.1 - z) * w.1 + (m.2 - z) * w.2 = 0 ↔
        z = (m.1 * w.1 + m.2 * w.2) / (w.1 + w.2)
      rw [eq_div_iff hsum]
      constructor <;> intro h <;> linarith only [h]
    have iff_single (q : Rotation) : MatchedFits g A B q ↔
        normSq (m.1 - z₀, m.2 - z₀) = C ∧ q.c = c ∧ q.s = s₀ := by
      rw [fit]
      constructor
      · rintro ⟨z, ho, h⟩
        rwa [(orth z).mp ho] at h
      · exact fun h => ⟨z₀, (orth z₀).mpr rfl, h⟩
    exact ⟨⟨fun ⟨q, h⟩ => ((iff_single q).mp h).1,
      fun h => by
        obtain ⟨q, hq, _, _⟩ := exists_fit z₀ ((orth z₀).mpr rfl) h
        exact ⟨q, hq⟩⟩, iff_single⟩
  · intro hw hsum
    have hw₁ : w.1 ≠ 0 := by
      intro h
      exact hw (Prod.ext h (by linarith only [hsum, h]))
    have hanti : w.2 = -w.1 := by linarith only [hsum]
    have orth (z : ℝ) : dot (m.1 - z, m.2 - z) w = dot m w := by
      change (m.1 - z) * w.1 + (m.2 - z) * w.2 = _
      rw [dot, hanti]
      ring
    have hdiag (h : dot m w = 0) : m.1 = m.2 := by
      apply sub_eq_zero.mp
      have hh : (m.1 - m.2) * w.1 = 0 := by
        unfold dot at h
        rw [hanti] at h
        linarith only [h]
      exact (mul_eq_zero.mp hh).resolve_right hw₁
    let t := Real.sqrt (C / 2)
    have center (h : dot m w = 0) (x : ℝ) (hx : x ^ 2 = C / 2) :
        dot (m.1 - (m.1 - x), m.2 - (m.1 - x)) w = 0 ∧
        normSq (m.1 - (m.1 - x), m.2 - (m.1 - x)) = C := by
      refine ⟨(orth _).trans h, ?_⟩
      have hh := hdiag h
      change (m.1 - (m.1 - x)) ^ 2 + (m.2 - (m.1 - x)) ^ 2 = C
      rw [← hh]
      linarith only [hx]
    have iff_pair (q : Rotation) : MatchedFits g A B q ↔
        dot m w = 0 ∧ 0 ≤ C ∧ q.c = c ∧ (q.s = s ∨ q.s = -s) := by
      rw [fit]
      constructor
      · rintro ⟨z, ho, hn, hc, hs⟩
        rw [orth] at ho
        have hh := hdiag ho
        have hn' : 2 * (m.1 - z) ^ 2 = C := by
          change (m.1 - z) ^ 2 + (m.2 - z) ^ 2 = C at hn
          rw [← hh] at hn
          linarith only [hn]
        have hC : 0 ≤ C := by rw [← hn']; positivity
        have ht : t ^ 2 = C / 2 := Real.sq_sqrt (by linarith only [hC])
        refine ⟨ho, hC, hc, ?_⟩
        have hs' : q.s = (m.1 - z) * (w.2 - w.1) / g ^ 2 := by
          rw [hs]
          congr 1
          change (m.1 - z) * w.2 - (m.2 - z) * w.1 = _
          rw [← hh]
          ring
        rcases eq_or_eq_neg_of_sq_eq_sq (m.1 - z) t (by linarith only [hn', ht]) with he | he
        · left
          simpa only [he] using hs'
        · right
          simpa only [he, neg_mul, neg_div] using hs'
      · rintro ⟨ho, hC, hc, hs⟩
        have ht : t ^ 2 = C / 2 := Real.sq_sqrt (by linarith only [hC])
        have findBias (x : ℝ) (hx : x ^ 2 = C / 2)
            (hsx : q.s = x * (w.2 - w.1) / g ^ 2) : ∃ z : ℝ,
            dot (m.1 - z, m.2 - z) w = 0 ∧ normSq (m.1 - z, m.2 - z) = C ∧
              q.c = c ∧ q.s = det (m.1 - z, m.2 - z) w / g ^ 2 := by
          obtain ⟨horth, hn⟩ := center ho x hx
          refine ⟨m.1 - x, horth, hn, hc, hsx.trans ?_⟩
          congr 1
          change _ = (m.1 - (m.1 - x)) * w.2 - (m.2 - (m.1 - x)) * w.1
          rw [← hdiag ho]
          ring
        rcases hs with hs | hs
        · exact findBias t ht hs
        · exact findBias (-t) (by simpa only [neg_sq] using ht)
            (by simpa only [neg_mul, neg_div] using hs)
    have exists_pair (ho : dot m w = 0) (x : ℝ) (hx : x ^ 2 = C / 2) :
        ∃ q, MatchedFits g A B q ∧ q.c = c ∧ q.s = x * (w.2 - w.1) / g ^ 2 := by
      obtain ⟨horth, hn⟩ := center ho x hx
      obtain ⟨q, hq, hc, hs⟩ := exists_fit _ horth hn
      refine ⟨q, hq, hc, hs.trans ?_⟩
      congr 1
      change (m.1 - (m.1 - x)) * w.2 - (m.2 - (m.1 - x)) * w.1 = _
      rw [← hdiag ho]
      ring
    refine ⟨⟨fun ⟨q, h⟩ => ⟨((iff_pair q).mp h).1, ((iff_pair q).mp h).2.1⟩,
      ?_⟩, iff_pair, ?_⟩
    · rintro ⟨ho, hC⟩
      obtain ⟨horth, hn⟩ := center ho t (Real.sq_sqrt (by linarith only [hC]))
      obtain ⟨q, hq, _, _⟩ := exists_fit _ horth hn
      exact ⟨q, hq⟩
    · intro ho hC
      have ht : t ^ 2 = C / 2 := Real.sq_sqrt (by linarith only [hC])
      obtain ⟨p, hp, pc, ps⟩ := exists_pair ho t ht
      obtain ⟨r, hr, rc, rs⟩ := exists_pair ho (-t) (by simpa only [neg_sq] using ht)
      have hop : p.s = -r.s := by rw [ps, rs, neg_mul, neg_div, neg_neg]
      have hsin_zero : p.s = 0 ↔ C = 0 := by
        have hdiff : w.2 - w.1 ≠ 0 := by rw [hanti]; intro h; apply hw₁; linarith only [h]
        rw [ps, div_eq_zero_iff, or_iff_left (pow_ne_zero _ (ne_of_gt hg)),
          mul_eq_zero, or_iff_left hdiff]
        constructor
        · intro h
          rw [h] at ht
          linarith only [ht]
        · intro h
          dsimp [t]
          rw [h, zero_div, Real.sqrt_zero]
      refine ⟨p, r, hp, hr, pc.trans rc.symm, hop, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      · intro h
        rw [← h] at hop
        exact hsin_zero.mp (by linarith only [hop])
      · intro h
        have hz := hsin_zero.mpr h
        exact Rotation.ext (pc.trans rc.symm) (by linarith only [hop, hz])
      · intro h
        exact hsin_zero.mp (congrArg Rotation.s h)
      · intro h
        apply Rotation.ext _ (hsin_zero.mpr h)
        have hn : w.1 ^ 2 + w.2 ^ 2 = 4 * g ^ 2 := by dsimp [C] at h; linarith only [h]
        rw [pc]
        change 1 - (w.1 ^ 2 + w.2 ^ 2) / (2 * g ^ 2) = -1
        rw [hn]
        field_simp [ne_of_gt hg]
        norm_num


private def quarter (u : ℝ × ℝ) : ℝ × ℝ := (-u.2, u.1)

private def scale (a : ℝ) (u : ℝ × ℝ) : ℝ × ℝ := (a * u.1, a * u.2)

private def KernelAtGain (g : ℝ) (route : List UnitPointer) : Prop :=
  ∃ x : ℝ × ℝ, normSq x = g ^ 2 ∧ ∀ u ∈ route, dot x u.val = 0

private theorem quarter_kernel (g : ℝ) (u : UnitPointer) :
    normSq (scale g (quarter u.val)) = g ^ 2 ∧ dot (scale g (quarter u.val)) u.val = 0 := by
  have hu := u.property
  unfold normSq dot scale quarter
  dsimp
  constructor
  · linear_combination g ^ 2 * hu
  · ring

private theorem kernel_of_length_lt_two (g : ℝ) (route : List UnitPointer)
    (h : route.length < 2) : KernelAtGain g route := by
  cases route with
  | nil =>
    exact ⟨(g, 0), by simp [normSq], by simp⟩
  | cons u rest =>
    cases rest with
    | nil =>
      obtain ⟨hn, ho⟩ := quarter_kernel g u
      exact ⟨scale g (quarter u.val), hn, by simpa using ho⟩
    | cons v rest => simp at h

private theorem two_pointer_direction (g : ℝ) (u v : UnitPointer)
    (h : ¬ KernelAtGain g [u, v]) :
    ∃ w : ℝ × ℝ, 0 < normSq w ∧ ∀ p ∈ [u, v], dot w p.val = 1 := by
  have hu := u.property
  have hv := v.property
  let b := dot u.val v.val
  have hb : 1 + b ≠ 0 := by
    intro hz
    have hsum : (u.val.1 + v.val.1) ^ 2 + (u.val.2 + v.val.2) ^ 2 = 0 := by
      dsimp [b, dot] at hz
      linarith only [hz, hu, hv]
    have hx : v.val.1 = -u.val.1 := by
      have hs : (u.val.1 + v.val.1) ^ 2 = 0 := by
        nlinarith only [hsum, sq_nonneg (u.val.1 + v.val.1), sq_nonneg (u.val.2 + v.val.2)]
      linarith only [eq_zero_of_pow_eq_zero hs]
    have hy : v.val.2 = -u.val.2 := by
      have hs : (u.val.2 + v.val.2) ^ 2 = 0 := by
        nlinarith only [hsum, sq_nonneg (u.val.1 + v.val.1), sq_nonneg (u.val.2 + v.val.2)]
      linarith only [eq_zero_of_pow_eq_zero hs]
    obtain ⟨hn, ho⟩ := quarter_kernel g u
    refine h ⟨_, hn, ?_⟩
    have hov : dot (scale g (quarter u.val)) v.val = 0 := by
      unfold dot
      rw [hx, hy]
      dsimp [scale, quarter]
      ring
    simpa using And.intro ho hov
  let w := scale (1 / (1 + b)) (u.val.1 + v.val.1, u.val.2 + v.val.2)
  have hdot (p : ℝ × ℝ) :
      dot w p = (dot u.val p + dot v.val p) / (1 + b) := by
    dsimp [w, scale, dot]
    ring
  have hwu : dot w u.val = 1 := by
    rw [hdot, div_eq_iff hb, one_mul]
    dsimp [dot, b]
    linarith only [hu]
  have hwv : dot w v.val = 1 := by
    rw [hdot, div_eq_iff hb, one_mul]
    dsimp [dot, b]
    linarith only [hv]
  refine ⟨w, ?_, by simpa using And.intro hwu hwv⟩
  have hn : 0 ≤ normSq w := by unfold normSq; positivity
  apply lt_of_le_of_ne hn
  intro he
  unfold normSq at he
  have hx : w.1 = 0 := by
    have hh : w.1 ^ 2 = 0 := by nlinarith only [he, sq_nonneg w.1, sq_nonneg w.2]
    exact eq_zero_of_pow_eq_zero hh
  have hy : w.2 = 0 := by
    have hh : w.2 ^ 2 = 0 := by nlinarith only [he, sq_nonneg w.1, sq_nonneg w.2]
    exact eq_zero_of_pow_eq_zero hh
  simp [dot, hx, hy] at hwu

private theorem two_directions_of_no_kernel (g : ℝ) (ref out : List UnitPointer)
    (hcount : ref.length + out.length ≤ 4) (hA : ¬ KernelAtGain g ref)
    (hB : ¬ KernelAtGain g out) :
    ∃ wA wB : ℝ × ℝ, (0 < normSq wA ∧ ∀ u ∈ ref, dot wA u.val = 1) ∧
      (0 < normSq wB ∧ ∀ u ∈ out, dot wB u.val = 1) := by
  have hmin (route : List UnitPointer) (h : ¬ KernelAtGain g route) : 2 ≤ route.length :=
    le_of_not_gt (fun hlt => h (kernel_of_length_lt_two g route hlt))
  have getDirection (route : List UnitPointer) (hlen : route.length = 2)
      (h : ¬ KernelAtGain g route) :
      ∃ w : ℝ × ℝ, 0 < normSq w ∧ ∀ u ∈ route, dot w u.val = 1 := by
    match route with
    | [u, v] => exact two_pointer_direction g u v h
    | [] | [_] | _ :: _ :: _ :: _ => simp at hlen
  have hminA := hmin ref hA
  have hminB := hmin out hB
  obtain ⟨wA, ha⟩ := getDirection ref (by omega) hA
  obtain ⟨wB, hb⟩ := getDirection out (by omega) hB
  exact ⟨wA, wB, ha, hb⟩

private theorem small_shift (g a b : ℝ) (hg : 0 < g) (ha : 0 < a) (hb : 0 < b) :
    ∃ t : ℝ, 0 < t ∧ t ^ 2 * a < g ^ 2 ∧ t ^ 2 * b < g ^ 2 := by
  let t := min (g / (2 * Real.sqrt a)) (g / (2 * Real.sqrt b))
  have ha' := Real.sqrt_pos.2 ha
  have hb' := Real.sqrt_pos.2 hb
  have ht : 0 < t := lt_min (by positivity) (by positivity)
  have bound (x : ℝ) (hx : 0 < x) (hle : t ≤ g / (2 * Real.sqrt x)) : t ^ 2 * x < g ^ 2 := by
    have hpos := Real.sqrt_pos.2 hx
    have hmul := (le_div_iff₀ (by positivity : 0 < 2 * Real.sqrt x)).mp hle
    have hlt : t * Real.sqrt x < g := by linarith only [hmul, hg]
    have hnonneg : 0 ≤ t * Real.sqrt x := by positivity
    have hs : (t * Real.sqrt x) ^ 2 < g ^ 2 :=
      (sq_lt_sq' (by linarith only [hnonneg, hg]) hlt)
    rwa [mul_pow, Real.sq_sqrt hx.le] at hs
  exact ⟨t, ht, bound a ha (min_le_left _ _), bound b hb (min_le_right _ _)⟩

private def shifted (β t : ℝ) (w : ℝ × ℝ) : ℝ × ℝ :=
  (-β * w.2 + t * w.1, β * w.1 + t * w.2)

private theorem shifted_norm (g β t : ℝ) (w : ℝ × ℝ)
    (hβ : β ^ 2 = (g ^ 2 - t ^ 2 * normSq w) / normSq w) (hw : 0 < normSq w) :
    normSq (shifted β t w) = g ^ 2 := by
  calc
    _ = β ^ 2 * normSq w + t ^ 2 * normSq w := by unfold normSq shifted; dsimp; ring
    _ = _ := by rw [hβ, div_mul_cancel₀ _ hw.ne']; ring

private theorem shifted_reading (β t : ℝ) (w u : ℝ × ℝ) (h : dot w u = 1) :
    t + dot (shifted β (-t) w) u = -t + dot (shifted β t w) u := by
  unfold dot shifted at *
  dsimp at *
  linear_combination -2 * t * h

private theorem shifted_det (β t : ℝ) (w : ℝ × ℝ) :
    det (shifted β (-t) w) (shifted β t w) = -2 * β * t * normSq w := by
  unfold det shifted normSq
  dsimp
  ring

private theorem transported_det (d e : Detector) (q : Rotation) :
    det (transported d q) (transported e q) = det (d.a, d.b) (e.a, e.b) := by
  calc
    _ = (q.c ^ 2 + q.s ^ 2) * det (d.a, d.b) (e.a, e.b) := by
      unfold det transported
      dsimp
      ring
    _ = _ := by rw [q.unit, one_mul]

/-- Every fixed table of at most four unit-pointer shots has a collision at each positive gain. -/
theorem four_shot_collision (g : ℝ) (hg : 0 < g) (ref out : List UnitPointer)
    (hcount : ref.length + out.length ≤ 4) :
    ∃ dMinus dPlus : Detector, ∃ qMinus qPlus : Rotation, detectorGainSq dMinus = g ^ 2 ∧
      detectorGainSq dPlus = g ^ 2 ∧ qMinus ≠ qPlus ∧
      fixedReadings ref out dMinus qMinus = fixedReadings ref out dPlus qPlus := by
  classical
  have collide (zMinus zPlus : ℝ) (dMinus dPlus vMinus vPlus : ℝ × ℝ)
      (hdMinus : normSq dMinus = g ^ 2) (hdPlus : normSq dPlus = g ^ 2)
      (hvMinus : normSq vMinus = g ^ 2) (hvPlus : normSq vPlus = g ^ 2)
      (hRef : ∀ u ∈ ref, zMinus + dot dMinus u.val = zPlus + dot dPlus u.val)
      (hOut : ∀ u ∈ out, zMinus + dot vMinus u.val = zPlus + dot vPlus u.val)
      (hrot : det dMinus dPlus ≠ det vMinus vPlus ∨ dot dMinus vMinus ≠ dot dPlus vPlus) :
      ∃ eMinus ePlus : Detector, ∃ qMinus qPlus : Rotation, detectorGainSq eMinus = g ^ 2 ∧
        detectorGainSq ePlus = g ^ 2 ∧ qMinus ≠ qPlus ∧
        fixedReadings ref out eMinus qMinus = fixedReadings ref out ePlus qPlus := by
    let eMinus : Detector := ⟨zMinus, dMinus.1, dMinus.2⟩
    let ePlus : Detector := ⟨zPlus, dPlus.1, dPlus.2⟩
    let qMinus := rotationOf g dMinus vMinus hg hdMinus hvMinus
    let qPlus := rotationOf g dPlus vPlus hg hdPlus hvPlus
    have hMinus : transported eMinus qMinus = vMinus := transported_rotationOf g zMinus dMinus vMinus hg hdMinus hvMinus
    have hPlus : transported ePlus qPlus = vPlus := transported_rotationOf g zPlus dPlus vPlus hg hdPlus hvPlus
    refine ⟨eMinus, ePlus, qMinus, qPlus, hdMinus, hdPlus, ?_, ?_⟩
    · intro he
      rcases hrot with h | h
      · apply h
        rw [← hMinus, ← hPlus, he, transported_det]
      · apply h
        have hc := congrArg Rotation.c he
        change dot dMinus vMinus / g ^ 2 = dot dPlus vPlus / g ^ 2 at hc
        exact (div_left_inj' (pow_ne_zero _ (ne_of_gt hg))).mp hc
    · unfold fixedReadings
      rw [hMinus, hPlus]
      exact Prod.ext (List.map_congr_left hRef) (List.map_congr_left hOut)
  have antipodal (x : ℝ × ℝ) (hx : normSq x = g ^ 2) :
      normSq (scale (-1) x) = g ^ 2 ∧ dot x (scale (-1) x) ≠ dot x x ∧
        dot (scale (-1) x) x ≠ dot x x := by
    unfold normSq dot scale at *
    dsimp at *
    refine ⟨?_, ?_, ?_⟩
    · linarith only [hx]
    · intro h
      nlinarith only [h, hx, sq_pos_of_pos hg]
    · intro h
      nlinarith only [h, hx, sq_pos_of_pos hg]
  have kernel_reading (route : List UnitPointer) (x : ℝ × ℝ)
      (hk : ∀ u ∈ route, dot x u.val = 0) :
      ∀ u ∈ route, 0 + dot (scale (-1) x) u.val = 0 + dot x u.val := by
    intro u hu
    have h := hk u hu
    unfold dot scale at *
    dsimp at *
    linarith only [h]
  by_cases hA : KernelAtGain g ref
  · obtain ⟨x, hx, hk⟩ := hA
    obtain ⟨hn, _, hcos⟩ := antipodal x hx
    exact collide 0 0 (scale (-1) x) x x x hn hx hx hx
      (kernel_reading ref x hk) (fun _ _ => rfl) (Or.inr hcos)
  by_cases hB : KernelAtGain g out
  · obtain ⟨x, hx, hk⟩ := hB
    obtain ⟨hn, hcos, _⟩ := antipodal x hx
    exact collide 0 0 x x (scale (-1) x) x hx hx hn hx
      (fun _ _ => rfl) (kernel_reading out x hk) (Or.inr hcos)
  obtain ⟨wA, wB, ⟨hApos, hAdot⟩, ⟨hBpos, hBdot⟩⟩ :=
    two_directions_of_no_kernel g ref out hcount hA hB
  obtain ⟨t, ht, htA, htB⟩ := small_shift g (normSq wA) (normSq wB) hg hApos hBpos
  let βA := Real.sqrt ((g ^ 2 - t ^ 2 * normSq wA) / normSq wA)
  let βB := Real.sqrt ((g ^ 2 - t ^ 2 * normSq wB) / normSq wB)
  have hβA : 0 < βA := Real.sqrt_pos.2 (div_pos (sub_pos.mpr htA) hApos)
  have hβB : 0 < βB := Real.sqrt_pos.2 (div_pos (sub_pos.mpr htB) hBpos)
  have hsA : βA ^ 2 = (g ^ 2 - t ^ 2 * normSq wA) / normSq wA :=
    Real.sq_sqrt (div_nonneg (sub_nonneg.mpr htA.le) hApos.le)
  have hsB : (-βB) ^ 2 = (g ^ 2 - t ^ 2 * normSq wB) / normSq wB := by
    rw [neg_sq]
    exact Real.sq_sqrt (div_nonneg (sub_nonneg.mpr htB.le) hBpos.le)
  refine collide t (-t) (shifted βA (-t) wA) (shifted βA t wA)
    (shifted (-βB) (-t) wB) (shifted (-βB) t wB) ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · apply shifted_norm g βA (-t) wA _ hApos
    rw [neg_sq]
    exact hsA
  · exact shifted_norm g βA t wA hsA hApos
  · apply shifted_norm g (-βB) (-t) wB _ hBpos
    simpa only [neg_sq] using hsB
  · exact shifted_norm g (-βB) t wB hsB hBpos
  · exact fun u hu => shifted_reading βA t wA u.val (hAdot u hu)
  · exact fun u hu => shifted_reading (-βB) t wB u.val (hBdot u hu)
  · left
    rw [shifted_det, shifted_det]
    have ha : 0 < 2 * βA * t * normSq wA := by positivity
    have hb : 0 < 2 * βB * t * normSq wB := by positivity
    have hneg : -2 * βA * t * normSq wA < 0 := by linarith only [ha]
    have hpos : 0 < -2 * (-βB) * t * normSq wB := by linarith only [hb]
    exact (hneg.trans hpos).ne

end D5.S3.Geometry.AngularReadouts.AffineDetectorKnownGain
