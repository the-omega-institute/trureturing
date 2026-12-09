/- GID: D5/S3/Geometry/Polygons/Roldan/Noncongruence
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: none
   digest: Side-length invariants certify noncongruence of the chord witnesses. -/

import D5.S3.Geometry.Polygons.Roldan.Lattice
import Mathlib.Data.Set.Card

/-! Side-length invariants certify noncongruence of the chord witnesses. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Geometry.Polygons.Roldan.Noncongruence

open _root_.D5.S3.Geometry.Polygons.Roldan.Lattice
open _root_.D5.S3.Geometry.Polygons.Roldan.Defect
open Set

private def distSq (p q : Plane) : ℝ := normSq (p - q)

private def affine (a b c : ℝ) (p : Plane) : ℝ := a * p.1 + b * p.2 + c

/-- The intersection with a supporting line, given by its equation in axial coordinates. -/
private def CutFace (s : Set Plane) (a b c : ℝ) : Set Plane :=
  {p ∈ s | affine a b c p = 0}

/-- A supporting line written as the bisector of two distinct points. -/
private def Exposed (s face : Set Plane) : Prop :=
  ∃ u v : Plane, u ≠ v ∧ (∀ p ∈ s, distSq p u ≤ distSq p v) ∧
    face = {p ∈ s | distSq p u = distSq p v}

private theorem exposed_iff (s face : Set Plane) : Exposed s face ↔
    ∃ a b c : ℝ, (a ≠ 0 ∨ b ≠ 0) ∧ (∀ p ∈ s, affine a b c p ≤ 0) ∧
      face = CutFace s a b c := by
  constructor
  · rintro ⟨u, v, huv, hle, rfl⟩
    let a := 2*(v.1-u.1)+(v.2-u.2)
    let b := (v.1-u.1)+2*(v.2-u.2)
    let c := normSq u - normSq v
    have he (p : Plane) : distSq p u - distSq p v = affine a b c p := by
      simp [distSq, normSq, affine, a, b, c]
      ring
    refine ⟨a,b,c,?_,fun p hp => he p ▸ sub_nonpos.mpr (hle p hp),?_⟩
    · by_contra! hab
      apply huv
      apply Prod.ext
      · dsimp [a,b] at hab
        linarith [hab.1,hab.2]
      · dsimp [a,b] at hab
        linarith [hab.1,hab.2]
    · ext p
      simp only [CutFace, mem_ofPred_eq, ← he, sub_eq_zero]
  · rintro ⟨a,b,c,hab,hle,rfl⟩
    obtain ⟨o, ho⟩ : ∃ o : Plane, affine a b c o = 0 := by
      rcases hab with ha | hb
      · refine ⟨(-c/a, 0), ?_⟩
        simp [affine]
        field_simp
        ring
      · refine ⟨(0, -c/b), ?_⟩
        simp [affine]
        field_simp
        ring
    let dx := (2*a-b)/6
    let dy := (2*b-a)/6
    let u : Plane := (o.1-dx, o.2-dy)
    let v : Plane := (o.1+dx, o.2+dy)
    have he (p : Plane) : distSq p u - distSq p v = affine a b c p := by
      simp [distSq, normSq, affine, u, v, dx, dy]
      dsimp [affine] at ho
      linear_combination -ho
    refine ⟨u,v,?_,fun p hp => sub_nonpos.mp (he p ▸ hle p hp),?_⟩
    · intro huv
      have hx := congrArg Prod.fst huv
      have hy := congrArg Prod.snd huv
      dsimp [u,v,dx,dy] at hx hy
      rcases hab with ha | hb
      · exact ha (by linarith)
      · exact hb (by linarith)
    · ext p
      simp only [CutFace, mem_ofPred_eq, ← he, sub_eq_zero]

/-- The side statistic counts distinct supporting faces of positive squared length. -/
private def sideFaces (s : Set Plane) (test : ℝ → Prop) : Set (Set Plane) :=
  {face | Exposed s face ∧ ∃ d > 0, MaxSpan face d ∧ test d}

private noncomputable def sideCount (s : Set Plane) (test : ℝ → Prop) : ℕ :=
  (sideFaces s test).ncard

private theorem sideCount_congruent {s t : Set Plane} (h : Congruent s t) (test : ℝ → Prop) :
    sideCount s test = sideCount t test := by
  obtain ⟨f, himg, hd⟩ := h
  have mem_image (z : Plane) (S : Set Plane) : f z ∈ f '' S ↔ z ∈ S :=
    f.injective.mem_set_image
  have exposed_image (S face : Set Plane) (hface : Exposed S face) :
      Exposed (f '' S) (f '' face) := by
    obtain ⟨a,b,hab,hle,rfl⟩ := hface
    refine ⟨f a, f b, f.injective.ne hab, ?_, ?_⟩
    · rintro _ ⟨p,hp,rfl⟩
      simpa only [distSq, hd] using hle p hp
    · ext z
      obtain ⟨p,rfl⟩ := f.surjective z
      simp only [mem_image, mem_ofPred_eq, distSq, hd]
  have span_image (face : Set Plane) (d : ℝ) (hs : MaxSpan face d) :
      MaxSpan (f '' face) d := by
    obtain ⟨hu,p,hp,q,hq,he⟩ := hs
    refine ⟨?_,f p,mem_image p face |>.mpr hp,f q,mem_image q face |>.mpr hq,by rwa [hd]⟩
    rintro _ ⟨p,hp,rfl⟩ _ ⟨q,hq,rfl⟩
    rw [hd]
    exact hu p hp q hq
  have image_iff (face : Set Plane) : f '' face ∈ sideFaces (f '' s) test ↔
      face ∈ sideFaces s test := by
    constructor
    · rintro ⟨⟨a,b,hab,hle,hface⟩,d,hdpos,hs,ht⟩
      obtain ⟨u,rfl⟩ := f.surjective a
      obtain ⟨v,rfl⟩ := f.surjective b
      refine ⟨⟨u,v,fun he => hab (congrArg f he),?_,?_⟩,d,hdpos,?_,ht⟩
      · intro p hp
        simpa only [distSq, hd] using hle (f p) ((mem_image p s).mpr hp)
      · ext p
        have he := Set.ext_iff.mp hface (f p)
        simpa only [mem_image, mem_ofPred_eq, distSq, hd] using he
      · obtain ⟨hu,_,⟨p,hp,rfl⟩,_,⟨q,hq,rfl⟩,he⟩ := hs
        refine ⟨?_,p,hp,q,hq,by rwa [hd] at he⟩
        intro r hr z hz
        simpa only [hd] using hu (f r) ((mem_image r face).mpr hr)
          (f z) ((mem_image z face).mpr hz)
    · rintro ⟨he,d,hpos,hs,ht⟩
      exact ⟨exposed_image s face he,d,hpos,span_image face d hs,ht⟩
  have heq : (fun face : Set Plane => f '' face) '' sideFaces s test =
      sideFaces (f '' s) test := by
    ext face
    constructor
    · rintro ⟨F,hF,rfl⟩
      exact (image_iff F).mpr hF
    · intro h
      have he : f '' (f ⁻¹' face) = face :=
        Set.image_preimage_eq face f.surjective
      exact ⟨f ⁻¹' face, (image_iff _).mp (he.symm ▸ h), he⟩
  unfold sideCount
  rw [← himg, ← heq, Set.ncard_image_of_injective _ (Set.image_injective.mpr f.injective)]

private theorem affine_eq_zero_iff {a b c A B C : ℝ} {p q : Plane}
    (hab : a ≠ 0 ∨ b ≠ 0) (hAB : A ≠ 0 ∨ B ≠ 0) (hpq : p ≠ q)
    (hp : affine a b c p = 0) (hq : affine a b c q = 0)
    (hP : affine A B C p = 0) (hQ : affine A B C q = 0) (z : Plane) :
    affine a b c z = 0 ↔ affine A B C z = 0 := by
  by_cases hx : p.1 = q.1
  · have hy : q.2 - p.2 ≠ 0 := sub_ne_zero.mpr
      (fun he => hpq (Prod.ext hx he.symm))
    dsimp [affine] at hp hq hP hQ ⊢
    have hb : b = 0 := (mul_eq_zero.mp (show b*(q.2-p.2)=0 by
      linear_combination hq - hp + a*hx)).resolve_right hy
    have hB : B = 0 := (mul_eq_zero.mp (show B*(q.2-p.2)=0 by
      linear_combination hQ - hP + A*hx)).resolve_right hy
    subst b
    subst B
    simp only [ne_eq, not_true_eq_false, or_false] at hab hAB
    have h₁ : a*z.1 + 0*z.2 + c = a*(z.1-p.1) := by linear_combination hp
    have h₂ : A*z.1 + 0*z.2 + C = A*(z.1-p.1) := by linear_combination hP
    rw [h₁,h₂,mul_eq_zero_iff_left hab,mul_eq_zero_iff_left hAB]
  · have hx' : q.1 - p.1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hx)
    have det (d e g : ℝ) (h₁ : affine d e g p = 0) (h₂ : affine d e g q = 0) :
        affine d e g z * (q.1-p.1) =
          e*((z.2-p.2)*(q.1-p.1)-(z.1-p.1)*(q.2-p.2)) := by
      simp only [affine] at *
      linear_combination (q.1-p.1)*h₁ + (z.1-p.1)*(h₂-h₁)
    have hb (d e g : ℝ) (hne : d ≠ 0 ∨ e ≠ 0)
        (h₁ : affine d e g p = 0) (h₂ : affine d e g q = 0) : e ≠ 0 := by
      intro he
      subst e
      have hd : d*(q.1-p.1)=0 := by
        simp only [affine] at h₁ h₂
        linear_combination h₂-h₁
      exact (hne.resolve_right (not_not_intro rfl)) ((mul_eq_zero.mp hd).resolve_right hx')
    have eq_det (d e g : ℝ) (hne : d ≠ 0 ∨ e ≠ 0)
        (h₁ : affine d e g p = 0) (h₂ : affine d e g q = 0) :
        affine d e g z = 0 ↔ (z.2-p.2)*(q.1-p.1)-(z.1-p.1)*(q.2-p.2) = 0 := by
      have he := hb d e g hne h₁ h₂
      have hz := det d e g h₁ h₂
      rw [← mul_eq_zero_iff_right hx', hz, mul_eq_zero_iff_left he]
    exact (eq_det a b c hab hp hq).trans (eq_det A B C hAB hP hQ).symm

private theorem positive_at_strict {b : Bounds} {a d c : ℝ} (had : a ≠ 0 ∨ d ≠ 0)
    {p : Plane} (hp : p ∈ b.strict) (he : affine a d c p = 0) :
    ∃ q ∈ b.region, 0 < affine a d c q := by
  let v : Plane := (a,d)
  let move : ℝ → Plane := fun t => p + t • v
  have hcont : Continuous move := continuous_const.add (continuous_id.smul continuous_const)
  have hzero : (0 : ℝ) ∈ move ⁻¹' b.strict := by simpa [move] using hp
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp (b.strict_open.preimage hcont) 0 hzero
  let t := ε / 2
  have ht : 0 < t := by dsimp [t]; linarith
  let q := move t
  have hq : t ∈ Metric.ball (0 : ℝ) ε := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht]
    dsimp [t]
    linarith
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := hball hq
  refine ⟨q,⟨⟨h₁.le,h₂.le⟩,⟨h₃.le,h₄.le⟩,h₅.le,h₆.le⟩,?_⟩
  have hval : affine a d c q = t*(a^2+d^2) := by
    simp [affine, q, move, v, smul_eq_mul]
    dsimp [affine] at he
    linear_combination he
  have hpos : 0 < a^2+d^2 := by
    rcases had with ha | hd
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero ha) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hd)
  rw [hval]
  exact mul_pos ht hpos

private inductive Axis
  | x | y | sum
  deriving DecidableEq

private abbrev FaceId := Axis × Bool

private def Axis.eval (i : Axis) (p : Plane) : ℝ :=
  match i with
  | .x => p.1
  | .y => p.2
  | .sum => p.1+p.2

private def lo (b : Bounds) : Axis → ℤ
  | .x => b.xlo
  | .y => b.ylo
  | .sum => b.slo

private def hi (b : Bounds) : Axis → ℤ
  | .x => b.xhi
  | .y => b.yhi
  | .sum => b.shi

private def level (b : Bounds) (i : FaceId) : ℤ :=
  if i.2 then hi b i.1 else lo b i.1

private def faceAt (b : Bounds) (i : FaceId) : Set Plane :=
  {p ∈ b.region | i.1.eval p = level b i}

private theorem mem_region_iff (b : Bounds) (p : Plane) :
    p ∈ b.region ↔ ∀ i : Axis, (lo b i : ℝ) ≤ i.eval p ∧ i.eval p ≤ hi b i := by
  constructor
  · intro hp i
    cases i
    · exact hp.1
    · exact hp.2.1
    · exact hp.2.2
  · intro h
    exact ⟨h .x, h .y, h .sum⟩

private theorem mem_strict_iff (b : Bounds) (p : Plane) :
    p ∈ b.strict ↔ ∀ i : Axis, (lo b i : ℝ) < i.eval p ∧ i.eval p < hi b i := by
  constructor
  · rintro ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ i
    cases i
    · exact ⟨h₁,h₂⟩
    · exact ⟨h₃,h₄⟩
    · exact ⟨h₅,h₆⟩
  · intro h
    exact ⟨(h .x).1,(h .x).2,(h .y).1,(h .y).2,(h .sum).1,(h .sum).2⟩

private theorem axis_affine (i : Axis) (k : ℝ) :
    ∃ a d c : ℝ, (a ≠ 0 ∨ d ≠ 0) ∧ ∀ p, affine a d c p = i.eval p - k := by
  cases i
  · exact ⟨1,0,-k,by norm_num,fun p => by simp [affine,Axis.eval,sub_eq_add_neg]⟩
  · exact ⟨0,1,-k,by norm_num,fun p => by simp [affine,Axis.eval,sub_eq_add_neg]⟩
  · exact ⟨1,1,-k,by norm_num,fun p => by simp [affine,Axis.eval,sub_eq_add_neg]⟩

private theorem faceAt_exposed (b : Bounds) (i : FaceId) :
    Exposed b.region (faceAt b i) := by
  obtain ⟨a,d,c,had,h⟩ := axis_affine i.1 (level b i)
  rw [exposed_iff]
  rcases i with ⟨axis, _ | _⟩
  · have hneg (p : Plane) : affine (-a) (-d) (-c) p = -(affine a d c p) := by
      unfold affine
      ring
    refine ⟨-a,-d,-c,by simpa using had,?_,?_⟩
    · intro p hp
      rw [hneg, h]
      have hp' := ((mem_region_iff b p).mp hp axis).1
      change -(axis.eval p - (lo b axis : ℝ)) ≤ 0
      linarith
    · ext p
      simp only [faceAt, CutFace, mem_ofPred_eq, hneg, h, neg_eq_zero, sub_eq_zero]
  · refine ⟨a,d,c,had,?_,?_⟩
    · intro p hp
      rw [h]
      exact sub_nonpos.mpr (((mem_region_iff b p).mp hp axis).2)
    · ext p
      simp only [faceAt, CutFace, mem_ofPred_eq, h, sub_eq_zero]

private noncomputable def average (p q : Plane) : Plane := ((p.1+q.1)/2,(p.2+q.2)/2)

private theorem exposed_eq_faceAt {b : Bounds} {face : Set Plane} (h : Exposed b.region face)
    (hface : face.Nontrivial) : ∃ i : FaceId, face = faceAt b i := by
  obtain ⟨a,d,c,had,hle,rfl⟩ := (exposed_iff _ _).mp h
  obtain ⟨p,⟨hp,hp'⟩,q,⟨hq,hq'⟩,hpq⟩ := hface
  have havg : affine a d c (average p q) = 0 := by
    simp only [affine, average] at hp' hq' ⊢
    linear_combination (hp'+hq')/2
  have hnstrict : average p q ∉ b.strict := by
    intro hs
    obtain ⟨z,hz,hpos⟩ := positive_at_strict had hs havg
    exact (not_lt_of_ge (hle z hz)) hpos
  have eval_avg (i : Axis) :
      i.eval (average p q) = (i.eval p + i.eval q) / 2 := by
    cases i <;> simp [Axis.eval, average]; ring
  rw [mem_strict_iff] at hnstrict
  push Not at hnstrict
  obtain ⟨i,hi'⟩ := hnstrict
  have hpbd := (mem_region_iff b p).mp hp i
  have hqbd := (mem_region_iff b q).mp hq i
  rw [eval_avg] at hi'
  obtain ⟨j,hpj,hqj⟩ :
      ∃ j : FaceId, j.1.eval p = level b j ∧ j.1.eval q = level b j := by
    by_cases hlow : (i.eval p + i.eval q) / 2 ≤ lo b i
    · exact ⟨(i,false),by change i.eval p = lo b i; linarith [hpbd.1,hqbd.1],
        by change i.eval q = lo b i; linarith [hpbd.1,hqbd.1]⟩
    · have hu := hi' (lt_of_not_ge hlow)
      exact ⟨(i,true),by change i.eval p = hi b i; linarith [hpbd.2,hqbd.2],
        by change i.eval q = hi b i; linarith [hpbd.2,hqbd.2]⟩
  obtain ⟨A,D,C,hAD,he⟩ := axis_affine j.1 (level b j)
  refine ⟨j, ?_⟩
  ext z
  have hP : affine A D C p = 0 := by rw [he, hpj, sub_self]
  have hQ : affine A D C q = 0 := by rw [he, hqj, sub_self]
  simpa only [CutFace, faceAt, mem_ofPred_eq, he, sub_eq_zero] using
    and_congr_right (fun _ : z ∈ b.region => affine_eq_zero_iff had hAD hpq hp' hq' hP hQ z)

private theorem faceAt_inj {b : Bounds} (hb : b.strict.Nonempty)
    {i j : FaceId} (hi' : (faceAt b i).Nontrivial) (he : faceAt b i = faceAt b j) :
    i = j := by
  obtain ⟨p,hp',q,hq',hpq⟩ := hi'
  have hp := hp'.2
  have hq := hq'.2
  have hjp := ((he ▸ hp') : p ∈ faceAt b j).2
  have hjq := ((he ▸ hq') : q ∈ faceAt b j).2
  rcases i with ⟨i,u⟩
  rcases j with ⟨j,v⟩
  have heq : i = j := by
    cases i <;> cases j <;> try rfl
    all_goals
      exfalso
      apply hpq
      simp only [Axis.eval] at hp hq hjp hjq
      exact Prod.ext (by linarith) (by linarith)
  subst j
  obtain ⟨z,hz⟩ := hb
  have hlt : (lo b i : ℝ) < hi b i := lt_trans
    ((mem_strict_iff b z).mp hz i).1 ((mem_strict_iff b z).mp hz i).2
  cases u <;> cases v <;> try rfl
  all_goals
    simp only [level, Bool.false_eq_true, ↓reduceIte] at hp hjp
    linarith

private def Axis.param (i : Axis) (k t : ℝ) : Plane :=
  match i with
  | .x => (k,t)
  | .y => (t,k)
  | .sum => (t,k-t)

private def faceLo (b : Bounds) (i : FaceId) : ℤ :=
  let k := level b i
  match i.1 with
  | .x => max b.ylo (b.slo-k)
  | .y => max b.xlo (b.slo-k)
  | .sum => max b.xlo (k-b.yhi)

private def faceHi (b : Bounds) (i : FaceId) : ℤ :=
  let k := level b i
  match i.1 with
  | .x => min b.yhi (b.shi-k)
  | .y => min b.xhi (b.shi-k)
  | .sum => min b.xhi (k-b.ylo)

private def width (b : Bounds) (i : FaceId) : ℤ := faceHi b i - faceLo b i

private theorem faceAt_image {b : Bounds} (hb : b.strict.Nonempty) (i : FaceId) :
    faceAt b i = i.1.param (level b i) '' Icc (faceLo b i : ℝ) (faceHi b i) := by
  obtain ⟨z,hz⟩ := hb
  have hlt : (lo b i.1 : ℝ) < hi b i.1 := lt_trans
    ((mem_strict_iff b z).mp hz i.1).1 ((mem_strict_iff b z).mp hz i.1).2
  have hlevel : (lo b i.1 : ℝ) ≤ level b i ∧ (level b i : ℝ) ≤ hi b i.1 := by
    rcases i with ⟨i,_|_⟩
    · exact ⟨le_rfl,hlt.le⟩
    · exact ⟨hlt.le,le_rfl⟩
  let k : ℝ := level b i
  change faceAt b i = i.1.param k '' Icc (faceLo b i : ℝ) (faceHi b i)
  rcases i with ⟨i,u⟩
  cases i
  all_goals
    ext p
    rcases p with ⟨x,y⟩
    simp only [faceAt, mem_ofPred_eq, Bounds.region, between, Axis.eval, Axis.param,
      faceLo, faceHi, Int.cast_max, Int.cast_min, Int.cast_sub, mem_image, mem_Icc,
      Prod.mk.injEq, lo, hi] at hlevel ⊢
  · change ((_ ∧ _) ∧ (_ ∧ _) ∧ (_ ∧ _)) ∧ x = k ↔ _
    simp only [max_le_iff, le_min_iff]
    constructor
    · rintro ⟨⟨_,⟨a,b'⟩,c,d⟩,rfl⟩
      exact ⟨y,⟨⟨a,by linarith⟩,b',by linarith⟩,rfl,rfl⟩
    · rintro ⟨t,⟨⟨a,b'⟩,c,d⟩,rfl,rfl⟩
      exact ⟨⟨hlevel,⟨a,c⟩,by linarith,by linarith⟩,rfl⟩
  · change ((_ ∧ _) ∧ (_ ∧ _) ∧ (_ ∧ _)) ∧ y = k ↔ _
    simp only [max_le_iff, le_min_iff]
    constructor
    · rintro ⟨⟨⟨a,b'⟩,_,c,d⟩,rfl⟩
      exact ⟨x,⟨⟨a,by linarith⟩,b',by linarith⟩,rfl,rfl⟩
    · rintro ⟨t,⟨⟨a,b'⟩,c,d⟩,rfl,rfl⟩
      exact ⟨⟨⟨a,c⟩,hlevel,by linarith,by linarith⟩,rfl⟩
  · change ((_ ∧ _) ∧ (_ ∧ _) ∧ (_ ∧ _)) ∧ x+y = k ↔ _
    simp only [max_le_iff, le_min_iff]
    constructor
    · rintro ⟨⟨⟨a,b'⟩,⟨c,d⟩,_⟩,he⟩
      exact ⟨x,⟨⟨a,by linarith⟩,b',by linarith⟩,rfl,by linarith⟩
    · rintro ⟨t,⟨⟨a,b'⟩,c,d⟩,rfl,rfl⟩
      exact ⟨⟨⟨a,c⟩,⟨by linarith,by linarith⟩,by linarith [hlevel.1],
        by linarith [hlevel.2]⟩,by ring⟩

private theorem faceAt_stat {b : Bounds} (hb : b.strict.Nonempty) (i : FaceId)
    (test : ℝ → Prop) : faceAt b i ∈ sideFaces b.region test ↔
      0 < width b i ∧ test ((width b i : ℝ)^2) := by
  have hsq (u v : ℝ) :
      normSq (i.1.param (level b i) u - i.1.param (level b i) v) = (u-v)^2 := by
    rcases i with ⟨i,j⟩
    cases i <;> simp [Axis.param,normSq]; ring
  let l : ℝ := faceLo b i
  let r : ℝ := faceHi b i
  have hw : (width b i : ℝ) = r-l := Int.cast_sub _ _
  have hspan (hlr : l ≤ r) : MaxSpan (faceAt b i) ((width b i : ℝ)^2) := by
    rw [faceAt_image hb i,hw]
    constructor
    · rintro _ ⟨u,⟨hu,hU⟩,rfl⟩ _ ⟨v,⟨hv,hV⟩,rfl⟩
      rw [hsq]
      exact (sq_le_sq).mpr (by
        rw [abs_of_nonneg (sub_nonneg.mpr hlr), abs_le]
        exact ⟨by linarith,by linarith⟩)
    · refine ⟨i.1.param (level b i) r,⟨r,⟨hlr,le_rfl⟩,rfl⟩,
        i.1.param (level b i) l,⟨l,⟨le_rfl,hlr⟩,rfl⟩,hsq r l⟩
  constructor
  · rintro ⟨_,d,hd,hs,ht⟩
    have hlr : l < r := by
      obtain ⟨p,hp,q,hq,he⟩ := hs.2
      rw [faceAt_image hb i] at hp hq
      obtain ⟨u,⟨hu,hU⟩,rfl⟩ := hp
      obtain ⟨v,⟨hv,hV⟩,rfl⟩ := hq
      rw [hsq] at he
      by_contra! hlr
      have : u=v := by linarith
      simp [this] at he
      linarith
    have he := hs.eq_of_congruent (hspan hlr.le) ⟨Equiv.refl _,by simp,by simp⟩
    exact ⟨by exact_mod_cast (show (0:ℝ) < (width b i : ℝ) by rw [hw]; linarith),
      he ▸ ht⟩
  · rintro ⟨hpos,ht⟩
    have hpos' : (0:ℝ) < (width b i : ℝ) := by exact_mod_cast hpos
    exact ⟨faceAt_exposed b i,_,by positivity,hspan (by linarith),ht⟩

private theorem sideCount_of_catalogue {b : Bounds} (hb : b.strict.Nonempty)
    (ids : List FaceId) (hn : ids.Nodup)
    (hids : ∀ i, i ∈ ids ↔ 0 < width b i)
    (test : ℝ → Prop) [DecidablePred test] :
    sideCount b.region test =
      (ids.map fun i => ((width b i : ℝ)^2)).countP test := by
  let pred : FaceId → Prop := fun i => test ((width b i : ℝ)^2)
  let fs := ids.toFinset.filter pred
  have he : faceAt b '' (fs : Set FaceId) = sideFaces b.region test := by
    ext face
    constructor
    · rintro ⟨i,hi',rfl⟩
      simp only [fs, Finset.mem_coe, Finset.mem_filter, List.mem_toFinset, hids] at hi'
      exact (faceAt_stat hb i test).mpr hi'
    · rintro ⟨hx,d,hd,hs,ht⟩
      obtain ⟨p,hp,q,hq,hpq⟩ := hs.2
      have hne : p ≠ q := by
        rintro rfl
        simp [normSq] at hpq
        linarith
      obtain ⟨i,rfl⟩ := exposed_eq_faceAt hx ⟨p,hp,q,hq,hne⟩
      have hi' := (faceAt_stat hb i test).mp ⟨hx,d,hd,hs,ht⟩
      exact ⟨i,by simpa only [fs, Finset.mem_coe, Finset.mem_filter, List.mem_toFinset, hids]
        using hi',rfl⟩
  have hinj : Set.InjOn (faceAt b) (fs : Set FaceId) := by
    intro i hi' j _ hh
    apply faceAt_inj hb ?_ hh
    obtain ⟨hp,ht⟩ : 0 < width b i ∧ test ((width b i : ℝ)^2) := by
      simpa only [fs, Finset.mem_coe, Finset.mem_filter, List.mem_toFinset, hids] using hi'
    obtain ⟨_,d,hd,hs,_⟩ := (faceAt_stat hb i test).mpr ⟨hp,ht⟩
    obtain ⟨p,hp,q,hq,he⟩ := hs.2
    refine ⟨p,hp,q,hq,?_⟩
    rintro rfl
    simp [normSq] at he
    linarith
  unfold sideCount
  rw [← he, hinj.ncard_image, Set.ncard_coe_finset, List.countP_map]
  exact hn.card_eq_countP

private theorem region_of_whole (b : Bounds) (c : Cell) (h : b.whole c) :
    realization b.cells = b.region :=
  b.realization_cells ⟨c.center,(b.whole_iff_center c).mp h⟩

private theorem top_whole {n m : ℤ} (hm : 0 < m) (hmn : m < n) :
    (top n m).whole ⟨0,n-m,false⟩ := by
  simp [top,hex,Bounds.whole,Cell.bit]
  omega

private theorem right_whole {n m w : ℤ} (hmn : m < n) (hw : 0 ≤ w) (hwm : w < m) :
    (right n m w).whole ⟨w,0,false⟩ := by
  simp [right,hex,Bounds.whole,Cell.bit]
  omega

private theorem left_whole {n m w : ℤ} (hmn : m < n) (hw : 0 ≤ w) (hwm : w < m) :
    (left n m w).whole ⟨-1,0,false⟩ := by
  simp [left,hex,Bounds.whole,Cell.bit]
  omega

private abbrev xLo : FaceId := (.x,false)
private abbrev xHi : FaceId := (.x,true)
private abbrev yLo : FaceId := (.y,false)
private abbrev yHi : FaceId := (.y,true)
private abbrev sumLo : FaceId := (.sum,false)
private abbrev sumHi : FaceId := (.sum,true)

private def topOrder : List FaceId := [sumHi,yHi,xLo,yLo]
private def rightOrder : List FaceId := [yLo,xHi,sumHi,yHi,xLo]
private def leftZeroOrder : List FaceId := [yHi,xLo,sumLo,xHi]
private def leftPositiveOrder : List FaceId := [yHi,xLo,sumLo,yLo,xHi]

private theorem sideCount_of_signature {b : Bounds} {c : Cell} (h : b.whole c)
    (ids : List FaceId) (hn : ids.Nodup) (hids : ∀ i, i ∈ ids ↔ 0 < width b i)
    (ps : List Point)
    (hsig : ids.map (fun i => (width b i)^2) = squaredSides ps)
    (test : ℝ → Prop) [DecidablePred test] :
    sideCount (realization b.cells) test = ((squaredSides ps).map (Int.cast : ℤ → ℝ)).countP (fun d => decide (test d)) := by
  rw [region_of_whole b c h, sideCount_of_catalogue
    ⟨c.center,(b.whole_iff_center c).mp h⟩ ids hn hids, ← hsig]
  simp [List.map_map,Function.comp_def]

private theorem top_widths {n m : ℤ} (hm : 0 < m) (hmn : m < n) :
    (∀ i, i ∈ topOrder ↔ 0 < width (top n m) i) ∧
      topOrder.map (fun i => (width (top n m) i)^2) =
        squaredSides (topTrapezoid n m) := by
  have hxlo : width (top n m) xLo = m := by
    simp [width, faceLo, faceHi, level, lo, top, hex]
    omega
  have hxhi : width (top n m) xHi ≤ 0 := by
    simp [width, faceLo, faceHi, level, hi, top, hex]
    omega
  have hylo : width (top n m) yLo = n+m := by
    simp [width, faceLo, faceHi, level, lo, top, hex]
    omega
  have hyhi : width (top n m) yHi = n := by
    simp [width, faceLo, faceHi, level, hi, top, hex]
    omega
  have hslo : width (top n m) sumLo ≤ 0 := by
    simp [width, faceLo, faceHi, level, lo, top, hex]
    omega
  have hshi : width (top n m) sumHi = m := by
    simp [width, faceLo, faceHi, level, hi, top, hex]
    omega
  constructor
  · rintro ⟨i,u⟩
    cases i <;> cases u <;> simp [topOrder,hxlo,hxhi,hylo,hyhi,hslo,hshi] <;> omega
  · simp [topOrder,top_sides,hxlo,hylo,hyhi,hshi]

private theorem right_widths {n m w : ℤ} (hmn : m < n) (hw : 0 ≤ w) (hwm : w < m) :
    (∀ i, i ∈ rightOrder ↔ 0 < width (right n m w) i) ∧
      rightOrder.map (fun i => (width (right n m w) i)^2) =
        squaredSides (rightAtNonnegative n m w) := by
  have hxlo : width (right n m w) xLo = 2*n-m := by
    simp [width, faceLo, faceHi, level, lo, right, hex]
    omega
  have hxhi : width (right n m w) xHi = n := by
    simp [width, faceLo, faceHi, level, hi, right, hex]
    omega
  have hylo : width (right n m w) yLo = n-w := by
    simp [width, faceLo, faceHi, level, lo, right, hex]
    omega
  have hyhi : width (right n m w) yHi = m-w := by
    simp [width, faceLo, faceHi, level, hi, right, hex]
    omega
  have hslo : width (right n m w) sumLo ≤ 0 := by
    simp [width, faceLo, faceHi, level, lo, right, hex]
    omega
  have hshi : width (right n m w) sumHi = n-m := by
    simp [width, faceLo, faceHi, level, hi, right, hex]
    omega
  constructor
  · rintro ⟨i,u⟩
    cases i <;> cases u <;> simp [rightOrder,hxlo,hxhi,hylo,hyhi,hslo,hshi] <;> omega
  · simp [rightOrder,right_nonnegative_sides,hxlo,hxhi,hylo,hyhi,hshi]

private theorem left_widths {n m w : ℤ} (hmn : m < n) (hw : 0 ≤ w) (hwm : w < m) :
    width (left n m w) xLo = n-m ∧
    width (left n m w) xHi = 2*n-m ∧
    width (left n m w) yLo = w ∧
    width (left n m w) yHi = n+w ∧
    width (left n m w) sumLo = n ∧
    width (left n m w) sumHi ≤ 0 := by
  simp [width,faceLo,faceHi,level,lo,hi,left,hex]
  repeat' constructor <;> omega

private theorem left_zero_widths {n m : ℤ} (hm : 0 < m) (hmn : m < n) :
    (∀ i, i ∈ leftZeroOrder ↔ 0 < width (left n m 0) i) ∧
      leftZeroOrder.map (fun i => (width (left n m 0) i)^2) =
        squaredSides (leftAtZero n m) := by
  obtain ⟨hxlo,hxhi,hylo,hyhi,hslo,hshi⟩ := left_widths hmn (le_refl 0) hm
  constructor
  · rintro ⟨i,u⟩
    cases i <;> cases u <;> simp [leftZeroOrder,hxlo,hxhi,hylo,hyhi,hslo,hshi] <;> omega
  · simp [leftZeroOrder,left_zero_sides,hxlo,hxhi,hyhi,hslo]

private theorem left_positive_widths {n m w : ℤ} (hmn : m < n)
    (hw : 0 < w) (hwm : w < m) :
    (∀ i, i ∈ leftPositiveOrder ↔ 0 < width (left n m w) i) ∧
      leftPositiveOrder.map (fun i => (width (left n m w) i)^2) =
        squaredSides (leftAtPositive n m w) := by
  obtain ⟨hxlo,hxhi,hylo,hyhi,hslo,hshi⟩ := left_widths hmn hw.le hwm
  constructor
  · rintro ⟨i,u⟩
    cases i <;> cases u <;> simp [leftPositiveOrder,hxlo,hxhi,hylo,hyhi,hslo,hshi] <;> omega
  · simp [leftPositiveOrder,left_positive_sides,hxlo,hxhi,hylo,hyhi,hslo]

/-- Counts obtained from the cyclic edge lengths of the three realized T-cut pieces. -/
private theorem tCut_side_signatures {n m w : ℤ} (hm : 0 < m) (hmn : m < n)
    (hw : 0 ≤ w) (hwm : w < m) (test : ℝ → Prop) [DecidablePred test] :
    let count (vs : List Point) :=
      ((squaredSides vs).map (Int.cast : ℤ → ℝ)).countP (fun d => decide (test d))
    let p := tCut n m w
    sideCount (realization p.first) test = count (topTrapezoid n m) ∧
    sideCount (realization p.second) test = count (rightAtNonnegative n m w) ∧
    sideCount (realization p.third) test =
      count (if w = 0 then leftAtZero n m else leftAtPositive n m w) := by
  dsimp only [tCut,pieces]
  obtain ⟨ht,ht'⟩ := top_widths hm hmn
  obtain ⟨hr,hr'⟩ := right_widths hmn hw hwm
  refine ⟨sideCount_of_signature (top_whole hm hmn) topOrder (by decide) ht _ ht' test,
    sideCount_of_signature (right_whole hmn hw hwm) rightOrder (by decide) hr _ hr' test,?_⟩
  by_cases hz : w = 0
  · subst w
    rw [ite_eq_left rfl]
    obtain ⟨hl,hl'⟩ := left_zero_widths hm hmn
    exact sideCount_of_signature (left_whole hmn hw hwm) leftZeroOrder (by decide) hl _ hl' test
  · rw [ite_eq_right hz]
    obtain ⟨hl,hl'⟩ := left_positive_widths hmn (lt_of_le_of_ne hw (Ne.symm hz)) hwm
    exact sideCount_of_signature (left_whole hmn hw hwm) leftPositiveOrder (by decide) hl _ hl' test

private theorem tCut_noncongruent {n m w : ℤ} (hm : 0 < m) (hmn : m < n)
    (hw : 0 ≤ w) (hwm : w < m) : (tCut n m w).Noncongruent := by
  let p := tCut n m w
  have hcount := tCut_side_signatures hm hmn hw hwm (fun _ => True)
  dsimp only at hcount
  obtain ⟨hequal,hlonger⟩ := t_witness_side_invariants hm hmn hw hwm
  change ¬ Congruent (realization p.first) (realization p.second) ∧
    ¬ Congruent (realization p.first) (realization p.third) ∧
    ¬ Congruent (realization p.second) (realization p.third)
  by_cases hz : w = 0
  · subst w
    obtain ⟨ht,hr,hl⟩ : sideCount (realization (tCut n m 0).first) (fun _ => True) = 4 ∧
        sideCount (realization (tCut n m 0).second) (fun _ => True) = 5 ∧
        sideCount (realization (tCut n m 0).third) (fun _ => True) = 4 := by
      simpa [top_sides,right_nonnegative_sides,left_zero_sides] using hcount
    have hlens := tCut_side_signatures hm hmn hw hwm (fun d => d = ((n^2 : ℤ) : ℝ))
    obtain ⟨htn,hln⟩ :
        sideCount (realization (tCut n m 0).first) (fun d => d = ((n^2 : ℤ) : ℝ)) = 1 ∧
        sideCount (realization (tCut n m 0).third) (fun d => d = ((n^2 : ℤ) : ℝ)) = 2 := by
      dsimp only at hlens
      have htest (d : ℤ) :
          decide ((d : ℝ) = ((n^2 : ℤ) : ℝ)) = (d == n^2) := by
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq, Int.cast_inj, beq_iff_eq]
      simp only [List.countP_map, Function.comp_def, htest] at hlens
      exact ⟨hlens.1.trans hequal.1,hlens.2.2.trans hequal.2⟩
    refine ⟨fun h => ?_,fun h => ?_,fun h => ?_⟩
    · have he := sideCount_congruent h (fun _ => True)
      change sideCount (realization (tCut n m 0).first) (fun _ => True) =
        sideCount (realization (tCut n m 0).second) (fun _ => True) at he
      omega
    · have he := sideCount_congruent h (fun d => d = ((n^2 : ℤ) : ℝ))
      change sideCount (realization (tCut n m 0).first) (fun d => d = ((n^2 : ℤ) : ℝ)) =
        sideCount (realization (tCut n m 0).third) (fun d => d = ((n^2 : ℤ) : ℝ)) at he
      omega
    · have he := sideCount_congruent h (fun _ => True)
      change sideCount (realization (tCut n m 0).second) (fun _ => True) =
        sideCount (realization (tCut n m 0).third) (fun _ => True) at he
      omega
  · have hw' : 0 < w := lt_of_le_of_ne hw (Ne.symm hz)
    obtain ⟨ht,hr,hl⟩ : sideCount (realization p.first) (fun _ => True) = 4 ∧
        sideCount (realization p.second) (fun _ => True) = 5 ∧
        sideCount (realization p.third) (fun _ => True) = 5 := by
      simpa [p,hz,top_sides,right_nonnegative_sides,left_positive_sides] using hcount
    have hlens := tCut_side_signatures hm hmn hw hwm (fun d => ((n^2 : ℤ) : ℝ) < d)
    obtain ⟨hrn,hln⟩ :
        sideCount (realization p.second) (fun d => ((n^2 : ℤ) : ℝ) < d) = 1 ∧
        sideCount (realization p.third) (fun d => ((n^2 : ℤ) : ℝ) < d) = 2 := by
      dsimp only at hlens
      simp only [ite_eq_right hz, List.countP_map, Function.comp_def, Int.cast_lt] at hlens
      exact ⟨hlens.2.1.trans (hlonger hw').2,hlens.2.2.trans (hlonger hw').1⟩
    refine ⟨fun h => ?_,fun h => ?_,fun h => ?_⟩
    · have := sideCount_congruent h (fun _ => True)
      omega
    · have := sideCount_congruent h (fun _ => True)
      omega
    · have := sideCount_congruent h (fun d => ((n^2 : ℤ) : ℝ) < d)
      omega

theorem tCut_best_noncongruent {n m : ℤ} (hm : 0 < m) (hmn : m < n) :
    (tCut n m (bestOffset m)).Noncongruent := by
  obtain ⟨hw,hwm,_⟩ := offset_spec hm
  exact tCut_noncongruent hm hmn hw hwm
end D5.S3.Geometry.Polygons.Roldan.Noncongruence
