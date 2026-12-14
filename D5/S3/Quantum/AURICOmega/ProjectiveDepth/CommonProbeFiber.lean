/- GID: D5/S3/Quantum/AURICOmega/ProjectiveDepth/CommonProbeFiber
   generality: I
   mirror-B: none(waiver:evidence-not-specified-by-formal-manifest)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Conjugation matches and the fibers of a quaternion probe. -/

import D5.S3.Quantum.AURICOmega.ProjectiveDepth.EndpointObservation
import Mathlib.GroupTheory.Index

/-!
Omega original.

Two side pairs give one reading exactly when their relative rotors satisfy
the quaternion conjugation equation. The common right labels are those whose
conjugates are left labels in the same 12-element projective group.
-/

open Finset
open scoped Quaternion
open D5.S3.Quantum.AURICOmega.NativeCyclicSpinObstruction (twoSided)
open D5.S3.Quantum.AURICOmega.ProjectiveDepth.UniformSideLaw

noncomputable section

namespace D5.S3.Quantum.AURICOmega.ProjectiveDepth.CommonProbeFiber

/-- Exactly four projective side classes have each residue. -/
theorem residue_population : ∀ d : ZMod 3,
    (univ.filter (fun s : Side => rotationResidue s = d)).card = 4 := by
  decide +kernel

/-- Elements of the right Hurwitz group sent back into the left group by this probe. -/
def commonGroup (probe : ℍ[ℚ]) : Finset Side := univ.filter fun r =>
  ∃ l : Side, sameProjectiveClass (probe * projectiveHurwitz r) (projectiveHurwitz l * probe)

private theorem representative_norm : ∀ s : Side, Quaternion.normSq (projectiveHurwitz s) = 1 := by
  decide +kernel

private theorem star_mul_rep (s : Side) : star (projectiveHurwitz s) * projectiveHurwitz s = 1 := by
  rw [Quaternion.star_mul_self,representative_norm]
  rfl

private theorem mul_star_rep : ∀ s : Side, projectiveHurwitz s * star (projectiveHurwitz s) = 1 := by
  decide +kernel

/-- Equality up to sign is preserved when multiplying on either side. -/
theorem projective_mul_transport {q q' : ℍ[ℚ]} (a b : ℍ[ℚ])
    (h : sameProjectiveClass q q') : sameProjectiveClass (a*q*b) (a*q'*b) := by
  apply decide_eq_true
  rcases of_decide_eq_true h with h | h
  · exact Or.inl (congrArg (fun q => a*q*b) h)
  · exact Or.inr (by rw [h]; simp)

def probeOutput (q : ℍ[ℚ]) (p : Side × Side) : ℍ[ℚ] :=
  twoSided (projectiveHurwitz p.1) (projectiveHurwitz p.2) q

/-- The fiber of one measured probe consists of simultaneous right shifts whose
relative labels satisfy the common-group conjugation equation. -/
theorem probe_fiber_iff (q : ℍ[ℚ]) (p p' : Side × Side) :
    sameProjectiveClass (probeOutput q p) (probeOutput q p') ↔
      sameProjectiveClass
        (q * (star (projectiveHurwitz p.2) * projectiveHurwitz p'.2))
        ((star (projectiveHurwitz p.1) * projectiveHurwitz p'.1) * q) := by
  let a := projectiveHurwitz p.1
  let b := projectiveHurwitz p.2
  let c := projectiveHurwitz p'.1
  let d := projectiveHurwitz p'.2
  have ha : star a * a = 1 := star_mul_rep p.1
  have ha' : a * star a = 1 := mul_star_rep p.1
  have hd : star d * d = 1 := star_mul_rep p'.2
  have hd' : d * star d = 1 := mul_star_rep p'.2
  change sameProjectiveClass (a*q*star b) (c*q*star d) ↔
    sameProjectiveClass (q*(star b*d)) ((star a*c)*q)
  have h₁ : star a * (a*q*star b) * d = q*(star b*d) := by
    calc
      _ = (star a*a)*q*(star b*d) := by simp only [mul_assoc]
      _ = _ := by rw [ha,one_mul]
  have h₂ : star a * (c*q*star d) * d = (star a*c)*q := by
    calc
      _ = (star a*c)*q*(star d*d) := by simp only [mul_assoc]
      _ = _ := by rw [hd,mul_one]
  constructor
  · intro h
    simpa only [h₁,h₂] using projective_mul_transport (star a) d h
  · intro h
    have hh := projective_mul_transport a (star d) h
    rw [← h₁,← h₂] at hh
    have cancel (x : ℍ[ℚ]) : a * (star a * x * d) * star d = x := by
      calc
        _ = (a*star a)*x*(d*star d) := by simp only [mul_assoc]
        _ = _ := by rw [ha',hd',one_mul,mul_one]
    simpa only [cancel] using hh

private theorem sameClass_symm {a b : ℍ[ℚ]} (h : sameProjectiveClass a b) : sameProjectiveClass b a := by
  apply decide_eq_true
  rcases of_decide_eq_true h with h | h
  · exact Or.inl h.symm
  · exact Or.inr (by rw [h,neg_neg])

private theorem sameClass_trans {a b c : ℍ[ℚ]} (h : sameProjectiveClass a b)
    (h' : sameProjectiveClass b c) : sameProjectiveClass a c := by
  apply decide_eq_true
  rcases of_decide_eq_true h with h | h <;> rcases of_decide_eq_true h' with h' | h'
  · exact Or.inl (h.trans h')
  · exact Or.inr (h.trans h')
  · exact Or.inr (by rw [h,h'])
  · exact Or.inl (by rw [h,h',neg_neg])

/-- Product of projective Hurwitz representatives, with the same signed class. -/
def labelProduct (x y : Side) : Side := Classical.choose (all_products_unique (y,x))

private theorem labelProduct_matches (x y : Side) :
    sameProjectiveClass (projectiveHurwitz x * projectiveHurwitz y)
      (projectiveHurwitz (labelProduct x y)) :=
  (Classical.choose_spec (all_products_unique (y,x))).1

theorem labelProduct_residue (x y : Side) :
    rotationResidue (labelProduct x y) = rotationResidue x + rotationResidue y :=
  residue_add (y,x) _ (labelProduct_matches x y)

private theorem sameClass_mul {a b c d : ℍ[ℚ]} (h : sameProjectiveClass a b)
    (h' : sameProjectiveClass c d) : sameProjectiveClass (a*c) (b*d) := by
  apply sameClass_trans (by simpa only [one_mul] using projective_mul_transport 1 c h)
  simpa only [mul_one] using projective_mul_transport b 1 h'

/-- Probe-compatible left and right labels compose in both groups. -/
theorem commonGroup_product {q : ℍ[ℚ]} {r₁ r₂ l₁ l₂ : Side}
    (h₁ : sameProjectiveClass (q * projectiveHurwitz r₁) (projectiveHurwitz l₁ * q))
    (h₂ : sameProjectiveClass (q * projectiveHurwitz r₂) (projectiveHurwitz l₂ * q)) :
    sameProjectiveClass (q * projectiveHurwitz (labelProduct r₁ r₂))
      (projectiveHurwitz (labelProduct l₁ l₂) * q) := by
  have hright := projective_mul_transport q 1 (sameClass_symm (labelProduct_matches r₁ r₂))
  have hleft := projective_mul_transport 1 q (labelProduct_matches l₁ l₂)
  have h₁' := projective_mul_transport 1 (projectiveHurwitz r₂) h₁
  have h₂' := projective_mul_transport (projectiveHurwitz l₁) 1 h₂
  simpa only [one_mul,mul_one,mul_assoc] using sameClass_trans
    (by simpa only [one_mul,mul_one,mul_assoc] using hright)
    (sameClass_trans (by simpa only [one_mul,mul_one,mul_assoc] using h₁')
      (sameClass_trans (by simpa only [one_mul,mul_one,mul_assoc] using h₂')
        (by simpa only [one_mul,mul_one,mul_assoc] using hleft)))

private def identityLabel : Side := .inl 0

private theorem identityLabel_residue : rotationResidue identityLabel = 0 := by decide +kernel

private theorem identityLabel_mem (q : ℍ[ℚ]) : identityLabel ∈ commonGroup q := by
  refine mem_filter.mpr ⟨mem_univ _,identityLabel,?_⟩
  have hi : projectiveHurwitz identityLabel = 1 := rfl
  rw [hi,mul_one,one_mul]
  exact decide_eq_true (Or.inl rfl)

/-- If a probe's common group has at most two elements, every member has zero residue. -/
theorem commonGroup_small_residue {q : ℍ[ℚ]} (h : (commonGroup q).card ≤ 2)
    {r : Side} (hr : r ∈ commonGroup q) : rotationResidue r = 0 := by
  by_contra hn
  obtain ⟨l,hl⟩ := (mem_filter.mp hr).2
  let r₂ := labelProduct r r
  let l₂ := labelProduct l l
  have hr₂ : r₂ ∈ commonGroup q :=
    mem_filter.mpr ⟨mem_univ _, l₂, commonGroup_product hl hl⟩
  have res₂ : rotationResidue r₂ = rotationResidue r + rotationResidue r := labelProduct_residue r r
  have distinct : ∀ z : ZMod 3, z ≠ 0 → z + z ≠ 0 ∧ z + z ≠ z := by decide +kernel
  have h0 : r ≠ identityLabel := fun eq => hn (eq ▸ identityLabel_residue)
  have h1 : r₂ ≠ identityLabel := by
    intro eq
    exact (distinct _ hn).1 (res₂.symm.trans (eq ▸ identityLabel_residue))
  have h2 : r₂ ≠ r := by
    intro eq
    exact (distinct _ hn).2 (res₂.symm.trans (congrArg rotationResidue eq))
  have subset : ({r₂,r,identityLabel} : Finset Side) ⊆ commonGroup q := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact hr₂
    · exact hr
    · exact identityLabel_mem q
  have card_three : ({r₂,r,identityLabel} : Finset Side).card = 3 := by
    simp [Finset.card_insert_of_notMem, h0,h1,h2]
  have inequality := card_le_card subset
  omega

private theorem relative_label_exists (a b : Side) : ∃ j : Side,
    sameProjectiveClass (star (projectiveHurwitz a) * projectiveHurwitz b) (projectiveHurwitz j) := by
  have h : ∀ (p : Side × Side), ∃ j : Side,
      sameProjectiveClass (star (projectiveHurwitz p.1) * projectiveHurwitz p.2) (projectiveHurwitz j) := by
    decide +kernel
  exact h (a,b)

private theorem relative_label_residue : ∀ (p : Side × Side) (j : Side),
    sameProjectiveClass (star (projectiveHurwitz p.1) * projectiveHurwitz p.2) (projectiveHurwitz j) →
    rotationResidue j = rotationResidue p.2 - rotationResidue p.1 := by
  decide +kernel

private theorem square_iff_residue_zero : ∀ j : Side,
    sameProjectiveClass (projectiveHurwitz j * projectiveHurwitz j) 1 ↔ rotationResidue j = 0 := by
  decide +kernel

private theorem matching_axis_residue {q : ℍ[ℚ]} (hq : q ≠ 0) {l r : Side}
    (h : sameProjectiveClass (q * projectiveHurwitz r) (projectiveHurwitz l * q))
    (hr : rotationResidue r = 0) : rotationResidue l = 0 := by
  let u := projectiveHurwitz r
  let v := projectiveHurwitz l
  have hsq : sameProjectiveClass (u*u) 1 := (square_iff_residue_zero r).mpr hr
  have h₁ : sameProjectiveClass (q*(u*u)) (v*q*u) := by
    simpa only [one_mul,mul_assoc] using projective_mul_transport 1 u h
  have h₂ : sameProjectiveClass (v*q*u) ((v*v)*q) := by
    simpa only [mul_one,mul_assoc] using projective_mul_transport v 1 h
  have h₃ : sameProjectiveClass (q*(u*u)) q := by
    simpa only [mul_one] using sameClass_mul (show sameProjectiveClass q q from decide_eq_true (Or.inl rfl)) hsq
  have h₄ : sameProjectiveClass ((v*v)*q) q := sameClass_trans (sameClass_symm (sameClass_trans h₁ h₂)) h₃
  have cancel : sameProjectiveClass (v*v) 1 := by
    simpa only [one_mul, mul_assoc, mul_inv_cancel₀ hq, mul_one] using projective_mul_transport 1 q⁻¹ h₄
  exact (square_iff_residue_zero l).mp cancel

/-- A probe with at most two common conjugates has residue-constant physical output fibers. -/
theorem small_common_probe_fiber_residues {q : ℍ[ℚ]} (hq : q ≠ 0) (hsize : (commonGroup q).card ≤ 2)
    {p p' : Side × Side} (hf : sameProjectiveClass (probeOutput q p) (probeOutput q p')) :
    rotationResidue p.1 = rotationResidue p'.1 ∧ rotationResidue p.2 = rotationResidue p'.2 := by
  obtain ⟨l,hl⟩ := relative_label_exists p.1 p'.1
  obtain ⟨r,hr⟩ := relative_label_exists p.2 p'.2
  have left : sameProjectiveClass ((star (projectiveHurwitz p.1) * projectiveHurwitz p'.1)*q)
      (projectiveHurwitz l*q) := by
    simpa only [one_mul] using projective_mul_transport 1 q hl
  have right : sameProjectiveClass (q*(star (projectiveHurwitz p.2) * projectiveHurwitz p'.2))
      (q*projectiveHurwitz r) := by
    simpa only [mul_one] using projective_mul_transport q 1 hr
  have hf' := (probe_fiber_iff q p p').mp hf
  have matched : sameProjectiveClass (q*projectiveHurwitz r) (projectiveHurwitz l*q) :=
    sameClass_trans (sameClass_symm right) (sameClass_trans hf' left)
  have hzR : rotationResidue r = 0 := commonGroup_small_residue hsize (mem_filter.mpr ⟨mem_univ _,l,matched⟩)
  have hzL : rotationResidue l = 0 := matching_axis_residue hq matched hzR
  exact ⟨(sub_eq_zero.mp ((relative_label_residue (p.1,p'.1) l hl).symm.trans hzL)).symm,
    (sub_eq_zero.mp ((relative_label_residue (p.2,p'.2) r hr).symm.trans hzR)).symm⟩

private def neutral : Side := identityLabel

private theorem neutral_rep : projectiveHurwitz neutral = 1 := rfl

private theorem neutral_zero : rotationResidue neutral = 0 := by decide +kernel

private theorem neutral_match (q : ℍ[ℚ]) :
    sameProjectiveClass (q * projectiveHurwitz neutral) (projectiveHurwitz neutral * q) := by
  rw [neutral_rep,one_mul,mul_one]
  exact decide_eq_true (Or.inl rfl)

private theorem labels_unique : ∀ p : Side × Side,
    sameProjectiveClass (projectiveHurwitz p.1) (projectiveHurwitz p.2) → p.1 = p.2 := by
  decide +kernel

/-- A nonzero probe matches at most one right label to a fixed left label. -/
theorem right_match_unique {q : ℍ[ℚ]} (hq : q ≠ 0) {r r' l : Side}
    (h : sameProjectiveClass (q * projectiveHurwitz r) (projectiveHurwitz l * q))
    (h' : sameProjectiveClass (q * projectiveHurwitz r') (projectiveHurwitz l * q)) : r = r' := by
  apply labels_unique (r,r')
  simpa only [mul_one,← mul_assoc,inv_mul_cancel₀ hq,one_mul] using
    projective_mul_transport q⁻¹ 1 (sameClass_trans h (sameClass_symm h'))

private theorem rep_inverse_exists (a : Side) : ∃ b, sameProjectiveClass (star (projectiveHurwitz a)) (projectiveHurwitz b) := by
  simpa only [neutral_rep,mul_one] using relative_label_exists a neutral

private def labelInverse (a : Side) : Side := Classical.choose (rep_inverse_exists a)

private theorem labelInverse_matches (a : Side) :
    sameProjectiveClass (star (projectiveHurwitz a)) (projectiveHurwitz (labelInverse a)) :=
  Classical.choose_spec (rep_inverse_exists a)

private theorem label_assoc (a b c : Side) :
    labelProduct (labelProduct a b) c = labelProduct a (labelProduct b c) := by
  apply labels_unique (labelProduct (labelProduct a b) c,labelProduct a (labelProduct b c))
  have aa : sameProjectiveClass (projectiveHurwitz a) (projectiveHurwitz a) := decide_eq_true (Or.inl rfl)
  have cc : sameProjectiveClass (projectiveHurwitz c) (projectiveHurwitz c) := decide_eq_true (Or.inl rfl)
  have h₁ := sameClass_mul (labelProduct_matches a b) cc
  have h₂ := sameClass_mul aa (labelProduct_matches b c)
  rw [mul_assoc] at h₁
  exact sameClass_trans (sameClass_symm (labelProduct_matches (labelProduct a b) c))
    (sameClass_trans (sameClass_symm h₁) (sameClass_trans h₂ (labelProduct_matches a (labelProduct b c))))

private theorem label_one_mul (a : Side) : labelProduct neutral a = a := by
  apply labels_unique (labelProduct neutral a,a)
  simpa only [neutral_rep,one_mul] using sameClass_symm (labelProduct_matches neutral a)

private theorem label_mul_one (a : Side) : labelProduct a neutral = a := by
  apply labels_unique (labelProduct a neutral,a)
  simpa only [neutral_rep,mul_one] using sameClass_symm (labelProduct_matches a neutral)

private theorem label_inv_mul (a : Side) : labelProduct (labelInverse a) a = neutral := by
  apply labels_unique (labelProduct (labelInverse a) a,neutral)
  have h := projective_mul_transport 1 (projectiveHurwitz a) (sameClass_symm (labelInverse_matches a))
  simp only [one_mul,star_mul_rep] at h
  rw [neutral_rep]
  exact sameClass_trans (sameClass_symm (labelProduct_matches (labelInverse a) a)) h

local instance : Group Side where
  mul := labelProduct
  one := neutral
  inv := labelInverse
  mul_assoc := label_assoc
  one_mul := label_one_mul
  mul_one := label_mul_one
  inv_mul_cancel := label_inv_mul

private theorem matched_inverse {q : ℍ[ℚ]} {r l : Side}
    (h : sameProjectiveClass (q * projectiveHurwitz r) (projectiveHurwitz l * q)) :
    sameProjectiveClass (q * projectiveHurwitz (labelInverse r)) (projectiveHurwitz (labelInverse l) * q) := by
  have hl := projective_mul_transport 1 q (labelInverse_matches l)
  have hr := projective_mul_transport q 1 (labelInverse_matches r)
  simp only [one_mul] at hl
  simp only [mul_one] at hr
  have hm := projective_mul_transport (star (projectiveHurwitz l)) (star (projectiveHurwitz r)) h
  have a₁ : star (projectiveHurwitz l)*(q*projectiveHurwitz r)*star (projectiveHurwitz r) =
      star (projectiveHurwitz l)*q := by
    simp only [mul_assoc,mul_star_rep,mul_one]
  have a₂ : star (projectiveHurwitz l)*(projectiveHurwitz l*q)*star (projectiveHurwitz r) =
      q*star (projectiveHurwitz r) := by
    rw [← mul_assoc,star_mul_rep,one_mul]
  rw [a₁,a₂] at hm
  exact sameClass_trans (sameClass_symm hr) (sameClass_trans (sameClass_symm hm) hl)

private def commonSubgroup (q : ℍ[ℚ]) : Subgroup Side where
  carrier := (commonGroup q : Set Side)
  one_mem' := mem_filter.mpr ⟨mem_univ _,neutral,neutral_match q⟩
  mul_mem' := by
    intro a b ha hb
    obtain ⟨x,hx⟩ := (mem_filter.mp ha).2
    obtain ⟨y,hy⟩ := (mem_filter.mp hb).2
    exact mem_filter.mpr ⟨mem_univ _, labelProduct x y, commonGroup_product hx hy⟩
  inv_mem' := by
    intro a ha
    obtain ⟨x,hx⟩ := (mem_filter.mp ha).2
    exact mem_filter.mpr ⟨mem_univ _,labelInverse x,matched_inverse hx⟩

/-- The common side group of a probe has order dividing twelve. -/
theorem commonGroup_card_dvd_twelve (q : ℍ[ℚ]) : (commonGroup q).card ∣ 12 := by
  have h := Subgroup.card_subgroup_dvd_card (commonSubgroup q)
  change Nat.card ↑(commonGroup q) ∣ Nat.card Side at h
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card,Fintype.card_coe] at h
  have size : Fintype.card Side = 12 := by decide +kernel
  rw [size] at h
  exact h

private def residueHom : Side →* Multiplicative (ZMod 3) where
  toFun := fun x => Multiplicative.ofAdd (rotationResidue x)
  map_one' := by decide +kernel
  map_mul' x y := labelProduct_residue x y

private theorem groupCard (q : ℍ[ℚ]) : Nat.card (commonSubgroup q) = (commonGroup q).card := by
  change Nat.card ↑(commonGroup q) = _
  rw [Nat.card_eq_fintype_card,Fintype.card_coe]

private theorem conjugate_axis_moves : ∀ g k : Side, rotationResidue g ≠ 0 →
    rotationResidue k = 0 → k ≠ neutral →
    sameProjectiveClass (projectiveHurwitz g * projectiveHurwitz k * star (projectiveHurwitz g))
      (projectiveHurwitz k) = false := by
  decide +kernel

private theorem representative_conjugate_matches (g k : Side) :
    sameProjectiveClass
      (projectiveHurwitz g * projectiveHurwitz k * star (projectiveHurwitz g))
      (projectiveHurwitz (g*k*g⁻¹)) := by
  have h := sameClass_mul (labelProduct_matches g k) (labelInverse_matches g)
  exact sameClass_trans h (labelProduct_matches (labelProduct g k) (labelInverse g))

/-- The common side group cannot have order six. -/
theorem commonGroup_card_ne_six (q : ℍ[ℚ]) : (commonGroup q).card ≠ 6 := by
  intro h6
  let K := commonSubgroup q
  let r : K →* Multiplicative (ZMod 3) := residueHom.comp K.subtype
  have hg : ∃ g ∈ commonGroup q, rotationResidue g ≠ 0 := by
    by_contra h
    push Not at h
    have incl : commonGroup q ⊆ univ.filter (fun x => rotationResidue x = 0) :=
      fun x hx => mem_filter.mpr ⟨mem_univ x,h x hx⟩
    have le := card_le_card incl
    rw [h6,residue_population] at le
    omega
  obtain ⟨a,ha,ha0⟩ := hg
  let g : K := ⟨a,ha⟩
  have rg : rotationResidue (g : Side) ≠ 0 := ha0
  have onto : Function.Surjective r := by
    have exhaust : ∀ z d : ZMod 3, z ≠ 0 → d = 0 ∨ d = z ∨ d = z+z := by decide +kernel
    intro d
    rcases exhaust (rotationResidue (g : Side)) (Multiplicative.toAdd d) rg with h | h | h
    · refine ⟨1,?_⟩
      rw [map_one]
      exact congrArg Multiplicative.ofAdd h.symm
    · exact ⟨g,congrArg Multiplicative.ofAdd h.symm⟩
    · refine ⟨g*g,?_⟩
      rw [map_mul]
      exact congrArg Multiplicative.ofAdd h.symm
  have card3 : Nat.card (Multiplicative (ZMod 3)) = 3 := by rw [Nat.card_eq_fintype_card]; decide
  have card2 : Nat.card r.ker = 2 := by
    have h := Subgroup.card_ker_mul_card_range r
    rw [r.range_eq_top_of_surjective onto,Subgroup.card_top,card3,
      show Nat.card K = 6 from (groupCard q).trans h6] at h
    omega
  haveI : Fintype r.ker := Fintype.ofFinite _
  have hc2 : Fintype.card r.ker = 2 := by simpa only [Nat.card_eq_fintype_card] using card2
  haveI : Nontrivial r.ker := Fintype.one_lt_card_iff_nontrivial.mp (by rw [hc2]; decide)
  obtain ⟨k,hk⟩ := exists_ne (1 : r.ker)
  let v : K := k.1
  let conj : r.ker := ⟨g*v*g⁻¹,by
    have hv : r v = 1 := k.2
    change r (g*v*g⁻¹) = 1
    rw [map_mul,map_mul,map_inv,hv,mul_one,mul_inv_cancel]⟩
  have vc : rotationResidue (v : Side) = 0 := k.2
  have vn : (v : Side) ≠ neutral := by
    intro hz
    apply hk
    exact Subtype.ext (Subtype.ext hz)
  have c1 : conj ≠ 1 := by
    intro he
    have hv : g*v*g⁻¹ = 1 := congrArg Subtype.val he
    have hv' : v = 1 := by
      have h := congrArg (fun x : K => g⁻¹*x*g) hv
      simpa [mul_assoc] using h
    exact hk (Subtype.ext hv')
  have c2 : conj ≠ k := by
    intro h
    have he : (g : Side)*(v : Side)*(g : Side)⁻¹ = (v : Side) :=
      congrArg (fun z : r.ker => (z.1 : Side)) h
    have hm := representative_conjugate_matches (g : Side) (v : Side)
    rw [he,conjugate_axis_moves _ _ rg vc vn] at hm
    exact Bool.false_ne_true hm
  have cardThree : ({conj,k,1} : Finset r.ker).card = 3 := by
    simp [Finset.card_insert_of_notMem,c1,c2,hk]
  have le := Finset.card_le_card (Finset.subset_univ ({conj,k,1} : Finset r.ker))
  rw [cardThree,Finset.card_univ,hc2] at le
  omega

/-- A size-four common group necessarily contains all the coordinate-axis classes. -/
theorem commonGroup_card_four_axes (q : ℍ[ℚ]) (hs : (commonGroup q).card = 4) :
    ∀ i : Fin 3, Sum.inl i.succ ∈ commonGroup q := by
  let K := commonSubgroup q
  let r : K →* Multiplicative (ZMod 3) := residueHom.comp K.subtype
  have axisOnly : ∀ x ∈ commonGroup q, rotationResidue x = 0 := by
    intro a ha
    by_contra ha0
    let g : K := ⟨a,ha⟩
    have rg : rotationResidue (g : Side) ≠ 0 := ha0
    have onto : Function.Surjective r := by
      have exhaust : ∀ z d : ZMod 3, z ≠ 0 → d = 0 ∨ d = z ∨ d = z+z := by decide +kernel
      intro d
      rcases exhaust (rotationResidue (g : Side)) (Multiplicative.toAdd d) rg with h | h | h
      · refine ⟨1,?_⟩
        rw [map_one]
        exact congrArg Multiplicative.ofAdd h.symm
      · exact ⟨g,congrArg Multiplicative.ofAdd h.symm⟩
      · refine ⟨g*g,?_⟩
        rw [map_mul]
        exact congrArg Multiplicative.ofAdd h.symm
    have card3 : Nat.card (Multiplicative (ZMod 3)) = 3 := by rw [Nat.card_eq_fintype_card]; decide
    have h := Subgroup.card_ker_mul_card_range r
    rw [r.range_eq_top_of_surjective onto,Subgroup.card_top,card3,
      show Nat.card K = 4 from (groupCard q).trans hs] at h
    omega
  let axisSet : Finset Side := univ.filter (fun x => rotationResidue x = 0)
  have incl : commonGroup q ⊆ axisSet := fun x hx => mem_filter.mpr ⟨mem_univ x,axisOnly x hx⟩
  have hc : axisSet.card = 4 := residue_population 0
  have exactAll : commonGroup q = axisSet := eq_of_subset_of_card_le incl (by rw [hc,hs])
  rw [exactAll]
  have h : ∀ i : Fin 3, rotationResidue (.inl i.succ) = 0 := by decide +kernel
  exact fun i => mem_filter.mpr ⟨mem_univ _,h i⟩

private theorem residue_zero_axis_index : ∀ j : Side, rotationResidue j = 0 → j ≠ neutral →
    ∃ i : Fin 3, Sum.inl i.succ = j := by decide +kernel

private theorem input_axis_residue : ∀ i : Fin 3, rotationResidue (.inl i.succ) = 0 := by decide +kernel

private theorem input_axis_nontrivial : ∀ i : Fin 3, Sum.inl i.succ ≠ neutral := by decide +kernel

/-- The identity is matched by every probe. -/
theorem common_identity_mem (q : ℍ[ℚ]) :
    (Sum.inl 0 : Side) ∈ commonGroup q := identityLabel_mem q

/-- A matched nonidentity coordinate axis is sent to another coordinate axis. -/
theorem common_axis_match {q : ℍ[ℚ]} (hq : q ≠ 0) {i : Fin 3}
    (hi : (Sum.inl i.succ : Side) ∈ commonGroup q) :
    ∃ j : Fin 3, sameProjectiveClass (q * projectiveHurwitz (.inl i.succ))
        (projectiveHurwitz (.inl j.succ) * q) := by
  obtain ⟨l,hl⟩ := (mem_filter.mp hi).2
  have res : rotationResidue l = 0 := matching_axis_residue hq hl (input_axis_residue i)
  have nz : l ≠ neutral := by
    intro h
    subst l
    exact input_axis_nontrivial i (right_match_unique hq hl (neutral_match q))
  obtain ⟨j,hj⟩ := residue_zero_axis_index l res nz
  exact ⟨j, by simpa only [hj] using hl⟩

private def axisIndex : Fin 4 ↪ Side := ⟨Sum.inl,Sum.inl_injective⟩

private theorem axisResidue_cases : ∀ s : Side,
    rotationResidue s = 0 ↔ ∃ i : Fin 4, Sum.inl i = s := by
  decide +kernel

private theorem axes_not_order_three : ∀ S : Finset (Fin 4), S.card = 3 →
    ¬ (∀ x ∈ S, ∀ y ∈ S, ∃ z ∈ S,
      sameProjectiveClass (projectiveHurwitz (.inl x) * projectiveHurwitz (.inl y))
        (projectiveHurwitz (.inl z))) := by
  decide +kernel

private theorem right_closed {q : ℍ[ℚ]} {u v : Side} (hu : u ∈ commonGroup q) (hv : v ∈ commonGroup q) :
    labelProduct u v ∈ commonGroup q := by
  obtain ⟨l,hl⟩ := (mem_filter.mp hu).2
  obtain ⟨k,hk⟩ := (mem_filter.mp hv).2
  exact mem_filter.mpr ⟨mem_univ _,labelProduct l k,commonGroup_product hl hk⟩

/-- An order-three common group contains a nonzero residue. -/
theorem common_order_three_nonzero_residue {q : ℍ[ℚ]} (h : (commonGroup q).card = 3) :
    ∃ r ∈ commonGroup q, rotationResidue r ≠ 0 := by
  by_contra hn
  push Not at hn
  let axes : Finset (Fin 4) := univ.filter (fun i => Sum.inl i ∈ commonGroup q)
  have he : axes.map axisIndex = commonGroup q := by
    ext j
    rw [mem_map]
    constructor
    · rintro ⟨i,hi,he⟩
      change Sum.inl i = j at he
      rw [← he]
      exact (mem_filter.mp hi).2
    · intro hj
      obtain ⟨i,hi⟩ := (axisResidue_cases j).mp (hn j hj)
      refine ⟨i,mem_filter.mpr ⟨mem_univ _,?_⟩,hi⟩
      rw [hi]
      exact hj
  have hc : axes.card = 3 := by rw [← Finset.card_map (f := axisIndex),he,h]
  apply axes_not_order_three axes hc
  intro x hx y hy
  have hx' : Sum.inl x ∈ commonGroup q := (mem_filter.mp hx).2
  have hy' : Sum.inl y ∈ commonGroup q := (mem_filter.mp hy).2
  let u := labelProduct (.inl x) (.inl y)
  have hu : u ∈ commonGroup q := right_closed hx' hy'
  obtain ⟨z,hz⟩ := (axisResidue_cases u).mp (hn u hu)
  refine ⟨z,mem_filter.mpr ⟨mem_univ _,hz ▸ hu⟩,?_⟩
  rw [hz]
  exact (Classical.choose_spec (all_products_unique (Sum.inl y,Sum.inl x))).1



/-- There is exactly one right label at each residue in an order-three common group. -/
theorem common_order_three_residue_fibers {q : ℍ[ℚ]} (h : (commonGroup q).card = 3) :
    ∀ d : ZMod 3, ∃! r, r ∈ commonGroup q ∧ rotationResidue r = d := by
  obtain ⟨r,hr,hr0⟩ := common_order_three_nonzero_residue h
  let r₂ := labelProduct r r
  have h₂ : r₂ ∈ commonGroup q := right_closed hr hr
  have h₀ : neutral ∈ commonGroup q := by
    refine mem_filter.mpr ⟨mem_univ _,neutral,?_⟩
    have hn : projectiveHurwitz neutral = 1 := rfl
    rw [hn,one_mul,mul_one]
    exact decide_eq_true (Or.inl rfl)
  have n0 : rotationResidue neutral = 0 := by decide +kernel
  have res₂ : rotationResidue r₂ = rotationResidue r + rotationResidue r := labelProduct_residue r r
  have h3 : ∀ z : ZMod 3, z ≠ 0 → z+z ≠ 0 ∧ z+z ≠ z ∧ ∀ d : ZMod 3, d = 0 ∨ d = z ∨ d = z+z := by
    decide +kernel
  obtain ⟨nr₂,nr₂r,exhaust⟩ := h3 _ hr0
  have rn : r ≠ neutral := fun he => hr0 (congrArg rotationResidue he |>.trans n0)
  have r₂n : r₂ ≠ neutral := fun he => nr₂ (res₂.symm.trans ((congrArg rotationResidue he).trans n0))
  have r₂r : r₂ ≠ r := fun he => nr₂r (res₂.symm.trans (congrArg rotationResidue he))
  have incl : ({r₂,r,neutral} : Finset Side) ⊆ commonGroup q := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact h₂
    · exact hr
    · exact h₀
  have three : ({r₂,r,neutral} : Finset Side).card = 3 := by
    simp [Finset.card_insert_of_notMem,rn,r₂n,r₂r]
  have full : ({r₂,r,neutral} : Finset Side) = commonGroup q :=
    Finset.eq_of_subset_of_card_le incl (h.trans three.symm).le
  intro d
  have each (j k : Side) (hj : j ∈ commonGroup q) (hk : k ∈ commonGroup q)
      (he : rotationResidue j = rotationResidue k) : j = k := by
    rw [← full] at hj hk
    simp only [mem_insert, mem_singleton] at hj hk
    rcases hj with hj | hj | hj <;> rcases hk with hk | hk | hk <;> rw [hj,hk] at he ⊢
    all_goals
      simp only [res₂,n0] at he
      first
      | exact (nr₂ he).elim
      | exact (nr₂ he.symm).elim
      | exact (nr₂r he).elim
      | exact (nr₂r he.symm).elim
      | exact (hr0 he).elim
      | exact (hr0 he.symm).elim
  rcases exhaust d with hd | hd | hd
  · exact ⟨neutral,⟨h₀,n0.trans hd.symm⟩,fun j hj => each j neutral hj.1 h₀ (hj.2.trans (n0.trans hd.symm).symm)⟩
  · exact ⟨r,⟨hr,hd.symm⟩,fun j hj => each j r hj.1 hr (hj.2.trans hd)⟩
  · exact ⟨r₂,⟨h₂,res₂.trans hd.symm⟩,fun j hj => each j r₂ hj.1 h₂ (hj.2.trans (res₂.trans hd.symm).symm)⟩

private theorem left_match_unique {q : ℍ[ℚ]} (hq : q ≠ 0) {r l l' : Side}
    (h : sameProjectiveClass (q * projectiveHurwitz r) (projectiveHurwitz l * q))
    (h' : sameProjectiveClass (q * projectiveHurwitz r) (projectiveHurwitz l' * q)) : l = l' := by
  apply labels_unique (l,l')
  simpa only [one_mul,mul_assoc,mul_inv_cancel₀ hq,mul_one] using
    projective_mul_transport 1 q⁻¹ (sameClass_trans (sameClass_symm h) h')

private theorem left_residue_ne_zero {q : ℍ[ℚ]} (hq : q ≠ 0) {r l : Side}
    (h : sameProjectiveClass (q * projectiveHurwitz r) (projectiveHurwitz l * q))
    (hr : rotationResidue r ≠ 0) : rotationResidue l ≠ 0 := by
  intro hl
  have hr' : sameProjectiveClass (q⁻¹ * projectiveHurwitz l) (projectiveHurwitz r * q⁻¹) := by
    apply sameClass_symm
    have hh := projective_mul_transport q⁻¹ q⁻¹ h
    simpa only [mul_assoc, mul_inv_cancel₀ hq, mul_one, ← mul_assoc q⁻¹ q,
      inv_mul_cancel₀ hq, one_mul] using hh
  exact hr (matching_axis_residue (inv_ne_zero hq) hr' hl)

/-- An order-three common group has one orientation for all simultaneous right shifts. -/
theorem common_three_orientation {q : ℍ[ℚ]} (hq : q ≠ 0) (hs : (commonGroup q).card = 3) :
    ∃ σ : ZMod 3, (σ = 1 ∨ σ = -1) ∧
      ∀ r l : Side, sameProjectiveClass (q * projectiveHurwitz r) (projectiveHurwitz l * q) →
        rotationResidue l = σ * rotationResidue r := by
  obtain ⟨r,hr,hr0⟩ := common_order_three_nonzero_residue hs
  obtain ⟨l,hl⟩ := (mem_filter.mp hr).2
  let a := rotationResidue r
  let b := rotationResidue l
  let σ := b/a
  have unitFact : ∀ x y : ZMod 3, x ≠ 0 → y ≠ 0 →
      ((y/x = 1 ∨ y/x = -1) ∧ (y/x) * x = y) := by decide +kernel
  have σprops := unitFact a b hr0 (left_residue_ne_zero hq hl hr0)
  refine ⟨σ,σprops.1,fun r' l' hm => ?_⟩
  let r₂ := labelProduct r r
  let l₂ := labelProduct l l
  have hn := neutral_match q
  have hm₂ := commonGroup_product hl hl
  have hmem (u v : Side) (hh : sameProjectiveClass (q * projectiveHurwitz u) (projectiveHurwitz v * q)) :
      u ∈ commonGroup q := mem_filter.mpr ⟨mem_univ _, v, hh⟩
  have huniq {x y : Side} (hx : x ∈ commonGroup q) (hy : y ∈ commonGroup q)
      (hres : rotationResidue x = rotationResidue y) : x = y := by
    obtain ⟨u,_,hu⟩ := common_order_three_residue_fibers hs (rotationResidue y)
    exact (hu x ⟨hx,hres⟩).trans (hu y ⟨hy,rfl⟩).symm
  have ht : ∀ x d : ZMod 3, x ≠ 0 → d = 0 ∨ d = x ∨ d = x+x := by decide +kernel
  rcases ht a (rotationResidue r') hr0 with h0 | h1 | h2
  · have hh : r' = neutral := huniq (hmem _ _ hm) (hmem _ _ hn) (h0.trans neutral_zero.symm)
    subst r'
    rw [left_match_unique hq hm hn,neutral_zero,mul_zero]
  · have hh : r' = r := huniq (hmem _ _ hm) hr h1
    subst r'
    rw [left_match_unique hq hm hl]
    exact σprops.2.symm
  · have hh : r' = r₂ := huniq (hmem _ _ hm) (hmem _ _ hm₂)
      (h2.trans (labelProduct_residue r r).symm)
    subst r'
    rw [left_match_unique hq hm hm₂, labelProduct_residue, labelProduct_residue, mul_add]
    exact congrArg₂ (·+·) σprops.2.symm σprops.2.symm

private theorem shifted_rep_eq {a b k : Side}
    (hk : sameProjectiveClass (star (projectiveHurwitz a) * projectiveHurwitz b) (projectiveHurwitz k)) :
    b = labelProduct a k := by
  apply labels_unique (b,labelProduct a k)
  have h : sameProjectiveClass (projectiveHurwitz b) (projectiveHurwitz a * projectiveHurwitz k) := by
    have prod := projective_mul_transport (projectiveHurwitz a) 1 hk
    simpa only [mul_one,← mul_assoc,mul_star_rep,one_mul] using prod
  exact sameClass_trans h (labelProduct_matches a k)

private theorem rep_shifted_relative (a k : Side) :
    sameProjectiveClass (star (projectiveHurwitz a) * projectiveHurwitz (labelProduct a k))
      (projectiveHurwitz k) := by
  have h := projective_mul_transport (star (projectiveHurwitz a)) 1 (sameClass_symm (labelProduct_matches a k))
  simpa only [mul_one,← mul_assoc,star_mul_rep,one_mul] using h

private theorem relative_probe_match {q : ℍ[ℚ]} {p p' : Side × Side} {l r : Side}
    (hl : sameProjectiveClass (star (projectiveHurwitz p.1) * projectiveHurwitz p'.1) (projectiveHurwitz l))
    (hr : sameProjectiveClass (star (projectiveHurwitz p.2) * projectiveHurwitz p'.2) (projectiveHurwitz r)) :
    sameProjectiveClass (probeOutput q p) (probeOutput q p') ↔
      sameProjectiveClass (q * projectiveHurwitz r) (projectiveHurwitz l * q) := by
  rw [probe_fiber_iff]
  have hleft := projective_mul_transport 1 q hl
  have hright := projective_mul_transport q 1 hr
  simp only [one_mul] at hleft
  simp only [mul_one] at hright
  exact ⟨fun h => sameClass_trans (sameClass_symm hright) (sameClass_trans h hleft),
    fun h => sameClass_trans hright (sameClass_trans h (sameClass_symm hleft))⟩

set_option maxHeartbeats 600000 in
/-- For an order-three common group, a physical probe fiber has exactly one route at every
right residue and the left residue difference is its fixed, oriented multiple. -/
theorem orderThree_probe_fiber_by_right_residue {q : ℍ[ℚ]} (hq : q ≠ 0)
    (hs : (commonGroup q).card = 3) :
    ∃ σ : ZMod 3, (σ = 1 ∨ σ = -1) ∧
      (∀ p p' : Side × Side, sameProjectiveClass (probeOutput q p) (probeOutput q p') →
        rotationResidue p'.1 = rotationResidue p.1 + σ*(rotationResidue p'.2 - rotationResidue p.2)) ∧
      ∀ p : Side × Side, ∀ d : ZMod 3,
        ∃! p' : Side × Side, sameProjectiveClass (probeOutput q p) (probeOutput q p') ∧
          rotationResidue p'.2 = d := by
  obtain ⟨σ,hσ,ori⟩ := common_three_orientation hq hs
  refine ⟨σ,hσ,?_,?_⟩
  · intro p p' hf
    obtain ⟨l,hl⟩ := relative_label_exists p.1 p'.1
    obtain ⟨r,hr⟩ := relative_label_exists p.2 p'.2
    have hm := (relative_probe_match (q := q) (p := p) (p' := p') (l := l) (r := r) hl hr).mp hf
    have hv := ori r l hm
    rw [relative_label_residue (p.1,p'.1) l hl,relative_label_residue (p.2,p'.2) r hr] at hv
    rw [← hv]
    ring
  · intro p d
    obtain ⟨r,⟨hr,hrd⟩,uniqueR⟩ := common_order_three_residue_fibers hs (d-rotationResidue p.2)
    obtain ⟨l,hl⟩ := (mem_filter.mp hr).2
    let p' := (labelProduct p.1 l,labelProduct p.2 r)
    have left := rep_shifted_relative p.1 l
    have right := rep_shifted_relative p.2 r
    have hasFiber : sameProjectiveClass (probeOutput q p) (probeOutput q p') :=
      (relative_probe_match (q := q) (p := p) (p' := p') (l := l) (r := r) left right).mpr hl
    refine ⟨p',⟨hasFiber,?_⟩,?_⟩
    · dsimp only [p']
      rw [labelProduct_residue,hrd]
      ring
    · rintro w ⟨hw,hwR⟩
      obtain ⟨k,hlk⟩ := relative_label_exists p.1 w.1
      obtain ⟨j,hrj⟩ := relative_label_exists p.2 w.2
      have hm := (relative_probe_match (q := q) (p := p) (p' := w) (l := k) (r := j) hlk hrj).mp hw
      have j_eq : j = r := uniqueR j ⟨mem_filter.mpr ⟨mem_univ _,k,hm⟩, by
        rw [relative_label_residue (p.2,w.2) j hrj,hwR]⟩
      rw [j_eq] at hm
      have k_eq : k = l := left_match_unique hq hm hl
      exact Prod.ext ((shifted_rep_eq (a := p.1) (b := w.1) (k := k) hlk).trans
        (congrArg (labelProduct p.1) k_eq)) ((shifted_rep_eq (a := p.2) (b := w.2) (k := j) hrj).trans
        (congrArg (labelProduct p.2) j_eq))

/-- A probe with all twelve common labels carries the identity observation to its own
observation by an invertible change of output frame and a relabeling that preserves each side law. -/
theorem full_common_relabel {q : ℍ[ℚ]} (hq : q ≠ 0) (hs : (commonGroup q).card = 12) :
    ∃ f : Side ≃ Side,
      (∀ n r, sideLawAfterMore n (f r) = sideLawAfterMore n r) ∧
      ∀ p : Side × Side,
        sameProjectiveClass (probeOutput q p) (probeOutput 1 (p.1, f p.2) * q) := by
  have allLabels : commonGroup q = univ := by
    apply Finset.eq_of_subset_of_card_le (subset_univ _)
    rw [hs, Finset.card_univ]
    decide
  have matching (r : Side) : ∃ l : Side,
      sameProjectiveClass (q * projectiveHurwitz r) (projectiveHurwitz l * q) := by
    have hr : r ∈ commonGroup q := allLabels.symm ▸ mem_univ r
    exact (mem_filter.mp hr).2
  let matchLeft (r : Side) := Classical.choose (matching r)
  have matchingClass (r : Side) :
      sameProjectiveClass (q * projectiveHurwitz r) (projectiveHurwitz (matchLeft r) * q) :=
    Classical.choose_spec (matching r)
  have injective : Function.Injective matchLeft := by
    intro r r' h
    exact right_match_unique hq (matchingClass r) (h.symm ▸ matchingClass r')
  let f : Side ≃ Side := Equiv.ofBijective matchLeft ⟨injective, Finite.surjective_of_injective injective⟩
  have zeros (r : Side) : rotationResidue (f r) = 0 ↔ rotationResidue r = 0 :=
    ⟨fun h => not_ne_iff.mp (fun hr => left_residue_ne_zero hq (matchingClass r) hr h),
      matching_axis_residue hq (matchingClass r)⟩
  refine ⟨f, fun n r => ?_, fun p => ?_⟩
  · simp only [sideLawAfterMore_formula, residueWeight, zeros]
  · let a := projectiveHurwitz p.1
    let b := projectiveHurwitz p.2
    let c := projectiveHurwitz (f p.2)
    have hmatch : sameProjectiveClass (q * b) (c * q) := matchingClass p.2
    have hright : sameProjectiveClass (q * star b) (star c * q) := by
      apply sameClass_symm
      have h := projective_mul_transport (star c) (star b) hmatch
      have left : star c * (q * b) * star b = star c * q := by
        rw [← mul_assoc (star c) q b, mul_assoc (star c * q) b (star b)]
        rw [show b * star b = 1 from mul_star_rep p.2, mul_one]
      have right : star c * (c * q) * star b = q * star b := by
        rw [← mul_assoc (star c) c q, show star c * c = 1 from star_mul_rep (f p.2), one_mul]
      simpa only [left, right] using h
    change sameProjectiveClass (a * q * star b) ((a * 1 * star c) * q)
    simpa only [mul_one, mul_assoc] using projective_mul_transport a 1 hright

end D5.S3.Quantum.AURICOmega.ProjectiveDepth.CommonProbeFiber
