/- GID: D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPPhysicalCarrierTransport
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/PhysicalCap/CFMPPhysicalCarrierTransport
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Corrected simultaneous physical curvature zero and exact paired faces of the literal 160-tetrahedron carrier. -/

import D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPActualLowerMargin
import D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPPhysicalMixedCap
import D5.S3.Geometry.FixedPoint.StrictBoxFaceZero
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic


namespace CFMPFaceTransport
open CFMPMixedSplice
open scoped BigOperators

/-- The original vertex labels, not the owner-pair labels, index this Gram.
An original edge ij has complementary owner pair. -/
noncomputable def gram (L : Nat × Nat × Nat → ℝ) (t : Nat) (i j : Fin 4) : ℝ :=
  if i=j then 1 else
  let (a,b) := compPair i.val j.val
  (-(L (key a b t)))

def faceKeyCheck (f t : Nat) : Bool :=
  (faceMove f t < 160) && (faceMove f (faceMove f t) == t) &&
  ([0,1,2,3].all fun i => [0,1,2,3].all fun j =>
    if i=j ∨ i=f ∨ j=f then true else
    let (a,b) := compPair i j
    key a b t == key a b (faceMove f t))

set_option maxRecDepth 70000 in
set_option maxHeartbeats 16000000 in
private theorem actual_face_key_checks :
    ([0,1,2,3].all fun f => (List.range 160).all (faceKeyCheck f)) = true := by decide

private theorem fin4list (f : Fin 4) : f.val ∈ [0,1,2,3] := by
  fin_cases f <;> decide

private theorem face_key_good (f : Fin 4) (t : Nat) (ht : t < 160) :
    faceKeyCheck f.val t = true :=
  List.all_eq_true.mp (List.all_eq_true.mp actual_face_key_checks _ (fin4list f)) _ (List.mem_range.mpr ht)

private theorem actual_paired_face_gram (L : Nat × Nat × Nat → ℝ) (f : Fin 4)
    (t : Nat) (ht : t < 160) :
    faceMove f.val t < 160 ∧ faceMove f.val (faceMove f.val t) = t ∧
    ∀ i j : Fin 4, i ≠ f → j ≠ f →
      gram L t i j = gram L (faceMove f.val t) i j := by
  have hh := face_key_good f t ht
  unfold faceKeyCheck at hh
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hh
  refine ⟨hh.1.1,hh.1.2,?_⟩
  intro i j hi hj
  by_cases h : i=j
  · simp [gram,h]
  · have h0 := List.all_eq_true.mp (List.all_eq_true.mp hh.2 _ (fin4list i)) _ (fin4list j)
    have hv : i.val ≠ j.val := fun h' => h (Fin.ext h')
    have hiv : i.val ≠ f.val := fun h' => hi (Fin.ext h')
    have hjv : j.val ≠ f.val := fun h' => hj (Fin.ext h')
    simp only [ite_eq_right (show ¬(i.val=j.val ∨ i.val=f.val ∨ j.val=f.val) from
      fun h' => h'.elim hv (fun h'' => h''.elim hiv hjv))] at h0
    rcases hp : compPair i.val j.val with ⟨a,b⟩
    rw [hp] at h0
    simp only [beq_iff_eq] at h0
    simpa [gram,h,hp] using congrArg (fun k => -L k) h0

open Finset
def bil (G : Fin 4 → Fin 4 → ℝ) (u v : Fin 4 → ℝ) : ℝ :=
  ∑ i, u i * ∑ j, G i j * v j

def cut (G : Fin 4 → Fin 4 → ℝ) (x : Fin 4 → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ (∑ i, x i) = 1 ∧ ∀ i, (∑ j, G i j * x j) ≤ 0

private theorem omitted_cut_strict (G : Fin 4 → Fin 4 → ℝ) (f : Fin 4)
    (x : Fin 4 → ℝ) (hx : x f = 0) (hp : ∀ j, 0 ≤ x j) (hs : (∑ j,x j)=1)
    (hoff : ∀ j, j≠f → G f j < 0) :
    (∑ j, G f j*x j) < 0 := by
  obtain ⟨j, hj, hpos⟩ := (Finset.sum_pos_iff_of_nonneg (fun i _ => hp i)).mp
    (show 0 < ∑ i, x i by rw [hs]; norm_num)
  have hjf : j ≠ f := by rintro rfl; rw [hx] at hpos; exact (lt_irrefl _ hpos)
  have hnon (i : Fin 4) : G f i*x i ≤ 0 := by
    by_cases hif : i=f
    · simp [hif,hx]
    · exact mul_nonpos_of_nonpos_of_nonneg (hoff i hif).le (hp i)
  exact Finset.sum_neg' (fun i _ => hnon i) ⟨j,hj,mul_neg_of_neg_of_pos (hoff j hjf) hpos⟩

private theorem face_row_equal (G H : Fin 4 → Fin 4 → ℝ) (f i : Fin 4)
    (hg : ∀ i j, i ≠ f → j ≠ f → G i j = H i j) (hi : i ≠ f)
    (x : Fin 4 → ℝ) (hx : x f = 0) :
    (∑ j,G i j*x j)=(∑ j,H i j*x j) := by
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j=f
  · simp [hj,hx]
  · rw [hg i j hi hj]

/-- The outside truncating plane is strictly inactive, so the full facet
cut body is determined by its 3×3 principal Gram alone. -/
private theorem face_cut_iff (G H : Fin 4 → Fin 4 → ℝ) (f : Fin 4)
    (hg : ∀ i j, i ≠ f → j ≠ f → G i j = H i j)
    (hbG : ∀ j, j ≠ f → G f j < 0) (hbH : ∀ j, j ≠ f → H f j < 0)
    (x : Fin 4 → ℝ) (hx : x f=0) : cut G x ↔ cut H x := by
  constructor
  · rintro ⟨hp,hs,hc⟩
    refine ⟨hp,hs,fun i => ?_⟩
    by_cases hi : i=f
    · subst i; exact (omitted_cut_strict H f x hx hp hs hbH).le
    · exact (face_row_equal G H f i hg hi x hx) ▸ hc i
  · rintro ⟨hp,hs,hc⟩
    refine ⟨hp,hs,fun i => ?_⟩
    by_cases hi : i=f
    · subst i; exact (omitted_cut_strict G f x hx hp hs hbG).le
    · exact (face_row_equal G H f i hg hi x hx).symm ▸ hc i

private theorem face_bil_equal (G H : Fin 4 → Fin 4 → ℝ) (f : Fin 4)
    (hg : ∀ i j, i ≠ f → j ≠ f → G i j = H i j)
    (x y : Fin 4 → ℝ) (hx : x f=0) (hy : y f=0) :
    bil G x y = bil H x y := by
  unfold bil
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i=f
  · simp [hi,hx]
  · rw [face_row_equal G H f i hg hi y hy]

/-- Readout of cosh distance between radial hyperboloid points
whenever their diagonal Gram values are negative. -/
noncomputable def radialCosh (G : Fin 4 → Fin 4 → ℝ) (x y : Fin 4 → ℝ) : ℝ :=
  -bil G x y / (Real.sqrt (-bil G x x) * Real.sqrt (-bil G y y))

private theorem face_radial_equal (G H : Fin 4 → Fin 4 → ℝ) (f : Fin 4)
    (hg : ∀ i j, i ≠ f → j ≠ f → G i j = H i j)
    (x y : Fin 4 → ℝ) (hx : x f=0) (hy : y f=0) :
    radialCosh G x y = radialCosh H x y := by
  unfold radialCosh
  rw [face_bil_equal G H f hg x y hx hy,face_bil_equal G H f hg x x hx hx,
      face_bil_equal G H f hg y y hy hy]

private theorem actual_face_transport (L : Nat × Nat × Nat → ℝ) (hp : ∀ k, 0 < L k)
    (f : Fin 4) (t : Nat) (ht : t < 160) :
    ∀ x y : Fin 4 → ℝ, x f=0 → y f=0 →
      (cut (gram L t) x ↔ cut (gram L (faceMove f.val t)) x) ∧
      radialCosh (gram L t) x y = radialCosh (gram L (faceMove f.val t)) x y := by
  have ha := (actual_paired_face_gram L f t ht).2.2
  have hneg (k : Nat) (j : Fin 4) (hj : j ≠ f) : gram L k f j < 0 := by
    have hf : f ≠ j := Ne.symm hj
    rcases hc : compPair f.val j.val with ⟨a,b⟩
    simpa [gram,hf,hc] using neg_lt_zero.mpr (hp (key a b k))
  intro x y hx hy
  exact ⟨face_cut_iff _ _ f ha (hneg t) (hneg _) x hx, face_radial_equal _ _ f ha x y hx hy⟩

end CFMPFaceTransport


open Real CFMPMixedSplice CFMPPhysicalLinked CFMPPhysicalCorner CFMPPositiveCore
open CFMPBoxExistence
namespace CFMPPhysicalFixedCarrier
noncomputable section
open scoped BigOperators

private theorem lower_angle_zero (o a b d e : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hd : 1 ≤ d) (he : 1 ≤ e) :
    arccos (linP 1 o a b d e / sqrt (linkQ 1 a b * linkQ 1 d e)) = 0 := by
  have hab : 0 < a+b := by linarith
  have hde : 0 < d+e := by linarith
  have hp : 0 < (a+b)*(d+e) := mul_pos hab hde
  have hq : linkQ 1 a b * linkQ 1 d e = ((a+b)*(d+e))^2 := by unfold linkQ; ring
  have hn : linP 1 o a b d e = (a+b)*(d+e) := by unfold linP; ring
  rw [hq, hn, Real.sqrt_sq hp.le, div_self hp.ne', Real.arccos_one]


private theorem kinj : Function.Injective (fun i : Idx => k (r i)) := by
  intro i j hij
  apply Fin.ext
  have hi : i.val < (orbitRows.map k).length := by simpa using i.isLt
  have hj : j.val < (orbitRows.map k).length := by simpa using j.isLt
  apply (keysNodup.getElem_inj_iff (hi := hi) (hj := hj)).mp
  simpa [r, List.get_eq_getElem] using hij

private theorem indexPair (i : Idx) : ((r i).1, (r i).2.1) ∈ pairs := by
  have h := List.all_eq_true.mp rowChecks (r i) (List.get_mem _ _)
  exact List.contains_iff_mem.mp ((Bool.and_eq_true_iff.mp h).1)

private theorem rowLocal (i : Idx) (t : Nat) (ht : t ∈ sectors (r i)) :
    t < 160 ∧ key (r i).1 (r i).2.1 t = k (r i) ∧
      capAt 3 (r i).1 (r i).2.1 t = capKey (k (r i)) := by
  have h := List.all_eq_true.mp rowChecks (r i) (List.get_mem _ _)
  have g := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 t ht
  simp only [Bool.and_eq_true_iff, decide_eq_true_eq, beq_iff_eq] at g
  tauto

private theorem keyLocal (a b t : Nat) (hp : (a,b) ∈ pairs) (ht : t < 160) :
    (∃ i : Idx, k (r i) = key a b t) ∧ capAt 3 a b t = capKey (key a b t) := by
  have H := List.all_eq_true.mp (keyCheck_pairs a b hp) t (List.mem_range.mpr ht)
  have hmem := List.contains_iff_mem.mp H
  obtain ⟨ts,hTs,hts⟩ := List.mem_flatten.mp hmem
  obtain ⟨R,hR,hr⟩ := List.mem_map.mp hTs
  obtain ⟨hR',hpair⟩ := List.mem_filter.mp hR
  have hp' : R.1 = a ∧ R.2.1 = b :=
    ⟨beq_iff_eq.mp (Bool.and_eq_true_iff.mp hpair).1,beq_iff_eq.mp (Bool.and_eq_true_iff.mp hpair).2⟩
  obtain ⟨i,hi⟩ := List.get_of_mem hR'
  have hi' : r i = R := hi
  have hLoc := rowLocal i t (by rw [hi',hr]; exact hts)
  rw [hi',hp'.1,hp'.2] at hLoc
  exact ⟨⟨i,hi' ▸ hLoc.2.1.symm⟩,hLoc.2.2.trans (congrArg capKey hLoc.2.1.symm)⟩

private theorem cap_range (a b t : Nat) :
    1 < raw (capAt 3 a b t) ∧ raw (capAt 3 a b t) ≤ 3 := by
  unfold capAt
  split_ifs <;> norm_num [raw]

def Len (x : Idx → ℝ) (K : Keys) : ℝ := by
  classical
  exact if h : ∃ i : Idx, k (r i) = K then x (Classical.choose h) else 1

private theorem len_coeff (x : Idx → ℝ) (i : Idx) : Len x (k (r i)) = x i := by
  unfold Len
  rw [dif_pos ⟨i,rfl⟩]
  exact congrArg x (kinj (Classical.choose_spec (show ∃ j : Idx, k (r j) = k (r i) from ⟨i,rfl⟩)))

private theorem capR_range (i : Idx) : 1 < capR (r i) ∧ capR (r i) ≤ 3 :=
  cap_range _ _ _

private theorem len_bounds (x : Idx → ℝ) (h : ∀ i, 1 ≤ x i ∧ x i ≤ capR (r i))
    (a b t : Nat) (ht : t < 160) :
    1 ≤ Len x (key a b t) ∧ Len x (key a b t) ≤ raw (capAt 3 a b t) := by
  by_cases H : ∃ i : Idx, k (r i) = key a b t
  · obtain ⟨i,hi⟩ := H
    have he : ((r i).1,(r i).2.1) = (a,b) := congrArg (fun K : Keys => (K.1,K.2.1)) hi
    have hc := (keyLocal a b t (he ▸ indexPair i) ht).2
    rw [← hi, len_coeff, hc, ← hi]
    exact h i
  · have he : Len x (key a b t) = 1 := by unfold Len; rw [dif_neg H]
    simpa [he] using (cap_range a b t).1.le

private theorem len_strict_bounds (x : Idx → ℝ) (h : ∀ i, 1 < x i ∧ x i < capR (r i))
    (a b t : Nat) (hp : (a,b) ∈ pairs) (ht : t < 160) :
    1 < Len x (key a b t) ∧ Len x (key a b t) ≤ 3 := by
  obtain ⟨⟨i,hi⟩, -⟩ := keyLocal a b t hp ht
  rw [← hi, len_coeff]
  exact ⟨(h i).1,(h i).2.le.trans (capR_range i).2⟩

private theorem continuous_len {X : Type*} [TopologicalSpace X]
    (z : X → Idx → ℝ) (h : ∀ i, Continuous (fun x => z x i)) (K : Keys) :
    Continuous (fun x => Len (z x) K) := by
  classical
  by_cases H : ∃ i : Idx, k (r i) = K
  · obtain ⟨i,hi⟩ := H
    simpa only [← hi,len_coeff] using h i
  · have he (x) : Len (z x) K = 1 := by unfold Len; rw [dif_neg H]
    simpa only [he] using (continuous_const : Continuous fun _ : X => (1:ℝ))

private theorem physical_sector_cont {X : Type*} [TopologicalSpace X]
    (z : X → Idx → ℝ) (h : ∀ i, Continuous (fun x => z x i))
    (hb : ∀ x i, 1 ≤ z x i ∧ z x i ≤ capR (r i))
    (a b t : Nat) (ht : t < 160) :
    Continuous (fun x => physicalOwnerAngle (Len (z x)) a b t) := by
  let R (a b : Nat) (x : X) := Len (z x) (key a b t)
  let S (a b : Nat) (x : X) := let (c,d) := compPair a b; R c d x
  have hR (u v : Nat) : Continuous (R u v) := continuous_len z h _
  have hRl (u v : Nat) (x : X) : 1 ≤ R u v x := (len_bounds (z x) (hb x) u v t ht).1
  have hS (u v : Nat) : Continuous (S u v) := by
    rcases hh : compPair u v with ⟨c,d⟩
    simpa [S,hh] using hR c d
  have hSl (u v : Nat) (x : X) : 1 ≤ S u v x := by
    rcases hh : compPair u v with ⟨c,d⟩
    simpa [S,hh] using hRl c d x
  rcases hc : compPair a b with ⟨c,d⟩
  have hN : Continuous (fun x => linP (R a b x) (R c d x) (S c a x) (S d a x) (S c b x) (S d b x)) := by
    unfold linP
    fun_prop
  have hD : Continuous (fun x => sqrt (linkQ (R a b x) (S c a x) (S d a x) *
      linkQ (R a b x) (S c b x) (S d b x))) := by
    apply continuous_sqrt.comp
    unfold linkQ
    fun_prop
  have hpos (x) : 0 < sqrt (linkQ (R a b x) (S c a x) (S d a x) *
      linkQ (R a b x) (S c b x) (S d b x)) :=
    sqrt_pos.2 (mul_pos (linkQ_pos _ _ _ (hRl a b x) (hSl c a x) (hSl d a x))
      (linkQ_pos _ _ _ (hRl a b x) (hSl c b x) (hSl d b x)))
  simpa only [physicalOwnerAngle, hc, R, S, Function.comp_def, Pi.div_apply] using continuous_arccos.comp (hN.div hD (fun x => (hpos x).ne'))

def Total (x : Idx → ℝ) (i : Idx) : ℝ :=
  ((sectors (r i)).map (physicalOwnerAngle (Len x) (r i).1 (r i).2.1)).sum


private theorem actual_owner_margin (x : Idx → ℝ) (i : Idx) (j : Nat)
    (hx : ∀ i, 1 ≤ x i ∧ x i ≤ capR (r i))
    (hJ : 3 ≤ (2 : ℝ)^(j+1))
    (hdeg : (sectors (r i)).length ≤ 2^(j+1))
    (hfull : 2 * π ≤ Total x i) :
    1+4/((2:ℝ)^(j+1))^2 < x i := by
  by_contra! hlow
  apply (not_lt_of_ge hfull)
  unfold Total
  apply CFMPSharpLowerFace.sum_dyadic_angle_lt_full_turn j _ (by simpa using hdeg)
  intro z hz
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hz
  obtain ⟨ht₁,ht₂,-⟩ := rowLocal i t ht
  let a := (r i).1
  let b := (r i).2.1
  let R (a b : Nat) := Len x (key a b t)
  let S (a b : Nat) := let (c,d) := compPair a b; R c d
  have hR (a b : Nat) : 1 ≤ R a b ∧ R a b ≤ 3 :=
    ⟨(len_bounds x hx a b t ht₁).1,
      (len_bounds x hx a b t ht₁).2.trans (cap_range a b t).2⟩
  have hS (a b : Nat) : 1 ≤ S a b := by
    rcases hc : compPair a b with ⟨c,d⟩
    simpa [S,hc] using (hR c d).1
  have hu : R a b = x i := by dsimp [R,a,b]; rw [ht₂,len_coeff]
  rcases hh : compPair a b with ⟨c,d⟩
  change physicalOwnerAngle (Len x) a b t < π / 2^j
  unfold physicalOwnerAngle
  rw [hh]
  change arccos (linP (R a b) (R c d) (S c a) (S d a) (S c b) (S d b) /
      sqrt (linkQ (R a b) (S c a) (S d a) * linkQ (R a b) (S c b) (S d b))) < π / 2^j
  rw [hu]
  exact CFMPPositiveMargin.sector_angle_lt _ _ _ _ _ _ j hJ (hx i).1 hlow
    (hR c d).2 (hS _ _) (hS _ _) (hS _ _) (hS _ _)


set_option maxRecDepth 60000 in
set_option maxHeartbeats 3000000 in
private theorem degBound : orbitRows.all (fun R => decide ((sectors R).length ≤ 154)) = true := by
  decide

private theorem actual_all_owners_margin (x : Idx → ℝ)
    (hx : ∀ i, 1 ≤ x i ∧ x i ≤ capR (r i))
    (hfull : ∀ i, Total x i = 2*π) (i : Idx) : 1+1/16384 < x i := by
  have hb : (sectors (r i)).length ≤ 154 := of_decide_eq_true
    (List.all_eq_true.mp degBound (r i) (List.get_mem _ _))
  have hm := actual_owner_margin x i 7 hx (by norm_num) (hb.trans (by decide)) (hfull i).ge
  norm_num at hm ⊢
  exact hm

private theorem actual_degree_six_margin (x : Idx → ℝ) (i : Idx)
    (hx : ∀ i, 1 ≤ x i ∧ x i ≤ capR (r i)) (hd : (sectors (r i)).length = 6)
    (hfull : Total x i = 2*π) : 17/16 < x i := by
  have hm := actual_owner_margin x i 2 hx (by norm_num) (by rw [hd]; decide) hfull.ge
  norm_num at hm ⊢
  exact hm

#print axioms actual_owner_margin
#print axioms actual_owner_least_guard_margin
#print axioms actual_all_owners_margin
#print axioms actual_degree_six_margin
private theorem Total_cont {X : Type*} [TopologicalSpace X]
    (z : X → Idx → ℝ) (h : ∀ i, Continuous (fun x => z x i))
    (hb : ∀ x i, 1 ≤ z x i ∧ z x i ≤ capR (r i)) (i : Idx) :
    Continuous (fun x => Total (z x) i) := by
  have aux (l : List Nat) (hl : ∀ t ∈ l, t < 160) : Continuous (fun x =>
      (l.map (physicalOwnerAngle (Len (z x)) (r i).1 (r i).2.1)).sum) := by
    induction l with
    | nil => exact continuous_const
    | cons t ts ih =>
      simp only [List.map_cons,List.sum_cons]
      exact (physical_sector_cont z h hb _ _ t (hl t (List.mem_cons_self ..))).add
        (ih (fun j hj => hl j (List.mem_cons_of_mem _ hj)))
  exact aux _ (fun t ht => (rowLocal i t ht).1)

private theorem Total_upper (x : Idx → ℝ) (hx : ∀ i, 1 ≤ x i ∧ x i ≤ capR (r i))
    (i : Idx) (hi : x i = capR (r i)) : 2 * π < Total x i := by
  apply physical_owner_full_turn _ _ _ _ (List.get_mem _ _)
  · intro t ht
    have hm : t ∈ sectors (r i) := List.mem_of_mem_take ht
    have h := rowLocal i t hm
    change Len x (key (r i).1 (r i).2.1 t) = raw (capAt 3 (r i).1 (r i).2.1 t)
    rw [h.2.1, len_coeff, hi, h.2.2]
    rfl
  · intro t ht a b
    have hm : t ∈ sectors (r i) := List.mem_of_mem_take ht
    exact len_bounds x hx a b t (rowLocal i t hm).1

private theorem Total_lower (x : Idx → ℝ) (hx : ∀ i, 1 ≤ x i ∧ x i ≤ capR (r i))
    (i : Idx) (hi : x i = 1) : Total x i = 0 := by
  unfold Total
  apply List.sum_eq_zero
  intro angle ha
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp ha
  obtain ⟨ht₁,ht₂,-⟩ := rowLocal i t ht
  let a := (r i).1
  let b := (r i).2.1
  let R (a b : Nat) := Len x (key a b t)
  let S (a b : Nat) := let (c,d) := compPair a b; R c d
  have hu : R a b = 1 := by dsimp [R,a,b]; rw [ht₂,len_coeff,hi]
  have hS (a b : Nat) : 1 ≤ S a b := by
    rcases hc : compPair a b with ⟨c,d⟩
    simpa only [S,hc,R] using (len_bounds x hx c d t ht₁).1
  rcases hh : compPair a b with ⟨c,d⟩
  change physicalOwnerAngle (Len x) a b t = 0
  unfold physicalOwnerAngle
  rw [hh]
  change arccos (linP (R a b) (R c d) (S c a) (S d a) (S c b) (S d b) /
      sqrt (linkQ (R a b) (S c a) (S d a) * linkQ (R a b) (S c b) (S d b))) = 0
  rw [hu]
  exact lower_angle_zero _ _ _ _ _ (hS _ _) (hS _ _) (hS _ _) (hS _ _)

private theorem compData (a b : Nat) (h : (a,b) ∈ pairs) :
    let (c,d) := compPair a b
    (c,d) ∈ pairs ∧ compPair c a ∈ pairs ∧ compPair d a ∈ pairs ∧
      compPair c b ∈ pairs ∧ compPair d b ∈ pairs := by
  simp only [pairs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with h | h | h | h | h | h <;> obtain ⟨rfl,rfl⟩ := h <;> decide

private theorem sector_strict (x : Idx → ℝ) (hx : ∀ i, 1 < x i ∧ x i < capR (r i))
    (a b t : Nat) (h : (a,b) ∈ pairs) (ht : t < 160) :
    physicalOwnerAngle (Len x) a b t ∈ Set.Ioo (0:ℝ) π := by
  let R (a b : Nat) := Len x (key a b t)
  let S (a b : Nat) := let (c,d) := compPair a b; R c d
  have hR (p : Nat × Nat) (hp : p ∈ pairs) : 1 < R p.1 p.2 ∧ R p.1 p.2 ≤ 3 :=
    len_strict_bounds x hx p.1 p.2 t hp ht
  have hS (p q : Nat) (hpq : compPair p q ∈ pairs) : 1 < S p q ∧ S p q ≤ 3 := by
    rcases he : compPair p q with ⟨c,d⟩
    simpa [S,he] using hR (c,d) (he ▸ hpq)
  cases he : compPair a b with
  | mk c d =>
    have hs := compData a b h
    rw [he] at hs
    obtain ⟨ho,ha,hb,hd,hh⟩ := hs
    have hc := PhysicalGramCube.physical_box_cosine_ordinary _ _ _ _ _ _
      (hR (a,b) h) (hR (c,d) ho) (hS c a ha) (hS d a hb) (hS c b hd) (hS d b hh)
    have hs := abs_lt.mp hc
    unfold physicalOwnerAngle
    rw [he]
    change arccos (linP (R a b) (R c d) (S c a) (S d a) (S c b) (S d b) /
      sqrt (linkQ (R a b) (S c a) (S d a) * linkQ (R a b) (S c b) (S d b))) ∈
        Set.Ioo (0:ℝ) π
    exact ⟨Real.arccos_pos.mpr hs.2,Real.arccos_lt_pi.mpr hs.1⟩

/-- One simultaneous vector of true physical cone angles of the literal connected
mixed-cap carrier.  The raw lower faces at 1 are used only during the continuous
Brouwer proof; the vector itself is strictly interior in every owner. -/
private theorem actual_physical_mixed_cap_zero_curvature :
    ∃ x : Idx → ℝ, (∀ i, 1 < x i ∧ x i < capR (r i)) ∧
      (∀ i, Total x i = 2 * π) ∧
      ∀ a b t : Nat, (a,b) ∈ pairs → t < 160 →
        physicalOwnerAngle (Len x) a b t ∈ Set.Ioo (0:ℝ) π := by
  let n := orbitRows.length
  let X : Cube n → Idx → ℝ := fun u i => 1 + (capR (r i) - 1) * u.1 i
  have width (i) : 0 < capR (r i) - 1 := sub_pos.mpr (capR_range i).1
  have hX (u : Cube n) (i : Idx) : 1 ≤ X u i ∧ X u i ≤ capR (r i) := by
    change 1 ≤ 1 + _ * _ ∧ 1 + _ * _ ≤ _
    constructor
    · have hp := mul_nonneg (width i).le (u.2 i).1
      linarith
    · have hp := mul_le_mul_of_nonneg_left (u.2 i).2 (width i).le
      linarith
  have Xcont (i : Idx) : Continuous (fun u : Cube n => X u i) :=
    continuous_const.add (continuous_const.mul ((continuous_apply i).comp continuous_subtype_val))
  let F (u : Cube n) (i : Idx) := 2 * π - Total (X u) i
  have hc (i : Idx) : Continuous (fun u : Cube n => F u i) :=
    continuous_const.sub (Total_cont X Xcont hX i)
  have hlo (u : Cube n) (i : Idx) (hi : u.1 i = 0) : 0 < F u i := by
    have he : X u i = 1 := by simp [X,hi]
    have hw := Total_lower _ (hX u) i he
    simp only [F, hw,sub_zero]
    positivity
  have hhi (u : Cube n) (i : Idx) (hi : u.1 i = 1) : F u i < 0 := by
    have he : X u i = capR (r i) := by simp [X,hi]
    exact sub_neg.mpr (Total_upper _ (hX u) i he)
  obtain ⟨u,hu⟩ := strict_face_zero n F hc hlo hhi
  have hi (i : Idx) : 1 < X u i ∧ X u i < capR (r i) := by
    constructor
    · have hp := mul_pos (width i) (hu i).1
      change 1 < 1 + _ * _
      linarith
    · have hp := mul_lt_mul_of_pos_left (hu i).2.1 (width i)
      change 1 + _ * _ < _
      linarith
  exact ⟨X u, hi, fun i => (sub_eq_zero.mp (hu i).2.2).symm, sector_strict _ hi⟩

#print axioms actual_physical_mixed_cap_zero_curvature

private theorem actual_physical_mixed_cap_zero_curvature_with_margin :
    ∃ x : Idx → ℝ, (∀ i, 1+1/16384 < x i ∧ x i < capR (r i)) ∧
      (∀ i, Total x i = 2*π) ∧
      (∀ i, (sectors (r i)).length = 6 → 17/16 < x i) ∧
      ∀ a b t : Nat, (a,b) ∈ pairs → t < 160 →
        physicalOwnerAngle (Len x) a b t ∈ Set.Ioo (0:ℝ) π := by
  obtain ⟨x, hx, hf, hs⟩ := actual_physical_mixed_cap_zero_curvature
  have hx' (i : Idx) : 1 ≤ x i ∧ x i ≤ capR (r i) := ⟨(hx i).1.le,(hx i).2.le⟩
  exact ⟨x, fun i => ⟨actual_all_owners_margin x hx' hf i,(hx i).2⟩, hf,
    fun i hi => actual_degree_six_margin x i hx' hi (hf i), hs⟩
#print axioms actual_physical_mixed_cap_zero_curvature_with_margin

end
end CFMPPhysicalFixedCarrier


namespace CFMPPhysicalCarrierTransport
open CFMPMixedSplice CFMPPositiveCore CFMPPhysicalFixedCarrier CFMPFaceTransport
open CFMPPhysicalLinked
noncomputable section

/-- The same actual carrier solution satisfies the corrected full turns and
transport of all of the side-face cut shape and cosh-metric data simultaneously.
This does not construct or certify the topological quotient. -/
theorem physical_corrected_zero_with_face_transport :
    ∃ x : Idx → ℝ,
      (∀ i, 1+1/16384 < x i ∧ x i < capR (r i)) ∧
      (∀ i, Total x i = 2*Real.pi) ∧
      (∀ i, (sectors (r i)).length = 6 → 17/16 < x i) ∧
      (∀ a b t : Nat, (a,b) ∈ pairs → t < 160 →
         physicalOwnerAngle (Len x) a b t ∈ Set.Ioo (0:ℝ) Real.pi) ∧
      (∀ (f : Fin 4) (t : Nat), t < 160 → ∀ u v : Fin 4 → ℝ, u f=0 → v f=0 →
         (cut (gram (Len x) t) u ↔ cut (gram (Len x) (faceMove f.val t)) u) ∧
         radialCosh (gram (Len x) t) u v =
           radialCosh (gram (Len x) (faceMove f.val t)) u v) := by
  obtain ⟨x,hx,hs,hm,ha⟩ := actual_physical_mixed_cap_zero_curvature_with_margin
  have hp : ∀ k, 0 < Len x k := by
    intro k
    unfold Len
    split
    · exact lt_trans (by norm_num) (hx _).1
    · norm_num
  exact ⟨x,hx,hs,hm,ha,fun f t ht => actual_face_transport (Len x) hp f t ht⟩

#print axioms physical_corrected_zero_with_face_transport
end
end CFMPPhysicalCarrierTransport
