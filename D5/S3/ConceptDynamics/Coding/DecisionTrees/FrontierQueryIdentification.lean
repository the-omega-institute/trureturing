/- GID: D5/S3/ConceptDynamics/Coding/DecisionTrees/FrontierQueryIdentification
   generality: G
   mirror-B: D5/B/S3/ConceptDynamics/Coding/DecisionTrees/FrontierQueryIdentification
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact identification budgets for first-disagreement queries. -/

import D5.S1.Words.FoveatedFrontier
import D5.S3.ConceptDynamics.Experiment.PassiveAdaptiveTranscriptUpperBound
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

set_option autoImplicit false

open D5.S1.Words.FoveatedFrontier
open D5.S3.ConceptDynamics.Experiment.PassiveAdaptiveTranscriptUpperBound

namespace D5.S3.ConceptDynamics.Coding.DecisionTrees.FrontierQueryIdentification

open scoped Classical

/-- Words on an alphabet of size `q + 1` with `n` positions. -/
abbrev Word (q n : ℕ) := Fin n → Fin (q + 1)

variable {q n : ℕ}

def depth (focus word : Word q n) : Option (Fin n) :=
  match frontierProjection focus word with
  | .inl s => some s.1
  | .inr _ => none

private theorem depth_none (f w : Word q n) : depth f w = none ↔ w = f := by
  rw [← projection_focus_iff f w]
  unfold depth
  cases frontierProjection f w with
  | inl p => simp
  | inr p => cases p; simp

private theorem depth_some (f w : Word q n) (d : Fin n) :
    depth f w = some d ↔ w d ≠ f d ∧ ∀ i < d, w i = f i := by
  constructor
  · intro h
    unfold depth at h
    cases e : frontierProjection f w with
    | inr r => simp [e] at h
    | inl a =>
      rcases a with ⟨i,c,hc⟩
      simp only [e, Option.some.injEq] at h
      subst i
      obtain ⟨hw,hprev⟩ := (projection_peripheral_iff f w d c hc).mp e
      exact ⟨hw.symm ▸ hc,hprev⟩
  · rintro ⟨h,hprev⟩
    have e := (projection_peripheral_iff f w d (w d) h).mpr ⟨rfl,hprev⟩
    simp [depth,e]

/-- A peripheral response records exactly the word through its first disagreement. -/
theorem projection_peripheral_agreement_iff {f x y : Word q n}
    {d : Fin n} {c : Fin (q+1)} (hc : c ≠ f d)
    (h : frontierProjection f x = .inl ⟨d,c,hc⟩) :
    (frontierProjection f y = .inl ⟨d,c,hc⟩) ↔ ∀ i ≤ d, y i = x i := by
  obtain ⟨hd,hpre⟩ := (projection_peripheral_iff f x d c hc).mp h
  constructor
  · intro hy i hi
    obtain ⟨hd',hpre'⟩ := (projection_peripheral_iff f y d c hc).mp hy
    rcases lt_or_eq_of_le hi with hlt | rfl
    · exact (hpre' i hlt).trans (hpre i hlt).symm
    · exact hd'.trans hd.symm
  · intro hxy
    exact (projection_peripheral_iff f y d c hc).mpr
      ⟨(hxy d le_rfl).trans hd, fun i hi => (hxy i hi.le).trans (hpre i hi)⟩

def fullTable (S : Finset (Word q n)) (w : Word q n) :=
  fun f : S => frontierProjection f.val w

def depthTable (S : Finset (Word q n)) (w : Word q n) :=
  fun f : S => depth f.val w

def Covers (S : Finset (Word q (n+1))) : Prop :=
  ∀ p : Word q n, ∃ f ∈ S, Fin.init f = p

def AtMostOneMissing (S : Finset (Word q (n+1))) : Prop :=
  ∀ x y : Word q (n+1), Fin.init x = Fin.init y → x ∉ S → y ∉ S → x = y

private theorem last_of_init_eq {f x : Word q (n+1)} (hx : Fin.init f = Fin.init x)
    {d : Fin (n+1)} (hd : x d ≠ f d) : d = Fin.last n := by
  by_contra hn
  have lt : d.val < n := by
    have hl : d < Fin.last n := lt_of_le_of_ne (Fin.le_last d) hn
    exact hl
  let i : Fin n := ⟨d.val,lt⟩
  have hi : i.castSucc = d := rfl
  apply hd
  simpa only [Fin.init, hi] using (congrFun hx i).symm

private theorem full_shared_prefix {x y f : Word q (n+1)} (hx : Fin.init f = Fin.init x)
    (he : frontierProjection f x = frontierProjection f y) : x = y := by
  cases h : frontierProjection f x with
  | inr a =>
    cases a
    exact ((projection_focus_iff f x).mp h).trans ((projection_focus_iff f y).mp (he.symm.trans h)).symm
  | inl z =>
    rcases z with ⟨d,c,hc⟩
    obtain ⟨hd, hprev⟩ := (projection_peripheral_iff f x d c hc).mp h
    have hlast := last_of_init_eq hx (hd.symm ▸ hc)
    subst d
    obtain ⟨hdy, hprey⟩ := (projection_peripheral_iff f y _ c hc).mp (he.symm.trans h)
    funext i
    by_cases hi : i = Fin.last n
    · simpa only [hi] using hd.trans hdy.symm
    · have hlt : i < Fin.last n := lt_of_le_of_ne (Fin.le_last i) hi
      exact (hprev i hlt).trans (hprey i hlt).symm

private theorem same_projections_of_uncovered {f x y : Word q (n+1)}
    (hxy : Fin.init x = Fin.init y) (hfx : Fin.init f ≠ Fin.init x) :
    frontierProjection f x = frontierProjection f y := by
  cases h : frontierProjection f x with
  | inr z =>
    cases z
    exact False.elim (hfx (congrArg Fin.init ((projection_focus_iff f x).mp h)).symm)
  | inl z =>
    rcases z with ⟨d,c,hc⟩
    have hd : d < Fin.last n := by
      apply lt_of_le_of_ne (Fin.le_last d)
      intro hlast
      subst d
      apply hfx
      funext i
      exact ((projection_peripheral_iff f x _ c hc).mp h).2 i.castSucc
        (Fin.castSucc_lt_last i) |>.symm
    symm
    apply (projection_peripheral_agreement_iff hc h).mpr
    intro i hi
    let j : Fin n := ⟨i.val, lt_of_le_of_lt hi hd⟩
    have hj : j.castSucc = i := rfl
    simpa only [Fin.init,hj] using (congrFun hxy j).symm

theorem full_fixed_iff (hq : 0 < q) (S : Finset (Word q (n+1))) :
    Function.Injective (fullTable S) ↔ Covers S := by
  constructor
  · intro H p
    by_contra! h
    let c : Fin (q+1) := ⟨1,by omega⟩
    let x : Word q (n+1) := Fin.snoc p 0
    let y : Word q (n+1) := Fin.snoc p c
    have hd : fullTable S x = fullTable S y := by
      funext f
      exact same_projections_of_uncovered (by simp [x,y]) (by simpa [x] using h f.val f.property)
    have hlast := congrFun (H hd) (Fin.last n)
    have h0 : (0 : Fin (q+1)) = c := by simpa [x,y] using hlast
    cases Nat.zero_ne_one (congrArg Fin.val h0)
  · intro H x y he
    obtain ⟨f,hf,hp⟩ := H (Fin.init x)
    exact full_shared_prefix hp (congrFun he ⟨f,hf⟩)

theorem depth_fixed_iff (S : Finset (Word q (n+1))) :
    Function.Injective (depthTable S) ↔ AtMostOneMissing S := by
  have hleft (x y : Word q (n+1)) (h : depthTable S x = depthTable S y) (hf : x ∈ S) :
      x = y := by
    have he : depth x x = depth x y := congrFun h ⟨x,hf⟩
    rw [(depth_none x x).mpr rfl] at he
    exact ((depth_none x y).mp he.symm).symm
  constructor
  · intro H x y hp hx hy
    apply H
    funext f
    by_cases hfp : Fin.init f.val = Fin.init x
    · have hx' : x ≠ f.val := fun e => hx (e.symm ▸ f.property)
      have hy' : y ≠ f.val := fun e => hy (e.symm ▸ f.property)
      have last (z : Word q (n+1)) (hz : z ≠ f.val) (hp : Fin.init f.val = Fin.init z) :
          depth f.val z = some (Fin.last n) := by
        cases hd : depth f.val z with
        | none => exact False.elim (hz ((depth_none _ _).mp hd))
        | some d => rw [last_of_init_eq hp ((depth_some _ _ _).mp hd).1]
      exact (last x hx' hfp).trans (last y hy' (hfp.trans hp)).symm
    · change depth f.val x = depth f.val y
      have hp' : frontierProjection f.val x = frontierProjection f.val y :=
        same_projections_of_uncovered hp hfp
      simp only [depth, hp']
  · intro H x y he
    by_cases hq : 0 < q
    swap
    · have hq0 : q = 0 := by omega
      subst q
      funext i
      apply Fin.ext
      have hx := (x i).isLt
      have hy := (y i).isLt
      omega
    by_cases hx : x ∈ S
    · exact hleft x y he hx
    by_cases hy : y ∈ S
    · exact (hleft y x he.symm hy).symm
    apply H x y _ hx hy
    let c : Fin (q+1) := ⟨1,by omega⟩
    let a := if x (Fin.last n) = 0 then c else 0
    have hc0 : c ≠ 0 := by
      intro h
      exact Nat.one_ne_zero (congrArg Fin.val h)
    have ha : a ≠ x (Fin.last n) := by
      by_cases h : x (Fin.last n) = 0
      · simpa [a,h] using hc0
      · simp only [a, h, ite_false]
        exact fun hx => h hx.symm
    let f : Word q (n+1) := Fin.snoc (Fin.init x) a
    have hfpre : Fin.init f = Fin.init x := Fin.init_snoc _ _
    have hne : f ≠ x := by
      intro hh
      exact ha (by simpa [f] using congrFun hh (Fin.last n))
    have hf : f ∈ S := by by_contra h; exact (hne (H f x hfpre h hx))
    have hfx : depth f x = some (Fin.last n) := by
      cases h : depth f x with
      | none => exact False.elim (hne ((depth_none f x).mp h).symm)
      | some d => rw [last_of_init_eq hfpre ((depth_some _ _ _).mp h).1]
    have hfy : depth f y = some (Fin.last n) := (congrFun he ⟨f,hf⟩).symm.trans hfx
    funext i
    exact (congrFun hfpre i).symm.trans (((depth_some f y _).mp hfy).2 _ (Fin.castSucc_lt_last i)).symm


private theorem card_prefixes (q n : ℕ) :
    (Finset.univ : Finset (Word q n)).card = (q+1)^n := by simp

private theorem fixed_full_positive_length (hq : 0 < q) (m : ℕ) :
    (∃ S : Finset (Word q (n+1)), S.card ≤ m ∧ Function.Injective (fullTable S)) ↔
      (q+1)^n ≤ m := by
  constructor
  · rintro ⟨S, hs, h⟩
    have hc := (full_fixed_iff hq S).mp h
    have he : S.image Fin.init = (Finset.univ : Finset (Word q n)) := by
      ext p
      simpa using hc p
    exact le_trans (by rw [← card_prefixes, ← he]; exact Finset.card_image_le) hs
  · intro hm
    let f : Word q n → Word q (n+1) := fun p => Fin.snoc p 0
    have hi : Function.Injective f := fun _ _ h => by simpa [f] using congrArg Fin.init h
    let S := Finset.univ.image f
    refine ⟨S, ?_, (full_fixed_iff hq S).mpr ?_⟩
    · simpa [S, Finset.card_image_of_injective _ hi, card_prefixes] using hm
    · intro p
      exact ⟨f p, Finset.mem_image_of_mem _ (Finset.mem_univ p), Fin.init_snoc _ _⟩

private theorem missing_add (S : Finset (Word q (n+1))) :
    S.card + (Finset.univ \ S).card = (q+1)^(n+1) := by
  have hs := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
  rw [card_prefixes] at hs
  omega

private theorem fixed_depth_positive_length (m : ℕ) :
    (∃ S : Finset (Word q (n+1)), S.card ≤ m ∧ Function.Injective (depthTable S)) ↔
      q * (q+1)^n ≤ m := by
  constructor
  · rintro ⟨S,hs,h⟩
    have hc := (depth_fixed_iff S).mp h
    let M := Finset.univ \ S
    have hi : Set.InjOn Fin.init (M : Set (Word q (n+1))) := by
      intro x hx y hy he
      exact hc x y he (Finset.mem_sdiff.mp hx).2 (Finset.mem_sdiff.mp hy).2
    have he : (M.image Fin.init).card = M.card := Finset.card_image_iff.mpr hi
    have hM : M.card ≤ (q+1)^n := by
      rw [← he, ← card_prefixes]
      exact Finset.card_le_card (Finset.subset_univ _)
    have htot := missing_add S
    change S.card + M.card = _ at htot
    rw [pow_succ, Nat.mul_add, Nat.mul_one, Nat.mul_comm ((q+1)^n)] at htot
    omega
  · intro hm
    let f : Word q n → Word q (n+1) := fun p => Fin.snoc p 0
    let M := Finset.univ.image f
    let S := (Finset.univ : Finset (Word q (n+1))) \ M
    have hS : Finset.univ \ S = M := by
      ext x
      simp [S]
    have htot := missing_add S
    have hcard : M.card = (q+1)^n := by
      rw [show M = Finset.univ.image f from rfl,
        Finset.card_image_of_injective _ (Fin.snoc_left_injective 0), card_prefixes]
    rw [hS, hcard, pow_succ, Nat.mul_add, Nat.mul_one, Nat.mul_comm ((q+1)^n)] at htot
    refine ⟨S, by omega, (depth_fixed_iff S).mpr ?_⟩
    intro x y he hx hy
    have contain (z : Word q (n+1)) (hz : z ∉ S) : z ∈ M := by
      simpa [S] using hz
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (contain x hx)
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp (contain y hy)
    have h : i = j := by simpa [f] using he
    exact congrArg f h

private theorem word_eq_of_degenerate {q n : ℕ} (h : q = 0 ∨ n = 0)
    (x y : Word q n) : x = y := by
  rcases h with rfl | rfl
  · funext i
    apply Fin.ext
    have hx := (x i).isLt
    have hy := (y i).isLt
    omega
  · funext i
    exact Fin.elim0 i

/-- The minimum fixed budget with full responses, including unique-word cases. -/
theorem fixed_full_budget (q n m : ℕ) :
    (∃ S : Finset (Word q n), S.card ≤ m ∧ Function.Injective (fullTable S)) ↔
      (if q = 0 ∨ n = 0 then 0 else (q+1)^(n-1)) ≤ m := by
  by_cases he : q = 0 ∨ n = 0
  · simp only [ite_eq_left he]
    exact ⟨fun _ => Nat.zero_le _, fun _ =>
      ⟨∅, Nat.zero_le _, fun x y _ => word_eq_of_degenerate he x y⟩⟩
  · cases n with
    | zero => exact (he (.inr rfl)).elim
    | succ n =>
      rw [ite_eq_right he, Nat.succ_sub_one]
      exact fixed_full_positive_length (Nat.pos_of_ne_zero (fun h => he (.inl h))) m

/-- The minimum fixed budget with depths alone, including the empty word. -/
theorem fixed_depth_budget (q n m : ℕ) :
    (∃ S : Finset (Word q n), S.card ≤ m ∧ Function.Injective (depthTable S)) ↔
      (if n = 0 then 0 else q * (q+1)^(n-1)) ≤ m := by
  cases n with
  | zero =>
    change _ ↔ 0 ≤ m
    exact ⟨fun _ => Nat.zero_le _, fun _ =>
      ⟨∅, Nat.zero_le _, fun x y _ => word_eq_of_degenerate (.inr rfl) x y⟩⟩
  | succ n =>
    rw [ite_eq_right (Nat.succ_ne_zero n), Nat.succ_sub_one]
    exact fixed_depth_positive_length m

abbrev DepthProtocol (q n : ℕ) := PassiveProtocol (Word q n) (fun _ => Option (Fin n))

def depthRun (P : DepthProtocol q n) : Word q n → List (Sigma (fun _ : Word q n => Option (Fin n))) :=
  runPassiveProtocol depth P

abbrev Allowed (q n : ℕ) := Fin n → Finset (Fin (q+1))

private def compatible (C : Allowed q n) : Set (Word q n) :=
  {x | ∀ i, x i ∈ C i}

private def remaining (C : Allowed q n) : ℕ :=
  ∑ i, ((C i).card - 1)

private theorem remaining_zero_iff (C : Allowed q n) (hC : (compatible C).Nonempty) :
    remaining C = 0 ↔ (compatible C).Subsingleton := by
  constructor
  · intro h x hx y hy
    funext i
    have hcard : (C i).card ≤ 1 := by
      have h := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp h i
        (Finset.mem_univ i)
      omega
    exact Finset.card_le_one.mp hcard (x i) (hx i) (y i) (hy i)
  · intro h
    obtain ⟨x,hx⟩ := hC
    apply Finset.sum_eq_zero
    intro i _
    have hi : (C i).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro v hv w hw
      have hmember (a : Fin (q+1)) (ha : a ∈ C i) : Function.update x i a ∈ compatible C := by
        intro j
        by_cases hj : j = i
        · subst j; simpa using ha
        · simpa [Function.update_of_ne hj] using hx j
      simpa using congrFun (h (hmember v hv) (hmember w hw)) i
    omega

private def afterDepth (C : Allowed q n) (f : Word q n) (r : Option (Fin n)) : Allowed q n :=
  match r with
  | none => fun i => C i ∩ {f i}
  | some d => fun i =>
    if i < d then C i ∩ {f i} else if i = d then (C i).erase (f i) else C i

private theorem compatible_afterDepth (C : Allowed q n) (f : Word q n) (r : Option (Fin n)) :
    compatible (afterDepth C f r) = compatible C ∩ {x | depth f x = r} := by
  ext x
  cases r with
  | none =>
    simp only [compatible,afterDepth,Set.mem_ofPred_eq,Set.mem_inter_iff,
      Finset.mem_inter,Finset.mem_singleton,depth_none]
    exact ⟨fun h => ⟨fun i => (h i).1,funext fun i => (h i).2⟩,
      fun ⟨h,rfl⟩ i => ⟨h i,rfl⟩⟩
  | some d =>
    simp only [compatible,afterDepth,Set.mem_ofPred_eq,Set.mem_inter_iff,depth_some]
    constructor
    · intro h
      have atD := h d
      simp only [lt_irrefl,ite_false,ite_true,Finset.mem_erase] at atD
      refine ⟨fun i => ?_,atD.1,fun i hi => ?_⟩
      · have hh := h i
        by_cases hl : i < d
        · have hp : x i ∈ C i ∧ x i = f i := by simpa [hl] using hh
          exact hp.1
        · by_cases he : i = d
          · subst i; exact atD.2
          · simpa [hl,he] using hh
      · exact Finset.mem_singleton.mp ((Finset.mem_inter.mp (by simpa [hi] using h i)).2)
    · rintro ⟨hx,hd,he⟩ i
      by_cases hi : i < d
      · simpa only [hi,ite_true,Finset.mem_inter,Finset.mem_singleton] using ⟨hx i,he i hi⟩
      · by_cases hj : i = d
        · subst i; simpa using ⟨hd,hx d⟩
        · simp [hi,hj,hx i]

private theorem afterDepth_remaining_lt {C : Allowed q n} (f : Word q n)
    (hf : f ∈ compatible C) (r : Option (Fin n))
    (hC : (compatible (afterDepth C f r)).Nonempty) (hp : 0 < remaining C) :
    remaining (afterDepth C f r) < remaining C := by
  obtain ⟨x,hx⟩ := hC
  cases r with
  | none =>
    have h : remaining (afterDepth C f none) = 0 :=
      (remaining_zero_iff _ ⟨x,hx⟩).mpr (by
        rw [compatible_afterDepth]
        intro a ha b hb
        exact ((depth_none _ _).mp ha.2).trans ((depth_none _ _).mp hb.2).symm)
    rwa [h]
  | some d =>
    unfold remaining
    apply Finset.sum_lt_sum
    · intro i _
      apply Nat.sub_le_sub_right
      apply Finset.card_le_card
      by_cases hi : i < d
      · simp [afterDepth,hi,Finset.inter_subset_left]
      · by_cases hj : i = d
        · subst i; simp [afterDepth,Finset.erase_subset]
        · simp [afterDepth,hi,hj]
    · refine ⟨d,Finset.mem_univ _,?_⟩
      have hc : (afterDepth C f (some d) d).Nonempty := ⟨x d,hx d⟩
      simp only [afterDepth,lt_irrefl,ite_false,ite_true] at hc ⊢
      have he := Finset.card_erase_add_one (hf d)
      have hpos := Finset.card_pos.mpr hc
      omega

private theorem adverse_branch (C : Allowed q n) (f : Word q n)
    (hC : (compatible C).Nonempty) (hp : 0 < remaining C) :
    ∃ (r : Option (Fin n)) (B : Allowed q n), (compatible B).Nonempty ∧
      compatible B ⊆ compatible C ∩ {x | depth f x = r} ∧ remaining C ≤ remaining B + 1 := by
  classical
  let W : Finset (Fin n) := Finset.univ.filter fun i => f i ∉ C i ∨ 1 < (C i).card
  have hw : W.Nonempty := by
    by_contra hh
    have hz : remaining C = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      have hni : i ∉ W := fun hi => hh ⟨i,hi⟩
      have hh' : ¬1 < (C i).card := fun hi => hni (by simp [W,hi])
      omega
    omega
  let d := W.min' hw
  have hd : f d ∉ C d ∨ 1 < (C d).card := by simpa [W] using Finset.min'_mem W hw
  have prev (x : Word q n) (hx : x ∈ compatible C) (i : Fin n) (hi : i < d) : x i = f i := by
    have hn : i ∉ W := fun h => not_le_of_gt hi (Finset.min'_le W i h)
    have hni : f i ∈ C i ∧ (C i).card ≤ 1 := by simpa [W] using hn
    exact Finset.card_le_one.mp hni.2 _ (hx i) _ hni.1
  by_cases hf : f d ∈ C d
  · let B : Allowed q n := Function.update C d ((C d).erase (f d))
    have ha : compatible B ⊆ compatible C ∩ {x | depth f x = some d} := by
      intro x hx
      have hxC : x ∈ compatible C := by
        intro i
        by_cases hi : i = d
        · subst i; exact (Finset.mem_erase.mp (by simpa [B] using hx d)).2
        · simpa [B,Function.update_of_ne hi] using hx i
      have hxd : x d ≠ f d := (Finset.mem_erase.mp (by simpa [B] using hx d)).1
      exact ⟨hxC,(depth_some f x d).mpr ⟨hxd,prev x hxC⟩⟩
    have htwo : 1 < (C d).card := hd.resolve_left (not_not.mpr hf)
    have herase := Finset.card_erase_add_one hf
    have hpos : 0 < ((C d).erase (f d)).card := by omega
    obtain ⟨y,hy⟩ := Finset.card_pos.mp hpos
    obtain ⟨x,hx⟩ := hC
    have hB : (compatible B).Nonempty := by
      refine ⟨Function.update x d y, ?_⟩
      intro i
      by_cases hi : i = d
      · subst i; simpa [B] using hy
      · simpa [B,Function.update_of_ne hi] using hx i
    refine ⟨some d,B,hB,ha,?_⟩
    have hrest : (∑ i ∈ Finset.univ.erase d, ((C i).card-1)) =
        ∑ i ∈ Finset.univ.erase d, ((B i).card-1) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [show B i = C i from Function.update_of_ne (Finset.mem_erase.mp hi).1 _ _]
    unfold remaining
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ d),
      ← Finset.sum_erase_add Finset.univ (fun i => ((B i).card-1)) (Finset.mem_univ d),hrest]
    simp only [B,Function.update_self]
    omega
  · refine ⟨some d,C,hC,?_,Nat.le_succ _⟩
    exact fun x hx => ⟨hx,(depth_some f x d).mpr ⟨fun he => hf (he ▸ hx d),prev x hx⟩⟩

private theorem depth_lower (P : DepthProtocol q n) (C : Allowed q n) (hC : (compatible C).Nonempty)
    (b : ℕ) (hb : ∀ x ∈ compatible C, (depthRun P x).length ≤ b)
    (hi : Set.InjOn (depthRun P) (compatible C)) : remaining C ≤ b := by
  induction b generalizing P C with
  | zero =>
    apply le_of_eq
    apply (remaining_zero_iff C hC).mpr
    intro x hx y hy
    apply hi hx hy
    exact (List.length_eq_zero_iff.mp (Nat.le_zero.mp (hb x hx))).trans
      (List.length_eq_zero_iff.mp (Nat.le_zero.mp (hb y hy))).symm
  | succ b ih =>
    cases P with
    | stop =>
      have h0 := (remaining_zero_iff C hC).mpr (fun _ hx _ hy => hi hx hy rfl)
      omega
    | query f next =>
      by_cases hz : remaining C = 0
      · omega
      have hp : 0 < remaining C := by omega
      obtain ⟨r,B,hB,hs,hcost⟩ := adverse_branch C f hC hp
      have hb' : ∀ x ∈ compatible B, (depthRun (next r) x).length ≤ b := by
        intro x hx
        obtain ⟨hx,hr⟩ := hs hx
        change depth f x = r at hr
        simpa [depthRun,runPassiveProtocol,hr] using hb x hx
      have hi' : Set.InjOn (depthRun (next r)) (compatible B) := by
        intro x hx y hy he
        obtain ⟨hx,hrx⟩ := hs hx
        obtain ⟨hy,hry⟩ := hs hy
        change depth f x = r at hrx
        change depth f y = r at hry
        apply hi hx hy
        simpa [depthRun,runPassiveProtocol,hrx,hry] using he
      exact hcost.trans (Nat.add_le_add_right (ih (next r) B hB hb' hi') 1)

private theorem depth_upper (C : Allowed q n) (hC : (compatible C).Nonempty) (b : ℕ)
    (hb : remaining C ≤ b) :
    ∃ P : DepthProtocol q n, (∀ x ∈ compatible C, (depthRun P x).length ≤ b) ∧
      Set.InjOn (depthRun P) (compatible C) := by
  classical
  induction b generalizing C with
  | zero =>
    exact ⟨.stop,fun _ _ => Nat.zero_le _,fun _ hx _ hy _ =>
      (remaining_zero_iff C hC).mp (Nat.le_zero.mp hb) hx hy⟩
  | succ b ih =>
    by_cases hz : remaining C = 0
    · exact ⟨.stop,fun _ _ => Nat.zero_le _,fun _ hx _ hy _ =>
        (remaining_zero_iff C hC).mp hz hx hy⟩
    obtain ⟨f,hf⟩ := hC
    have hnext (r : Option (Fin n)) :
        ∃ P : DepthProtocol q n,
          (∀ x ∈ compatible (afterDepth C f r), (depthRun P x).length ≤ b) ∧
          Set.InjOn (depthRun P) (compatible (afterDepth C f r)) := by
      by_cases h : (compatible (afterDepth C f r)).Nonempty
      · have hp := afterDepth_remaining_lt f hf r h (by omega)
        exact ih _ h (by omega)
      · exact ⟨.stop,fun _ _ => Nat.zero_le _,fun x hx _ _ _ => (h ⟨x,hx⟩).elim⟩
    choose next hlen hinj using hnext
    refine ⟨.query f next, ?_, ?_⟩
    · intro x hx
      have h : x ∈ compatible (afterDepth C f (depth f x)) :=
        (compatible_afterDepth C f (depth f x)).symm ▸ ⟨hx,rfl⟩
      simpa [depthRun,runPassiveProtocol] using hlen (depth f x) x h
    · intro x hx y hy he
      have hs := List.cons.inj he
      have hre : depth f x = depth f y := congrArg (fun a : Sigma (fun _ : Word q n => Option (Fin n)) => a.2) hs.1
      have hx' : x ∈ compatible (afterDepth C f (depth f x)) :=
        (compatible_afterDepth C f (depth f x)).symm ▸ ⟨hx,rfl⟩
      have hy' : y ∈ compatible (afterDepth C f (depth f x)) :=
        (compatible_afterDepth C f (depth f x)).symm ▸ ⟨hy,hre.symm⟩
      apply hinj (depth f x) hx' hy'
      simpa only [depthRun, hre] using hs.2

theorem depth_adaptive_budget (q n b : ℕ) :
    (∃ P : DepthProtocol q n, (∀ x, (depthRun P x).length ≤ b) ∧
          Function.Injective (depthRun P)) ↔ q * n ≤ b := by
  let C : Allowed q n := fun _ => Finset.univ
  have hall (x : Word q n) : x ∈ compatible C := fun _ => Finset.mem_univ _
  have hC : (compatible C).Nonempty := ⟨fun _ => 0,hall _⟩
  have he : remaining C = q*n := by simp [remaining,C,Nat.mul_comm]
  constructor
  · rintro ⟨P,hb,hi⟩
    rw [← he]
    exact depth_lower P C hC b (fun x _ => hb x) (fun _ _ _ _ h => hi h)
  · intro h
    obtain ⟨P,hb,hi⟩ := depth_upper C hC b (he.symm ▸ h)
    exact ⟨P,fun x => hb x (hall x),fun x y h => hi (hall x) (hall y) h⟩

end D5.S3.ConceptDynamics.Coding.DecisionTrees.FrontierQueryIdentification
