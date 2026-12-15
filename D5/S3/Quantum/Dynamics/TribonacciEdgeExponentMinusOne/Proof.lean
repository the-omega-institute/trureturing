/- GID: D5/S3/Quantum/Dynamics/TribonacciEdgeExponentMinusOne/Proof
   generality: I
   mirror-B: D5/B/S3/Quantum/Dynamics/TribonacciEdgeExponentMinusOne/Proof
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The analytic bounds and compiled certificates exclude the given trace for every finite mixed Tribonacci edge word. -/

import D5.S3.Quantum.Dynamics.TribonacciEdgeExponentMinusOne.Analytic
import D5.S3.Quantum.Dynamics.TribonacciEdgeExponentMinusOne.Certificate4
import D5.S3.Quantum.Dynamics.TribonacciEdgeExponentMinusOne.Certificate6
import D5.S3.Quantum.Dynamics.TribonacciEdgeExponentMinusOne.Certificate8
import D5.S3.Quantum.Dynamics.TribonacciEdgeExponentMinusOne.Certificate10

namespace TribonacciEdgeMany
open TribonacciEdgeReplay
open TribonacciEdgePairBridge (runPairs flatten tr det rootPlus trace_threshold)

noncomputable def params (x : ℝ) (ps : List (Nat × Nat)) : List (ℝ × ℝ) :=
  ps.map (fun p => (TribonacciEdgePairBridge.u x p.1, TribonacciEdgePairBridge.u x p.2))

def toMat (P : RM) : Mat := ⟨P.a,P.b,P.c,P.d⟩

private theorem toMat_mul (P Q : RM) : toMat (P.mul Q) = (toMat P).mul (toMat Q) := rfl
private theorem toMat_pair (C u v : ℝ) :
    toMat ((TribonacciEdgePairBridge.A C u).mul (TribonacciEdgePairBridge.B C v)) =
      pair C u v := by
  unfold toMat RM.mul TribonacciEdgePairBridge.A TribonacciEdgePairBridge.B pair
  congr 1 <;> ring

private theorem runPairs_mat (x : ℝ) (ps : List (Nat × Nat)) :
    toMat (runPairs x ps) = pm (x/(1-x)) (params x ps) := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨n,m⟩ := p
    simp only [runPairs,params,List.map_cons,pm_cons]
    rw [toMat_mul,toMat_pair,ih]
    rfl

private theorem u_unit (x : ℝ) (h0 : 0 < x) (h1 : x < 1) (n : Nat) :
    0 ≤ TribonacciEdgePairBridge.u x n ∧ TribonacciEdgePairBridge.u x n < 1 := by
  by_cases hn : n=0
  · simp [TribonacciEdgePairBridge.u,hn]
  · simp only [TribonacciEdgePairBridge.u,hn,ite_false]
    exact ⟨(pow_pos h0 _).le,pow_lt_one₀ h0.le h1 hn⟩

private theorem params_in_box (x : ℝ) (h0 : 0 < x) (h1 : x < 1) (ps : List (Nat × Nat)) :
    ∀ p ∈ params x ps, ParamBox p := by
  intro p h
  obtain ⟨q,_,rfl⟩ := List.mem_map.mp h
  exact ⟨(u_unit x h0 h1 q.1).1,(u_unit x h0 h1 q.1).2,
    (u_unit x h0 h1 q.2).1,(u_unit x h0 h1 q.2).2⟩

private theorem char_sign (x : ℝ) (h0 : 0 < x) (h1 : x < 1) (hC : 1 < x/(1-x))
    (h : x^3 = 1-x-x^2) (ps : List (Nat × Nat)) :
    let z := (coeff (flatten ps)).eval x
    let r := (pm (x/(1-x)) (params x ps)).root
    ((0 < z) ↔ 1/x < r) ∧ ((z < 0) ↔ r < 1/x) ∧ ((z = 0) ↔ r = 1/x) := by
  let P := runPairs x ps
  have hp := nonnegative_products _ hC _ (params_in_box x h0 h1 ps)
  rw [← runPairs_mat] at hp
  change (toMat P).nonneg at hp
  have hd : det P ≤ 1 := by
    dsimp [P]
    rw [TribonacciEdgePairBridge.det_runPairs]
    split
    · norm_num
    · exact pow_le_one₀ h0.le h1.le
  have hb : 0 ≤ P.b := hp.2.1
  have hc : 0 ≤ P.c := hp.2.2.1
  have hdisc : 0 ≤ (P.a-P.d)^2+4*P.b*P.c :=
    add_nonneg (sq_nonneg _) (mul_nonneg (mul_nonneg (by norm_num) hb) hc)
  have ht : 1 < 1/x := (lt_div_iff₀ h0).mpr (by simpa using h1)
  have H := trace_threshold P (1/x) ht hd hdisc
  have he : det P/(1/x) = x*det P := by field_simp
  change (((0 < tr P - (1/x + det P/(1/x))) ↔ _) ∧ _) at H
  rw [he] at H
  dsimp only
  rw [TribonacciEdgePairBridge.eval_coeff_pair x h0.ne' h1.ne h, ← runPairs_mat]
  change ((0 < (2:ℝ)^((flatten ps).count 0)*(tr P-(1/x+x*det P))) ↔ 1/x < rootPlus P) ∧
    (((2:ℝ)^((flatten ps).count 0)*(tr P-(1/x+x*det P)) < 0) ↔ rootPlus P < 1/x) ∧
    ((((2:ℝ)^((flatten ps).count 0)*(tr P-(1/x+x*det P))) = 0) ↔ rootPlus P = 1/x)
  have hs : 0 < (2:ℝ)^((flatten ps).count 0) := pow_pos (by norm_num) _
  have hn (y : ℝ) : (2:ℝ)^((flatten ps).count 0)*y < 0 ↔ y < 0 := by
    constructor
    · intro hy
      apply lt_of_mul_lt_mul_left _ hs.le
      simpa using hy
    · intro hy
      simpa using mul_lt_mul_of_pos_left hy hs
  rw [mul_pos_iff_of_pos_left hs,hn,mul_eq_zero]
  simpa [hs.ne'] using H

end TribonacciEdgeMany

namespace TribonacciEdgeMany
open TribonacciEdgeReplay
open TribonacciEdgePairBridge (u flatten)

def PairPos (ps : List (Nat × Nat)) : Prop := ∀ p ∈ ps, 0 < p.1 ∧ 0 < p.2
def raised (k : Int) (n : Nat) : Nat := if k < 0 then n+1 else n

private theorem u_positive (x : ℝ) (hx : 0 < x) (n : Nat) (hn : 0 < n) :
    0 < u x n := by simp [u, hn.ne',pow_pos hx]
private theorem positive_params (x : ℝ) (h0 : 0 < x) (h1 : x < 1)
    (ps : List (Nat × Nat)) (hp : PairPos ps) :
    ∀ p ∈ params x ps, FiniteBox p := by
  intro p h
  obtain ⟨q,hq,rfl⟩ := List.mem_map.mp h
  obtain ⟨h1q,h2q⟩ := hp q hq
  exact ⟨u_positive x h0 _ h1q,(u_unit x h0 h1 q.1).2,
    u_positive x h0 _ h2q,(u_unit x h0 h1 q.2).2⟩

private theorem one_coord (x : ℝ) (h0 : 0 < x) (h1 : x < 1) (k : Int) (n : Nat)
    (hn : 0 < n) (h : Allows k n) :
    0 < k.natAbs ∧ 0 < raised k n ∧
    u x n ≤ u x k.natAbs ∧ u x (raised k n) ≤ u x n ∧
    u x k.toNat ≤ u x (raised k n) ∧
    (k < 0 → u x (raised k n) < u x n) := by
  by_cases hk : k < 0
  · have ha : (k.natAbs : Int) = -k := by
      rw [← Int.natAbs_neg]
      exact Int.natAbs_of_nonneg (by omega)
    have hb : -k ≤ (n : Int) := by simpa [Allows,hk] using h
    have hpa : 0 < k.natAbs := by omega
    have hpn : k.natAbs ≤ n := by omega
    have hle : x^n ≤ x^k.natAbs := by
      rcases hpn.eq_or_lt with he|he
      · rw [he]
      · exact (pow_lt_pow_right_of_lt_one₀ h0 h1 he).le
    have hr : x^(n+1) < x^n := pow_lt_pow_right_of_lt_one₀ h0 h1 (by omega)
    have ht : k.toNat = 0 := Int.toNat_of_nonpos hk.le
    have hnn : n+1 ≠ 0 := by omega
    simp only [raised,if_pos hk,u,hpa.ne',hn.ne',hnn,ite_false,ht,ite_true]
    exact ⟨hpa,by omega,hle,hr.le,(pow_pos h0 _).le,fun _ => hr⟩
  · have he : k = (n : Int) := by simpa [Allows,hk] using h
    have hab : k.natAbs = n := by
      have a : (k.natAbs : Int) = k := Int.natAbs_of_nonneg (by omega)
      omega
    have hto : k.toNat = n := by
      have a : (k.toNat : Int) = k := Int.toNat_of_nonneg (by omega)
      omega
    simp [raised,hk,hab,hto,hn]

structure BoxCorners (x : ℝ) (v : List Int) (ps : List (Nat × Nat)) : Type where
  lo : List (Nat × Nat)
  hi : List (Nat × Nat)
  up : List (Nat × Nat)
  hlo : flatten lo = v.map Int.natAbs
  hhi : flatten hi = v.map Int.toNat
  lo_pos : PairPos lo
  up_pos : PairPos up
  lo_rel : List.Forall₂ Fits (params x lo) (params x ps)
  up_rel : List.Forall₂ Fits (params x ps) (params x up)
  hi_rel : List.Forall₂ Fits (params x up) (params x hi)
  up_diff : v.any (· < 0) = true → params x ps ≠ params x up

private theorem box_corners (x : ℝ) (h0 : 0 < x) (h1 : x < 1) (ps : List (Nat × Nat)) (v : List Int)
    (hp : PairPos ps) (h : Inside v (flatten ps)) : Nonempty (BoxCorners x v ps) := by
  induction ps generalizing v with
  | nil =>
      cases h
      exact ⟨⟨[],[],[],rfl,rfl,by intro p; simp,by intro p; simp,.nil,.nil,.nil,by simp⟩⟩
  | cons p ps ih =>
      obtain ⟨n,m⟩ := p
      have hep := hp (n,m) (by simp)
      have hpt : PairPos ps := fun q hq => hp q (by simp [hq])
      change List.Forall₂ Allows v (n::m::flatten ps) at h
      cases h with
      | @cons k _ v _ hk hh =>
        cases hh with
        | @cons l _ w _ hl hh =>
          obtain ⟨B⟩ := ih w hpt hh
          obtain ⟨ak,bk,ck,dk,ek,fk⟩ := one_coord x h0 h1 k n hep.1 hk
          obtain ⟨al,bl,cl,dl,el,fl⟩ := one_coord x h0 h1 l m hep.2 hl
          refine ⟨⟨(k.natAbs,l.natAbs)::B.lo,(k.toNat,l.toNat)::B.hi,
            (raised k n, raised l m)::B.up, ?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
          · simp [flatten,B.hlo]
          · simp [flatten,B.hhi]
          · intro q hq
            rcases List.mem_cons.mp hq with rfl|hq
            · exact ⟨ak,al⟩
            · exact B.lo_pos q hq
          · intro q hq
            rcases List.mem_cons.mp hq with rfl|hq
            · exact ⟨bk,bl⟩
            · exact B.up_pos q hq
          · exact .cons ⟨ck,cl⟩ B.lo_rel
          · exact .cons ⟨dk,dl⟩ B.up_rel
          · exact .cons ⟨ek,el⟩ B.hi_rel
          · intro hb he
            have he' := List.cons.inj (show
              (u x n,u x m)::params x ps =
                (u x (raised k n),u x (raised l m))::params x B.up from he)
            simp only [List.any_cons,Bool.or_eq_true,decide_eq_true_eq] at hb
            rcases hb with hb|hb|hb
            · exact (ne_of_lt (fk hb)) (congrArg Prod.fst he'.1).symm
            · exact (ne_of_lt (fl hb)) (congrArg Prod.snd he'.1).symm
            · exact B.up_diff hb he'.2

end TribonacciEdgeMany

namespace TribonacciEdgeMany
open TribonacciEdgeReplay
open TribonacciEdgePairBridge (flatten)

noncomputable def pr (x : ℝ) (ps : List (Nat × Nat)) : ℝ :=
  (pm (x/(1-x)) (params x ps)).root

private theorem corner_roots (x : ℝ) (h0 : 0 < x) (h1 : x < 1) (hC : 1 < x/(1-x))
    (ps : List (Nat × Nat)) (hne : ps ≠ []) (hp : PairPos ps) (v : List Int) (B : BoxCorners x v ps) :
    pr x B.lo ≤ pr x ps ∧ pr x ps ≤ pr x B.hi ∧
      (v.any (· < 0) = true → pr x ps < pr x B.hi) := by
  have hlo : B.lo ≠ [] := by
    intro hh
    have h := B.lo_rel.length_eq
    simp [params,hh] at h
    exact hne (List.eq_nil_of_length_eq_zero h.symm)
  have hup : B.up ≠ [] := by
    intro hh
    have h := B.up_rel.length_eq
    simp [params,hh] at h
    exact hne h
  have hb₁ := weak_root_products _ hC _ _ (by simpa [params] using hlo) B.lo_rel
    (positive_params x h0 h1 B.lo B.lo_pos) (params_in_box x h0 h1 ps)
  have hb₂ := weak_root_products _ hC _ _ (by simpa [params] using hne) B.up_rel
    (positive_params x h0 h1 ps hp) (params_in_box x h0 h1 B.up)
  have hb₃ := weak_root_products _ hC _ _ (by simpa [params] using hup) B.hi_rel
    (positive_params x h0 h1 B.up B.up_pos) (params_in_box x h0 h1 B.hi)
  refine ⟨hb₁,hb₂.trans hb₃,?_⟩
  intro hh
  have hs := strict_root_products _ hC _ _ (by simpa [params] using hne) (by simpa [params] using hup) B.up_rel
    (positive_params x h0 h1 ps hp) (positive_params x h0 h1 B.up B.up_pos) (B.up_diff hh)
  exact hs.trans_le hb₃

private theorem scan_excludes_root (x : ℝ) (h0 : 0 < x) (h1 : x < 1) (hC : 1 < x/(1-x))
    (h : x^3 = 1-x-x^2) (fuel : Nat) (v : List Int) (hs : scan fuel v = true)
    (ps : List (Nat × Nat)) (hne : ps ≠ []) (hp : PairPos ps) (hv : Inside v (flatten ps)) :
    pr x ps ≠ 1/x := by
  let P (ns : List Nat) : Prop :=
    ∀ as : List (Nat × Nat), flatten as = ns → as ≠ [] → PairPos as → pr x as ≠ 1/x
  have hP := scan_sound P ?_ ?_ ?_ fuel v hs (flatten ps) hv
  exact hP ps rfl hne hp
  · intro w hpos ns hin as he hne' hp'
    rw [← he] at hin
    obtain ⟨B⟩ := box_corners x h0 h1 as w hp' hin
    rw [← B.hlo] at hpos
    have hs' := (signs_sound _ x h0.le h).1 hpos
    have hc := (char_sign x h0 h1 hC h B.lo).1.mp hs'
    exact (hc.trans_le (corner_roots x h0 h1 hC as hne' hp' w B).1).ne'
  · intro w hneg ns hin as he hne' hp'
    rw [← he] at hin
    obtain ⟨B⟩ := box_corners x h0 h1 as w hp' hin
    rw [← B.hhi] at hneg
    have hs' := (signs_sound _ x h0.le h).2.1 hneg
    have hc := (char_sign x h0 h1 hC h B.hi).2.1.mp hs'
    exact ((corner_roots x h0 h1 hC as hne' hp' w B).2.1.trans_lt hc).ne
  · intro w hzero hfree ns hin as he hne' hp'
    rw [← he] at hin
    obtain ⟨B⟩ := box_corners x h0 h1 as w hp' hin
    rw [← B.hhi] at hzero
    have hs' := (signs_sound _ x h0.le h).2.2 hzero
    have hc := (char_sign x h0 h1 hC h B.hi).2.2.mp hs'
    have hr := (corner_roots x h0 h1 hC as hne' hp' w B).2.2 hfree
    exact (hr.trans_eq hc).ne

private theorem inside_full_box (ps : List (Nat × Nat)) (hp : PairPos ps) :
    Inside (List.replicate (2*ps.length) (-1)) (flatten ps) := by
  induction ps with
  | nil => exact .nil
  | cons p ps ih =>
    obtain ⟨n,m⟩ := p
    have hp0 := hp (n,m) (by simp)
    rw [List.length_cons,show 2*(ps.length+1) = (2*ps.length+1)+1 by omega,
      List.replicate_succ,List.replicate_succ,flatten]
    exact .cons (by simp [Allows]; omega) (.cons (by simp [Allows]; omega)
      (ih (fun q hq => hp q (by simp [hq]))))

end TribonacciEdgeMany

open TribonacciEdgeCertificate
namespace TribonacciEdgeWord
open TribonacciEdgeMany
open TribonacciEdgeReplay (coeff scan)
open TribonacciEdgePairBridge (runPairs tr flatten)
set_option autoImplicit false

private theorem middle_runs (t : ℝ) (ht : 1 < t) (ht' : t < 2) (hc : t^3=t^2+t+1)
    (ps : List (Nat × Nat)) (hs : 2 ≤ ps.length) (hl : ps.length ≤ 5) (hp : PairPos ps) :
    trace (pairs ((expand ps).map (raw t))) ≠ 1/t + t^((expand ps).length+1) := by
  apply trace_exclusion_transfer t ht
  let x : ℝ := 1/t
  have ht0 : 0 < t := by linarith
  have ht1 : t-1 ≠ 0 := by linarith
  have hx0 : 0 < x := div_pos zero_lt_one ht0
  have hx1 : x < 1 := (div_lt_iff₀ ht0).mpr (by simpa using ht)
  have hCx : x/(1-x)=1/(t-1) := by
    dsimp [x]
    field_simp
    <;> ring
  have hC : 1 < x/(1-x) := by
    rw [hCx]
    exact (lt_div_iff₀ (sub_pos.mpr ht)).mpr (by linarith)
  have hc' : x^3=1-x-x^2 := by
    dsimp [x]
    field_simp
    nlinarith
  have htx : 1/x=t := by simp [x]
  have hcert : scan 128 (List.replicate (2*ps.length) (-1)) = true := by
    have hs' : ps.length=2 ∨ ps.length=3 ∨ ps.length=4 ∨ ps.length=5 := by omega
    rcases hs' with h|h|h|h
    · rw [h]; exact certificate_4_0
    · rw [h]; exact certificate_6_0
    · rw [h]; exact certificate_8_0
    · rw [h]; exact certificate_10_0
  have hne : ps ≠ [] := by intro hz; simp [hz] at hs
  have hroot := scan_excludes_root x hx0 hx1 hC hc' 128 _ hcert ps hne hp (inside_full_box ps hp)
  have hsign := char_sign x hx0 hx1 hC hc' ps
  have hparm : params x ps = ps.map (fun p => (x^p.1,x^p.2)) := by
    apply List.map_congr_left
    intro p hh
    obtain ⟨hn,hm⟩ := hp p hh
    simp [TribonacciEdgePairBridge.u,hn.ne',hm.ne']
  have hM : toMat (runPairs x ps) =
      pairs (ps.map (fun s => pair (1/(t-1)) ((1/t)^s.1) ((1/t)^s.2))) := by
    rw [runPairs_mat,hCx,hparm]
    simp [pm,List.map_map,Function.comp_def,x]
  dsimp only
  intro hbad
  rw [← hM] at hbad
  change tr (runPairs x ps) = t + TribonacciEdgePairBridge.det (runPairs x ps)/t at hbad
  have hd : x * TribonacciEdgePairBridge.det (runPairs x ps) =
      TribonacciEdgePairBridge.det (runPairs x ps)/t := by dsimp [x]; ring
  have hzero : (coeff (flatten ps)).eval x = 0 := by
    rw [TribonacciEdgePairBridge.eval_coeff_pair x hx0.ne' hx1.ne hc',htx,hd,hbad,sub_self,mul_zero]
  exact hroot (hsign.2.2.mp hzero)

theorem all_mixed_words (t : ℝ) (ht : 1 < t) (ht' : t < 2) (hc : t^3=t^2+t+1)
    (w : List Bool) (ha : false ∈ w) (hb : true ∈ w) :
    trace (pairs (w.map (raw t))) ≠ 1/t+t^(w.length+1) := by
  apply raw_trace_mixed_exclusion t _ w ha hb
  intro ps hne hp
  by_cases hh : 6 ≤ ps.length
  · exact raw_many_run_trace_exclusion t ht hc ps hh hp
  by_cases ho : ps.length = 1
  · obtain ⟨p,rfl⟩ := List.length_eq_one_iff.mp ho
    obtain ⟨i,j⟩ := p
    have hz := hp (i,j) (by simp)
    exact raw_two_run_trace_exclusion t ht ht' hc i j hz.1 hz.2
  have hpos : ps.length ≠ 0 := by simpa using hne
  exact middle_runs t ht ht' hc ps (by omega) (by omega) hp

end TribonacciEdgeWord
