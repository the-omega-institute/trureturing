/- GID: D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralCapPattern
   generality: I
   mirror-B: D5/B/S3/Combinatorics/FacialRandomEmbeddings/LiteralCapPattern
   mirror-E: none(waiver:original-physical-diamond-mark-inventory)
   anchors: []
   utility: none
   digest: Actual physical mark census yields the exchangeable labeled cap table on every retained-pin puncture. -/
import Mathlib.Algebra.BigOperators.Fin
import D5.S3.Combinatorics.FacialRandomEmbeddings.LiteralDiamondMarkInventory
import Mathlib.Tactic.FinCases
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

noncomputable section
namespace D5.S3.Combinatorics.FacialRandomEmbeddings.LiteralCapPattern

/-- Deficit coefficient after dividing out the common through weight 8.
The physical through inventory is 8 + 16 X^3 + 8 X^4 + 14 X^5. -/
def through : ℕ → ℕ → ℝ
  | 0, d => if d = 0 then 1 else 0
  | m+1, d => through m d + (if 3 ≤ d then 2*through m (d-3) else 0)
       + (if 4 ≤ d then through m (d-4) else 0)
       + (if 5 ≤ d then (7/4)*through m (d-5) else 0)

theorem through_small (m : ℕ) :
    through m 0 = 1 ∧ through m 1 = 0 ∧ through m 2 = 0 ∧
    through m 3 = 2*m ∧ through m 4 = m ∧ through m 5 = (7/4)*m ∧
    through m 6 = 2*(m:ℝ)*((m:ℝ)-1) ∧
    through m 7 = 2*(m:ℝ)*((m:ℝ)-1) ∧
    through m 10 = (m:ℝ)*((m:ℝ)-1)*(128*(m:ℝ)-158)/64 := by
  induction m with
  | zero => norm_num [through]
  | succ m ih =>
    rcases ih with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h10⟩
    simp only [through, h0,h1,h2,h3,h4,h5,h6,h7,h10, Nat.cast_succ]
    norm_num
    repeat' constructor
    all_goals ring

/-- A chosen cap contributes 18X^5. Multiplying the common normalized
free-site scale by 64 yields the integer weights used by the extension law. -/
def capWordWeight (m k : ℕ) : ℝ :=
  if 5*k ≤ 10 then 64*(9/4)^k*through (m-k) (10-5*k) else 0

theorem table_from_inventory (m : ℕ) (hm : 2 ≤ m) :
    capWordWeight m 0 = (m:ℝ)*((m:ℝ)-1)*(128*(m:ℝ)-158) ∧
    capWordWeight m 1 = 252*((m:ℝ)-1) ∧
    capWordWeight m 2 = 324 ∧ (∀ k ≥ 3, capWordWeight m k=0) := by
  have h1 : 1 ≤ m := by omega
  refine ⟨?_,?_,?_,?_⟩
  · norm_num [capWordWeight, (through_small m).2.2.2.2.2.2.2.2]
    ring
  · norm_num [capWordWeight, (through_small (m-1)).2.2.2.2.2.1]
    push_cast [Nat.cast_sub h1]
    ring
  · norm_num [capWordWeight, (through_small (m-2)).1]
  · intro k hk
    have h : ¬5*k ≤ 10 := by omega
    simp only [capWordWeight, ite_eq_right h]

#print axioms table_from_inventory
end D5.S3.Combinatorics.FacialRandomEmbeddings.LiteralCapPattern

namespace D5.S3.Combinatorics.FacialRandomEmbeddings.LiteralCapPattern

def shift (n : ℕ) (f : ℕ → ℝ) (d : ℕ) : ℝ :=
  if n ≤ d then f (d-n) else 0

theorem shift_shift (n k : ℕ) (f : ℕ → ℝ) :
    shift n (shift k f) = shift (n+k) f := by
  funext d
  by_cases h : n+k ≤ d
  · have hn : n≤d := by omega
    have hk : k≤d-n := by omega
    have he : d-n-k=d-(n+k) := by omega
    simp [shift,h,hn,hk,he]
  · by_cases hn : n≤d
    · have hk : ¬k≤d-n := by omega
      simp [shift,h,hn,hk]
    · simp [shift,h,hn]

def throughStep (f : ℕ → ℝ) (d : ℕ) : ℝ :=
  f d+2*shift 3 f d+shift 4 f d+(7/4)*shift 5 f d

theorem shift_smul (n : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    shift n (fun d => c*f d) = fun d => c*shift n f d := by
  funext d
  by_cases h : n ≤ d <;> simp [shift,h]

theorem step_smul (c : ℝ) (f : ℕ → ℝ) :
    throughStep (fun d => c*f d) = fun d => c*throughStep f d := by
  funext d
  simp only [throughStep, shift_smul]
  ring

theorem step_shift (n : ℕ) (f : ℕ → ℝ) :
    throughStep (shift n f) = shift n (throughStep f) := by
  funext d
  conv_lhs => simp only [throughStep,shift_shift]
  have h3 := congrFun (shift_shift n 3 f) d
  have h4 := congrFun (shift_shift n 4 f) d
  have h5 := congrFun (shift_shift n 5 f) d
  rw [Nat.add_comm n 3] at h3
  rw [Nat.add_comm n 4] at h4
  rw [Nat.add_comm n 5] at h5
  rw [←h3,←h4,←h5]
  by_cases hd : n≤d <;> simp only [shift,hd,ite_true,ite_false,throughStep,mul_zero,add_zero]

theorem through_succ (m : ℕ) : throughStep (through m) = through (m+1) := by
  funext d
  rw [through.eq_2]
  unfold throughStep shift
  by_cases h3 : 3≤d <;> by_cases h4 : 4≤d <;> by_cases h5 : 5≤d <;>
    simp [h3,h4,h5]

/-- The count operator for a literal *ordered* cap pattern. True sites are caps;
false sites are either of the two through return types. Each physical code
has the same original product weight, scaled by 8 per free site. -/
def orderedCount : List Bool → ℕ → ℝ
  | [] => through 0
  | false :: bs => throughStep (orderedCount bs)
  | true :: bs => fun d => (9/4) * shift 5 (orderedCount bs) d

theorem ordered_count_general (bs : List Bool) :
    orderedCount bs = fun d =>
      (9/4)^(bs.count true)*shift (5*bs.count true) (through (bs.count false)) d := by
  induction bs with
  | nil =>
    funext d
    simp [orderedCount,shift]
  | cons b bs ih =>
    cases b with
    | false =>
      rw [orderedCount,ih,step_smul,step_shift,through_succ]
      simp
    | true =>
      have hb : (true == false) = false := rfl
      simp only [orderedCount,ih,shift_smul,shift_shift,List.count_cons,beq_self_eq_true,
        hb,ite_true,ite_false]
      funext d
      have eq : 5+5*bs.count true=5*(bs.count true+1) := by omega
      rw [eq,pow_succ]
      simp
      ring

theorem count_false_add_true (bs : List Bool) :
    bs.count false+bs.count true=bs.length := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases b <;> simp [List.count_cons] <;> omega

theorem literal_ordered_table (bs : List Bool) (h : 2≤bs.length) :
    64 * orderedCount bs 10 =
      if bs.count true = 0 then (bs.length:ℝ)*((bs.length:ℝ)-1)*(128*(bs.length:ℝ)-158)
      else if bs.count true = 1 then 252*((bs.length:ℝ)-1)
      else if bs.count true = 2 then 324 else 0 := by
  have hcnt : bs.count false=bs.length-bs.count true := by
    have := count_false_add_true bs
    omega
  have E : 64 * orderedCount bs 10 = capWordWeight bs.length (bs.count true) := by
    rw [ordered_count_general]
    unfold capWordWeight shift
    rw [hcnt]
    by_cases hc : 5*bs.count true≤10 <;> simp [hc] <;> ring
  rw [E]
  obtain ⟨h0,h1,h2,h3⟩ := table_from_inventory bs.length h
  by_cases z : bs.count true=0
  · simp [z,h0]
  by_cases o : bs.count true=1
  · simp [z,o,h1]
  by_cases t : bs.count true=2
  · simp [z,o,t,h2]
  · simp [z,o,t,h3 (bs.count true) (by omega)]

#print axioms literal_ordered_table
end D5.S3.Combinatorics.FacialRandomEmbeddings.LiteralCapPattern

open scoped BigOperators
open DiamondExterior DiamondDirectedJoin DiamondLiteralPartition DiamondLiteralMarkTable
namespace D5.S3.Combinatorics.FacialRandomEmbeddings.LiteralCapPattern

/-- Number of the actual 64 center codes of the chosen return type and
physical deficit. We reverse the literal inventory's mark index. -/
noncomputable def physicalBand (w : Fin 64) (ws : List (Fin 64)) (t : Kind) (d : Fin 7) : ℕ :=
  open Classical in
  (Finset.univ.filter fun c : Fin 64 =>
     returnType c=t ∧ ownedMarkCount c (rawConsWord w ws)=d.rev.val).card

theorem physical_normalized_band (w : Fin 64) (ws : List (Fin 64))
    (h : caps ((w::ws).map returnType) ≠ 0) (b : Bool) (d : Fin 7) :
    (if b then (physicalBand w ws 2 d : ℝ)
     else (physicalBand w ws 0 d : ℝ)+(physicalBand w ws 1 d : ℝ))/8 =
    (if b then (![0,0,0,0,0,9/4,0] : Fin 7 → ℝ) d
     else (![1,0,0,2,1,7/4,0] : Fin 7 → ℝ) d) := by
  classical
  have record (t : Kind) : physicalBand w ws t d =
      (![![4,0,0,8,4,7,0],![4,0,0,8,4,7,0],![0,0,0,0,0,18,0]] :
        Kind → Fin 7 → Nat) t d := by
    unfold physicalBand
    have H := inventory_of_exterior t w ws d.rev
    dsimp only at H
    unfold encoded at H
    rw [if_neg h] at H
    fin_cases t <;> fin_cases d <;> exact H
  rw [record 0, record 1, record 2]
  cases b <;> fin_cases d <;> norm_num

/-- Independent original center-code choice at each labeled free site.
The site-specific exterior is any actual one with a retained pin. Dividing
by 8 per site selects a convenient common positive mass scale. -/
noncomputable def physicalPattern :
    List (Bool × Fin 64 × List (Fin 64)) → ℕ → ℝ
  | [] => through 0
  | (b,w,ws)::sites => fun x =>
      ∑ d : Fin 7,
        ((if b then (physicalBand w ws 2 d : ℝ)
          else (physicalBand w ws 0 d : ℝ)+(physicalBand w ws 1 d : ℝ))/8) *
        shift d.val (physicalPattern sites) x

/-- Original one-site physical fibers, not guessed weights, feed the complete
labeled product. Each exterior may depend on the full cyclic word: when
puncturing retains a pin the census is the same regardless of that exterior. -/
theorem physical_product_equals_ordered :
    ∀ sites : List (Bool × Fin 64 × List (Fin 64)),
    (∀ s ∈ sites, caps ((s.2.1::s.2.2).map returnType) ≠ 0) →
    physicalPattern sites = orderedCount (sites.map Prod.fst) := by
  intro sites
  induction sites with
  | nil => intro _; rfl
  | cons head rest ih =>
    rcases head with ⟨b,w,ws⟩
    intro hs
    have hp := hs (b,w,ws) (by simp)
    have htail := ih (fun s hm => hs s (by simp [hm]))
    funext x
    simp only [physicalPattern,List.map_cons,physical_normalized_band w ws hp,htail]
    cases b <;> simp [orderedCount, throughStep, Fin.sum_univ_succ, shift]
    all_goals
      simp only [show (2<x) = (3≤x) from rfl, show (3<x) = (4≤x) from rfl,
        show (4<x) = (5≤x) from rfl]
      try ring

theorem physical_ordered_table
    (sites : List (Bool × Fin 64 × List (Fin 64))) (hm : 2 ≤ sites.length)
    (hp : ∀ s ∈ sites, caps ((s.2.1::s.2.2).map returnType) ≠ 0) :
    64*physicalPattern sites 10 =
      (if (sites.map Prod.fst).count true = 0 then (sites.length:ℝ)*((sites.length:ℝ)-1)*(128*(sites.length:ℝ)-158)
      else if (sites.map Prod.fst).count true = 1 then 252*((sites.length:ℝ)-1)
      else if (sites.map Prod.fst).count true = 2 then 324 else 0) := by
  rw [physical_product_equals_ordered sites hp]
  have h := literal_ordered_table (sites.map Prod.fst) (by simpa using hm)
  simpa using h

#print axioms physical_product_equals_ordered
#print axioms physical_ordered_table
end D5.S3.Combinatorics.FacialRandomEmbeddings.LiteralCapPattern

namespace D5.S3.Combinatorics.FacialRandomEmbeddings.LiteralCapPattern

/-- One distinguished center removed from a cyclic word with at least two
cap sites leaves the guaranteed cap exterior; no cut or through-parity
special case needs to enter the product coefficient calculation. -/
theorem capped_puncture (left right : List (Fin 64)) (c : Fin 64)
    (h : 2≤caps ((left++c::right).map returnType)) :
    caps ((right++left).map returnType) ≠ 0 := by
  simp only [caps,List.map_append,List.map_cons,List.count_append,List.count_cons] at h ⊢
  split at h <;> omega

theorem physical_ordered_table_from_cuts
    (sites : List (Bool × Fin 64 × List (Fin 64))) (hm : 2 ≤ sites.length)
    (hcut : ∀ s ∈ sites, ∃ left right : List (Fin 64), ∃ c : Fin 64,
      right++left=s.2.1::s.2.2 ∧ 2≤caps ((left++c::right).map returnType)) :
    64*physicalPattern sites 10 =
      (if (sites.map Prod.fst).count true = 0 then (sites.length:ℝ)*((sites.length:ℝ)-1)*(128*(sites.length:ℝ)-158)
      else if (sites.map Prod.fst).count true = 1 then 252*((sites.length:ℝ)-1)
      else if (sites.map Prod.fst).count true = 2 then 324 else 0) := by
  apply physical_ordered_table sites hm
  intro s hs
  obtain ⟨left,right,c,e,h⟩ := hcut s hs
  rw [←e]
  exact capped_puncture left right c h

#print axioms physical_ordered_table_from_cuts
end D5.S3.Combinatorics.FacialRandomEmbeddings.LiteralCapPattern
