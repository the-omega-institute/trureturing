/- GID: D5/S3/Combinatorics/Probability/CategoricalFareyScaleLowerBound
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Probability/CategoricalFareyScaleLowerBound
   mirror-E: none(waiver:analytic-farey-scale-obstruction)
   anchors: []
   utility: none
   digest: Analytic eight-interval Farey lower bound via repeated integer witnesses and three close divisors. -/
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
set_option autoImplicit false
open scoped BigOperators
namespace D5.S3.Combinatorics.Probability.CategoricalFareyScaleLowerBound

/-- Three distinct close divisors near the top of the denominator range
cannot all divide a scale of size at most three fifths of the square. -/
theorem three_close_divisors_obstruction (B m a b c : ℕ)
    (hB : 201≤B) (hm : 0<m) (hsmall : 5*m≤3*B*B)
    (ha : B-7≤a ∧ a<B) (hb : B-7≤b ∧ b<B) (hc : B-7≤c ∧ c<B)
    (hab : a≠b) (hac : a≠c) (hbc : b≠c)
    (hda : a∣m) (hdb : b∣m) (hdc : c∣m) : False := by
  have close_gcd (x y : ℕ) (hx : B-7≤x ∧ x<B) (hy : B-7≤y ∧ y<B) (hne : x≠y) :
      Nat.gcd x y≤6 := by
    rcases lt_or_gt_of_ne hne with hxy|hyx
    · exact (Nat.le_of_dvd (by omega : 0<y-x)
        (Nat.dvd_sub (Nat.gcd_dvd_right x y) (Nat.gcd_dvd_left x y))).trans (by omega)
    · exact (Nat.le_of_dvd (by omega : 0<x-y)
        (Nat.dvd_sub (Nat.gcd_dvd_left x y) (Nat.gcd_dvd_right x y))).trans (by omega)
  have gAB := close_gcd a b ha hb hab
  have gAC := close_gcd a c ha hc hac
  have gBC := close_gcd b c hb hc hbc
  let L := Nat.lcm a b
  let K := Nat.lcm L c
  have hLm : L∣m := Nat.lcm_dvd hda hdb
  have hKm : K∣m := Nat.lcm_dvd hLm hdc
  have hG : Nat.gcd L c ∣ Nat.gcd c (a*b) := Nat.dvd_gcd (Nat.gcd_dvd_right L c)
    ((Nat.gcd_dvd_left L c).trans (Nat.lcm_dvd_mul a b))
  have hGG : Nat.gcd c (a*b) ∣ Nat.gcd c a * Nat.gcd c b := by
    exact gcd_mul_dvd_mul_gcd c a b
  have hGpos : 0<Nat.gcd c a * Nat.gcd c b :=
    mul_pos (Nat.gcd_pos_of_pos_left a (by omega)) (Nat.gcd_pos_of_pos_left b (by omega))
  have gLC : Nat.gcd L c≤36 := by
    have H := Nat.le_of_dvd hGpos (hG.trans hGG)
    rw [Nat.gcd_comm c a,Nat.gcd_comm c b] at H
    exact H.trans (Nat.mul_le_mul gAC gBC)
  have hLC : L*c≤36*m := by
    rw [←Nat.gcd_mul_lcm L c]
    exact Nat.mul_le_mul gLC (Nat.le_of_dvd hm hKm)
  have hprod : a*b*c≤216*m := by
    rw [←Nat.gcd_mul_lcm a b,mul_assoc]
    calc
      Nat.gcd a b*(L*c) ≤ 6*(36*m) := Nat.mul_le_mul gAB hLC
      _ = 216*m := by ring
  have ha' : 9*B≤10*a := by omega
  have hb' : 9*B≤10*b := by omega
  have hc' : 9*B≤10*c := by omega
  have H := Nat.mul_le_mul (Nat.mul_le_mul ha' hb') hc'
  have hLo : 729*(B*B*B)≤1000*(a*b*c) := by nlinarith
  have hHi : 1000*(a*b*c)≤216000*m := by nlinarith
  have hM : 5*(729*(B*B*B))≤216000*(3*B*B) := by nlinarith
  have hCoeff : 3645*B>648000 := by omega
  have hStrict := Nat.mul_lt_mul_of_pos_right hCoeff (show 0<B*B by positivity)
  nlinarith

/-- Eight ordered interval witnesses in at most five consecutive integer
values force three distinct shared boundaries. -/
theorem three_repeated_neighbors (w : Fin 8→ℕ)
    (hmono : ∀ i : Fin 7, w i.castSucc≤w i.succ) (hspan : w 7≤w 0+4) :
    ∃ a b c : Fin 7, a≠b ∧ a≠c ∧ b≠c ∧
      w a.castSucc=w a.succ ∧ w b.castSucc=w b.succ ∧ w c.castSucc=w c.succ := by
  classical
  let p : Fin 7→Prop := fun i=>w i.castSucc=w i.succ
  let S := Finset.univ.filter p
  have hsum : (∑ i : Fin 7, (w i.succ - w i.castSucc))≤4 := by
    have H : (∑ i : Fin 7, (w i.succ - w i.castSucc)) + w 0=w 7 := by
      have H' (i : Fin 7) : w i.succ-w i.castSucc+w i.castSucc=w i.succ :=
        Nat.sub_add_cancel (hmono i)
      have hA := Finset.sum_congr rfl (fun i (_ : i∈Finset.univ)=>H' i)
      rw [Finset.sum_add_distrib] at hA
      have hB : (∑ i : Fin 8,w i)=w 0+∑ i : Fin 7,w i.succ := Fin.sum_univ_succ w
      have hC : (∑ i : Fin 8,w i)=(∑ i : Fin 7,w i.castSucc)+w 7 := Fin.sum_univ_castSucc w
      omega
    omega
  have hdiff : ∀ i : Fin 7, (if ¬p i then 1 else 0) ≤ w i.succ-w i.castSucc := by
    intro i
    by_cases hi : p i
    · simp [hi]
    · simp [hi]
      have HH := hmono i
      change w i.castSucc≠w i.succ at hi
      omega
  have hCard : (Finset.univ.filter (fun i=>¬p i)).card≤4 := by
    rw [Finset.card_filter]
    exact (Finset.sum_le_sum fun i _=>hdiff i).trans hsum
  have hAll := Finset.card_filter_add_card_filter_not (s:=Finset.univ) p
  have hS : 3≤S.card := by
    change (Finset.univ.filter p).card≥3
    simp at hAll
    omega
  obtain ⟨T,hT,hTC⟩ := Finset.exists_subset_card_eq hS
  obtain ⟨a,b,c,hab,hac,hbc,he⟩ := Finset.card_eq_three.mp hTC
  have haS : a∈S := hT (by simp [he])
  have hbS : b∈S := hT (by simp [he])
  have hcS : c∈S := hT (by simp [he])
  exact ⟨a,b,c,hab,hac,hbc,(Finset.mem_filter.mp haS).2,(Finset.mem_filter.mp hbS).2,
    (Finset.mem_filter.mp hcS).2⟩

/-- The eight actual adjacent reciprocal-denominator interval conditions,
which are necessary for meeting the Farey grid at B≥201, exclude every
positive scale at or below three fifths of B squared. No finite search. -/
theorem eight_interval_scale_lower_bound (B m : ℕ) (hB : 201≤B) (hm : 0<m)
    (h : ∀ i : Fin 8, ∃ k : ℕ, (B-(i.val+1))*k≤m ∧ m≤(B-i.val)*k) :
    3*B*B<5*m := by
  classical
  by_contra! hs
  choose w hw using h
  have hmono (i : Fin 7) : w i.castSucc≤w i.succ := by
    have H := (hw i.castSucc).1.trans (hw i.succ).2
    simp only [Fin.val_castSucc,Fin.val_succ] at H
    exact Nat.le_of_mul_le_mul_left H (by omega)
  have hu : (B-8)*w 7≤m := (hw 7).1
  have hl : m≤B*w 0 := by simpa using (hw 0).2
  have hspan : w 7≤w 0+4 := by
    by_contra! H
    have h1 := Nat.mul_le_mul_left B hu
    have h2 := Nat.mul_le_mul_left (B-8) hl
    have h3 := Nat.mul_le_mul_left (B*(B-8)) (show w 0+5≤w 7 by omega)
    have H4 : 5*(B*(B-8))≤8*m := by
      have H8 : B-8+8=B := by omega
      nlinarith
    have H5 : 25*(B*(B-8))≤24*B*B := by nlinarith
    have H6 : 24*B*B<25*(B*(B-8)) := by
      have hh : 24*B<25*(B-8) := by omega
      have hh' := Nat.mul_lt_mul_of_pos_left hh (show 0<B by omega)
      nlinarith
    exact (not_lt_of_ge H5) H6
  obtain ⟨a,b,c,hab,hac,hbc,ha,hb,hc⟩ := three_repeated_neighbors w hmono hspan
  let d : Fin 7→ℕ := fun i=>B-(i.val+1)
  have hd (i : Fin 7) (hi : w i.castSucc=w i.succ) : d i∣m := by
    have hL := (hw i.castSucc).1
    have hU := (hw i.succ).2
    simp only [Fin.val_castSucc,Fin.val_succ] at hL hU
    rw [←hi] at hU
    exact ⟨w i.castSucc,le_antisymm hU hL⟩
  have hRange (i : Fin 7) : B-7≤d i ∧ d i<B := by dsimp [d]; omega
  have hInj : Function.Injective d := by
    intro i j h
    apply Fin.ext
    dsimp [d] at h
    omega
  exact three_close_divisors_obstruction B m (d a) (d b) (d c) hB hm hs
    (hRange a) (hRange b) (hRange c) (fun H=>hab (hInj H)) (fun H=>hac (hInj H))
    (fun H=>hbc (hInj H)) (hd a ha) (hd b hb) (hd c hc)

#print axioms eight_interval_scale_lower_bound
#print axioms three_repeated_neighbors
#print axioms three_close_divisors_obstruction
end D5.S3.Combinatorics.Probability.CategoricalFareyScaleLowerBound
