import NativeSlotReflection
namespace NativeSlotNoCancel
open Real NativeSlotCycle NativeSlotProjectedCorner NativeSlotIsolatedHit
open NativeSlotTripleBase NativeSlotReflection
noncomputable section


theorem telescope (s : Finset (Fin 18)) (i j m : Fin 18)
    (hi : i ∈ s) (hm : m ∈ s) (ij : i < j)
    (lo : ∀ k ∈ s, k ≠ i → j ≤ k) (up : ∀ k ∈ s, k ≤ m)
    (back : ∀ k ∈ s, j < k → (⟨i.val+k.val-j.val,by omega⟩ : Fin 18) ∈ s)
    (f : Fin 18 → ℝ) (r : ℝ)
    (step : ∀ a ∈ s, ∀ b ∈ s, b.val = a.val+(j.val-i.val) → f b = r*f a)
    (sep : |r*f m| < |f i|) :
    ∑ k ∈ s, f k ≠ 0 := by
  let g (k : Fin 18) : Fin 18 := ⟨i.val+k.val-j.val,by omega⟩
  have sub : (s.erase i).image g ⊆ s.erase m := by
    intro a ha
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨ne,h⟩ := Finset.mem_erase.mp hk
    have u := up k h
    have l := lo k h ne
    have v : (g k).val = i.val+k.val-j.val := rfl
    apply Finset.mem_erase.mpr
    refine ⟨by omega,?_⟩
    rcases l.eq_or_lt with e|e
    · rwa [show g k = i by apply Fin.ext; omega]
    exact back k h e
  have inj : Set.InjOn g ↑(s.erase i) := by
    intro a ha b hb e
    have x := lo a (Finset.mem_erase.mp ha).2 (Finset.mem_erase.mp ha).1
    have y := lo b (Finset.mem_erase.mp hb).2 (Finset.mem_erase.mp hb).1
    have z : i.val+a.val-j.val = i.val+b.val-j.val := congrArg Fin.val e
    omega
  have eq := Finset.eq_of_subset_of_card_le sub (by
    rw [Finset.card_image_of_injOn inj,Finset.card_erase_of_mem hi,Finset.card_erase_of_mem hm])
  have t : (∑ k ∈ s.erase i, f k) = r * ∑ k ∈ s.erase m, f k := by
    rw [← eq,Finset.sum_image inj,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k hk
    have l := lo k (Finset.mem_erase.mp hk).2 (Finset.mem_erase.mp hk).1
    have v : (g k).val = i.val+k.val-j.val := rfl
    exact step _ (Finset.mem_erase.mp (sub (Finset.mem_image_of_mem g hk))).2 _
      (Finset.mem_erase.mp hk).2 (by omega)
  intro zero
  rw [Finset.sum_erase_eq_sub hi,Finset.sum_erase_eq_sub hm,zero] at t
  exact sep.ne (congrArg abs (by linarith : r*f m = f i))

open Classical in
noncomputable def hits (y h : ℝ) := Finset.univ.filter (Hit y h)

theorem many (y h : ℝ) (pos : 0 < h) (size : 3 ≤ (hits y h).card) :
    projected y h ≠ 0 := by
  classical
  let s := hits y h
  have mem (k : Fin 18) : k ∈ s ↔ Hit y h k := by simp [s,hits]
  change 3 ≤ s.card at size
  have ns : s.Nonempty := Finset.card_pos.mp (by omega)
  let i := s.min' ns
  let m := s.max' ns
  have hi : i ∈ s := s.min'_mem ns
  have hm : m ∈ s := s.max'_mem ns
  have up (k) (hk : k ∈ s) : k ≤ m := s.le_max' k hk
  have card := Finset.card_erase_of_mem hi
  have nt : (s.erase i).Nonempty := Finset.card_pos.mp (by omega)
  let j := (s.erase i).min' nt
  have hj := Finset.mem_erase.mp (show j ∈ s.erase i from Finset.min'_mem _ nt)
  have lo (k) (hk : k ∈ s) (ne : k ≠ i) : j ≤ k :=
    Finset.min'_le _ _ (Finset.mem_erase.mpr ⟨ne,hk⟩)
  have ij : i < j := lt_of_le_of_ne (s.min'_le _ hj.2) (Ne.symm hj.1)
  have jm : j < m := by
    have z := Finset.card_erase_of_mem (show j ∈ s.erase i from Finset.min'_mem _ nt)
    obtain ⟨k,hk⟩ := Finset.card_pos.mp (show 0 < ((s.erase i).erase j).card by omega)
    obtain ⟨ne,r⟩ := Finset.mem_erase.mp hk
    obtain ⟨u,v⟩ := Finset.mem_erase.mp r
    exact lt_of_lt_of_le (lt_of_le_of_ne (lo k v u) (Ne.symm ne)) (up k v)
  obtain ⟨a,ha,pa⟩ := (mem i).mp hi
  obtain ⟨b,hb,pb⟩ := (mem j).mp hj.2
  obtain ⟨c,hc,pc⟩ := (mem m).mp hm
  have base := triple y h i j m ij jm a b c ha hb hc pa pb pc
  have massEq (k) (hk : k ∈ s) : mass (exp (y+k.val*h)) = log b.minFac := by
    obtain ⟨d,hd,pd⟩ := (mem k).mp hk
    have eq : d.minFac = b.minFac := by
      by_cases e : k = i
      · subst k
        have z : d = a := by exact_mod_cast hd.symm.trans ha
        rw [z]; exact base.1
      rcases (lo k hk e).eq_or_lt with l|l
      · subst k
        have z : d = b := by exact_mod_cast hd.symm.trans hb
        rw [z]
      exact (triple y h i j k ij l a b d ha hb hd pa pb pd).2
    unfold mass
    rw [hd,Nat.floor_natCast,ite_eq_left rfl,ArithmeticFunction.vonMangoldt_apply,ite_eq_left pd,eq]
  let n := j.val-i.val
  let r := (-1:ℝ)^n * exp (-(n*h)/2)
  have small : |r| < 1 := by
    have pn : 0 < n := Nat.sub_pos_of_lt ij
    simp only [r,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,abs_of_pos (exp_pos _)]
    rw [exp_lt_one_iff]
    have : 0 < (n:ℝ)*h := by positivity
    linarith
  have dec := decrease y h pos i m (ij.trans jm) a c ha hc pa pc (base.1.trans base.2.symm)
  unfold projected
  apply div_ne_zero _ (by norm_num)
  rw [show (∑ k : Fin 18, atom (y+k.val*h)*alt k) = ∑ k ∈ s, atom (y+k.val*h)*alt k by
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro k _ ne
    rw [not_ne_iff.mp (mt (support y h k).mp (mt (mem k).mpr ne)),zero_mul]]
  apply telescope s i j m hi hm ij lo up _ _ r
  · intro x hx z hz eq
    unfold atom alt
    rw [massEq x hx,massEq z hz,eq,pow_add,Nat.cast_add]
    change exp (-(y+((x.val:ℝ)+n)*h)/2)*_ * _ = _
    rw [show -(y+((x.val:ℝ)+n)*h)/2 = -(n*h)/2 + -(y+x.val*h)/2 by ring,exp_add]
    unfold r n
    ring
  · rw [abs_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) small.le) dec
  · intro k hk jk
    exact (mem _).mpr (reflect y h pos i j k ij jk ((mem _).mp hi)
      ((mem _).mp hj.2) ((mem _).mp hk))

theorem spectralCorner (rh : RiemannHypothesis) (y h : ℝ) (p : 0 < y) (q : 0 < h)
    (size : 3 ≤ (hits y h).card) :
    ¬ DifferentiableAt ℝ (fun t => NativeSlotHeightLaw.full t h) y :=
  mt (criterion rh y h p q.le).mp (many y h q size)

#print axioms spectralCorner
#print axioms many
end
end NativeSlotNoCancel
