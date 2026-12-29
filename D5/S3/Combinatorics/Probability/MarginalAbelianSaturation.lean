/- GID: D5/S3/Combinatorics/Probability/MarginalAbelianSaturation
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Probability/MarginalAbelianSaturation
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Arbitrary finite modular saturation constraints realized by literal sparse categorical incidence with actual signed lattice and nonnegative dilation witnesses. -/
import D5.S3.Combinatorics.Probability.FixedAlphabetMarkov
open scoped BigOperators
namespace D5.S3.Combinatorics.Probability.MarginalAbelianSaturation
open D5.S3.Combinatorics.Probability.FixedAlphabetMarkov

def blockTable (l : ℕ) (m a b : ℤ) (p : Cell 1 l) : ℤ :=
  let c := if p.1 = 0 then m else 0
  let v := if p.1 = 0 then a else b
  if p.2.2 then v else c-v

def blockTarget (l : ℕ) (m s : ℤ) (x : Cell 1 l → ℤ) : Prop :=
  (∀ i k, x (i,k,true)+x (i,k,false) = if i=0 then m else 0) ∧
  (∀ i k, x (i,nxt k,true)+x (i,k,false) = if i=0 then m else 0) ∧
  thirdMarg x ((0 : Fin 1).castSucc) = m*s

private theorem block_table_target (l : ℕ) (m s a b : ℤ)
    (h : (l+1:ℤ)*a-b=m*s) : blockTarget l m s (blockTable l m a b) := by
  refine ⟨?_,?_,?_⟩
  · intro i k; simp [blockTable]
  · intro i k; simp [blockTable]
  · rw [thirdMarg_nondefault]
    simp [blockTable]
    exact h

private theorem block_uniform_repr {l : ℕ} {m s : ℤ} (x : Cell 1 l → ℤ)
    (h : blockTarget l m s x) :
    x = blockTable l m (x (0,0,true)) (x (1,0,true)) := by
  let d := fun p : Cell 1 l => x p - blockTable l m 0 0 p
  have hr : RowZero d := by
    intro i k
    have H := h.1 i k
    simp [d,blockTable]
    omega
  have hc : ColZero d := by
    intro i k
    have H := h.2.1 i k
    simp [d,blockTable]
    omega
  have ht (i : Fin 2) (k : Local l) : x (i,k,true)=x (i,0,true) := by
    simpa [d,blockTable] using cyclic_constant d hr hc i k
  funext p
  rcases p with ⟨i,k,v⟩
  have H := h.1 i k
  have hi : i=0 ∨ i=1 := by
    have hv := i.isLt
    by_cases h0 : i.val=0
    · exact Or.inl (Fin.ext h0)
    · exact Or.inr (Fin.ext (show i.val=1 by omega))
  have hh := ht i k
  rcases hi with rfl|rfl <;> cases v <;> simp [blockTable] at H ⊢ <;> omega

theorem signed_lattice (l : ℕ) (s : ℤ) :
    blockTarget l 1 s (blockTable l 1 0 (-s)) := by
  apply block_table_target
  ring

theorem block_dvd_iff (l : ℕ) (s m : ℤ) (hm : 0 ≤ m)
    (hs : 0 ≤ s) (hs' : s ≤ (l+1 : ℤ)) :
    (∃ x, blockTarget l m s x ∧ ∀ p,0≤x p) ↔ (l+1:ℤ) ∣ m*s := by
  constructor
  · rintro ⟨x,h,hx⟩
    have hb := h.1 1 0
    have hb1 := hx (1,0,true)
    have hb2 := hx (1,0,false)
    simp at hb
    have H : x (1,0,true)=0 := by omega
    have ht := h.2.2
    rw [block_uniform_repr x h, H,thirdMarg_nondefault] at ht
    simp [blockTable] at ht
    exact ⟨x (0,0,true),ht.symm⟩
  · rintro ⟨a,ha⟩
    have hp : 0 < (l+1:ℤ) := by omega
    have hprod : 0 ≤ (l+1:ℤ)*a := ha.symm ▸ Int.mul_nonneg hm hs
    have ha0 : 0 ≤ a := by
      by_contra! hn
      have H := Int.mul_neg_of_pos_of_neg hp hn
      omega
    have H := Int.mul_le_mul_of_nonneg_left hs' hm
    have ha1 : a≤m := by
      by_contra! h
      have H' := Int.mul_lt_mul_of_pos_left h hp
      rw [← ha] at H'
      rw [mul_comm (l+1:ℤ) m] at H'
      omega
    refine ⟨blockTable l m a 0,block_table_target l m s a 0 (by omega),?_⟩
    rintro ⟨i,k,v⟩
    by_cases hi : i=0 <;> cases v <;> simp [blockTable,hi,ha0,ha1]

private theorem block_target_actual {l : ℕ} {m s : ℤ} (x : Cell 1 l → ℤ) :
    blockTarget l m s x ↔
      (∀ a : Fin 2 × Local l, marginal first x a = if a.1=0 then m else 0) ∧
      (∀ a : Fin 2 × Local l, marginal second x a = if a.1=0 then m else 0) ∧
      thirdMarg x ((0 : Fin 1).castSucc) = m*s := by
  have hn : Function.Surjective (@nxt l) := by
    intro k
    by_cases h : k.val=0
    · refine ⟨Fin.last l,?_⟩
      apply Fin.ext
      simp [nxt,h]
    · refine ⟨⟨k.val-1,by omega⟩,?_⟩
      apply Fin.ext
      simp [nxt, show k.val-1+1=k.val by omega,Nat.mod_eq_of_lt k.isLt]
  constructor
  · intro h
    refine ⟨?_,?_,h.2.2⟩
    · rintro ⟨i,k⟩; rw [first_marginal]; exact h.1 i k
    · rintro ⟨i,k⟩
      obtain ⟨k',rfl⟩ := hn k
      rw [second_marginal]; exact h.2.1 i k'
  · intro h
    refine ⟨?_,?_,h.2.2⟩
    · intro i k; rw [← first_marginal]; exact h.1 _
    · intro i k; rw [← second_marginal]; exact h.2.1 _

section Family
variable {I : Type*} [Fintype I] [DecidableEq I] (l : I → ℕ)
abbrev AllCell := Σ i, Cell 1 (l i)
abbrev Vertex := Σ i, Fin 2 × Local (l i)
def firstOwner (p : AllCell l) : Vertex l := ⟨p.1,first p.2⟩
def secondOwner (p : AllCell l) : Vertex l := ⟨p.1,second p.2⟩
def thirdOwner (p : AllCell l) : Option I := if third p.2=0 then some p.1 else none

private theorem sigma_marginal (f : ∀ i : I, Cell 1 (l i) → Fin 2 × Local (l i))
    (x : AllCell l → ℤ) (i : I) (a : Fin 2 × Local (l i)) :
    marginal (fun p : AllCell l => (⟨p.1,f p.1 p.2⟩ : Vertex l)) x ⟨i,a⟩ =
    marginal (f i) (fun p => x ⟨i,p⟩) a := by
  classical
  unfold marginal
  rw [Fintype.sum_sigma]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    apply Finset.sum_eq_zero
    intro p _
    have H : (⟨j,f j p⟩ : Vertex l) ≠ ⟨i,a⟩ := fun h => hj (congrArg Sigma.fst h)
    simp [H]
  · simp

private theorem sigma_third (x : AllCell l → ℤ) (i : I) :
    marginal (thirdOwner l) x (some i) =
      thirdMarg (fun p => x ⟨i,p⟩) ((0 : Fin 1).castSucc) := by
  classical
  unfold marginal thirdMarg
  rw [Fintype.sum_sigma]
  rw [Finset.sum_eq_single i]
  · apply Finset.sum_congr rfl
    intro p _
    by_cases h : third p=0 <;> simp [thirdOwner,h]
  · intro j _ hj
    apply Finset.sum_eq_zero
    intro p _
    simp [thirdOwner,hj]
  · simp

def actualTarget (s : I → ℤ) (m : ℤ) (x : AllCell l → ℤ) : Prop :=
  (∀ a : Vertex l, marginal (firstOwner l) x a = if a.2.1=0 then m else 0) ∧
  (∀ a : Vertex l, marginal (secondOwner l) x a = if a.2.1=0 then m else 0) ∧
  (∀ i : I, marginal (thirdOwner l) x (some i) = m*s i)

private theorem family_target_iff (s : I → ℤ) (m : ℤ) (x : AllCell l → ℤ) :
    actualTarget l s m x ↔ ∀ i, blockTarget (l i) m (s i) (fun p => x ⟨i,p⟩) := by
  simp only [actualTarget]
  constructor
  · intro h i
    apply (block_target_actual _).mpr
    refine ⟨?_,?_,?_⟩
    · intro a; rw [← sigma_marginal l (fun _ => first)]
      exact h.1 ⟨i,a⟩
    · intro a; rw [← sigma_marginal l (fun _ => second)]
      exact h.2.1 ⟨i,a⟩
    · rw [← sigma_third]; exact h.2.2 i
  · intro h
    refine ⟨?_,?_,?_⟩
    · rintro ⟨i,a⟩
      change marginal (fun p : AllCell l => (⟨p.1,first p.2⟩ : Vertex l)) x ⟨i,a⟩ = _
      rw [sigma_marginal l (fun _ => first)]
      exact ((block_target_actual _).mp (h i)).1 a
    · rintro ⟨i,a⟩
      change marginal (fun p : AllCell l => (⟨p.1,second p.2⟩ : Vertex l)) x ⟨i,a⟩ = _
      rw [sigma_marginal l (fun _ => second)]
      exact ((block_target_actual _).mp (h i)).2.1 a
    · intro i; rw [sigma_third]
      exact (h i).2.2

theorem actual_signed_family (s : I → ℤ) :
    ∃ x, actualTarget l s 1 x := by
  refine ⟨fun p => blockTable (l p.1) 1 0 (-s p.1) p.2,?_⟩
  apply (family_target_iff l _ _ _).mpr
  intro i
  exact signed_lattice _ _

theorem actual_family_divisibility (s : I → ℤ) (m : ℤ)
    (hm : 0 ≤ m) (hs : ∀ i,0≤s i) (hs' : ∀ i,s i≤(l i+1:ℤ)) :
    (∃ x, actualTarget l s m x ∧ ∀ p,0≤x p) ↔ ∀ i,(l i+1:ℤ) ∣ m*s i := by
  classical
  constructor
  · rintro ⟨x,h,hx⟩ i
    exact (block_dvd_iff _ _ _ hm (hs i) (hs' i)).mp
      ⟨_,(family_target_iff l _ _ _).mp h i,fun p => hx ⟨i,p⟩⟩
  · intro h
    have H (i : I) := (block_dvd_iff _ _ _ hm (hs i) (hs' i)).mpr (h i)
    choose x hx using H
    exact ⟨fun p => x p.1 p.2,(family_target_iff l _ _ _).mpr (fun i => (hx i).1),
      fun p => (hx p.1).2 p.2⟩

private theorem total_marginal {U V : Type*} [Fintype U] [Fintype V] [DecidableEq V]
    (f : U → V) (x : U → ℤ) : ∑ a, marginal f x a = ∑ p,x p := by
  classical
  unfold marginal
  rw [Finset.sum_comm]
  simp

theorem actual_default_margin (s : I → ℤ) (m : ℤ) (x : AllCell l → ℤ)
    (h : actualTarget l s m x) :
    marginal (thirdOwner l) x none = ∑ i, ((l i+1:ℤ)-s i)*m := by
  classical
  have htotal := total_marginal (firstOwner l) x
  simp_rw [h.1] at htotal
  rw [Fintype.sum_sigma] at htotal
  have hinner (i : I) :
      (∑ a : Fin 2 × Local (l i), if a.1=0 then m else 0) = (l i+1:ℤ)*m := by
    simp [Fintype.sum_prod_type]
  simp_rw [hinner] at htotal
  have hsum := total_marginal (thirdOwner l) x
  rw [Fintype.sum_option] at hsum
  simp_rw [h.2.2] at hsum
  rw [← htotal] at hsum
  simp_rw [sub_mul,Finset.sum_sub_distrib,mul_comm (s _) m]
  omega


theorem family_positive_multiple (s : I → ℤ)
    (hs : ∀ i,0≤s i) (hs' : ∀ i,s i≤(l i+1:ℤ)) :
    ∃ m : ℤ,0<m ∧ ∃ x,actualTarget l s m x ∧ ∀ p,0≤x p := by
  classical
  let m := ∏ i : I, (l i+1 : ℤ)
  have hm : 0 < m := by
    unfold m
    have H (S : Finset I) : 0 < ∏ i ∈ S, (l i+1 : ℤ) := by
      induction S using Finset.induction_on with
      | empty => simp
      | @insert i S hi ih =>
        rw [Finset.prod_insert hi]
        exact Int.mul_pos (by omega) ih
    exact H Finset.univ
  refine ⟨m,hm,(actual_family_divisibility l s m hm.le hs hs').mpr ?_⟩
  intro i
  exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem (fun i : I => (l i+1:ℤ))
    (Finset.mem_univ i)) _


end Family

end D5.S3.Combinatorics.Probability.MarginalAbelianSaturation
