/- GID: D5/S3/Combinatorics/Probability/MarginalScaleHoles
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Probability/MarginalScaleHoles
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Exact numerical-semigroup saturation and unbounded lattice holes in sparse three-channel integer margins. -/
import D5.S3.Combinatorics.Probability.FixedAlphabetMarkov
open scoped BigOperators
namespace D5.S3.Combinatorics.Probability.MarginalScaleHoles
open D5.S3.Combinatorics.Probability.FixedAlphabetMarkov
abbrev Carrier (l : ℕ) := Cell 1 l

def uniform (l : ℕ) (m : ℤ) (x : Carrier l → ℤ) : Prop :=
  (∀ a, marginal first x a = m) ∧ (∀ a, marginal second x a = m)

def binary (l : ℕ) (p : Carrier l) : Bool :=
  p.2.2 && (p.1 == 0 || p.2.1 != 0)

def table (l : ℕ) (m a b : ℤ) : Carrier l → ℤ :=
  fun p => let t := if p.1 = 0 then a else b
           if p.2.2 then t else m-t

private theorem uniform_table (l : ℕ) (m a b : ℤ) : uniform l m (table l m a b) := by
  constructor
  · intro q; rcases q with ⟨i,k⟩
    rw [first_marginal]
    simp [table]
  · intro q; rcases q with ⟨i,k⟩
    have hn : Function.Surjective (@nxt l) := by
      intro k
      by_cases h : k.val = 0
      · refine ⟨Fin.last l,?_⟩
        apply Fin.ext
        simp [nxt,h]
      · refine ⟨⟨k.val-1,by omega⟩,?_⟩
        apply Fin.ext
        simp [nxt, show k.val-1+1=k.val by omega,Nat.mod_eq_of_lt k.isLt]
    obtain ⟨k',rfl⟩ := hn k
    rw [second_marginal]
    simp [table]

private theorem uniform_repr {l : ℕ} {m : ℤ} (x : Carrier l → ℤ)
    (h : uniform l m x) : x = table l m (x (0,0,true)) (x (1,0,true)) := by
  let d := fun p : Carrier l => x p - table l m 0 0 p
  have hr : RowZero d := by
    intro i k
    have H := h.1 (i,k)
    rw [first_marginal] at H
    simp [d,table]
    omega
  have hc : ColZero d := by
    intro i k
    have H := h.2 (i,nxt k)
    rw [second_marginal] at H
    simp [d,table]
    omega
  have ht (i : Fin 2) (k : Local l) : x (i,k,true) = x (i,0,true) := by
    simpa [d,table] using cyclic_constant d hr hc i k
  funext p
  rcases p with ⟨i,k,v⟩
  have H := h.1 (i,k)
  rw [first_marginal] at H
  have hi : i = 0 ∨ i = 1 := by
    have hv := i.isLt
    by_cases h0 : i.val = 0
    · exact Or.inl (Fin.ext h0)
    · exact Or.inr (Fin.ext (show i.val = 1 by omega))
  have hh := ht i k
  rcases hi with rfl | rfl <;> cases v <;> simp [table] <;> omega

private theorem binary_table (l : ℕ) (m a b : ℤ) :
    marginal (binary l) (table l m a b) true = (l+1 : ℤ)*a + l*b := by
  classical
  unfold marginal
  simp only [Fintype.sum_prod_type, Fintype.sum_bool,binary, Bool.false_and, Bool.false_eq_true,
    ite_false, Bool.true_and, Bool.or_eq_true, beq_iff_eq, bne_iff_ne, table, ite_true,
    add_zero]
  rw [Fin.sum_univ_two]
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  simp only [h10, true_or, false_or, ite_true, ite_false,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
  have H : (∑ k : Local l, if k ≠ 0 then b else 0) = l*b := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ (0 : Local l))]
    have he : (∑ k ∈ (Finset.univ : Finset (Local l)).erase 0,
        if k ≠ 0 then b else 0) = ∑ _k ∈ (Finset.univ : Finset (Local l)).erase 0, b := by
      apply Finset.sum_congr rfl
      intro k hk
      simp [(Finset.mem_erase.mp hk).1]
    rw [he]
    simp
  rw [H]

theorem total_table (l : ℕ) (m a b : ℤ) :
    (∑ p : Carrier l, table l m a b p) = 2*(l+1 : ℤ)*m := by
  simp [Fintype.sum_prod_type, table, mul_assoc]

private theorem binary_total (l : ℕ) (x : Carrier l → ℤ) :
    marginal (binary l) x false + marginal (binary l) x true = ∑ p, x p := by
  classical
  unfold marginal
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  cases binary l p <;> simp

def Target (l : ℕ) (m : ℤ) (x : Carrier l → ℤ) : Prop :=
  uniform l m x ∧ marginal (binary l) x true = m ∧
    marginal (binary l) x false = (2*(l+1 : ℤ)-1)*m

private theorem target_table (l : ℕ) (m a b : ℤ) (hb : (l+1 : ℤ)*a + l*b = m) :
    Target l m (table l m a b) := by
  refine ⟨uniform_table l m a b, (binary_table l m a b).trans hb, ?_⟩
  have h := binary_total l (table l m a b)
  rw [total_table, binary_table, hb] at h
  rw [sub_mul, one_mul]
  omega

private theorem signed_target (l : ℕ) : Target l 1 (table l 1 1 (-1)) := by
  apply target_table
  ring

theorem strictly_positive_multiple (l : ℕ) (hl : 1 ≤ l) :
    Target l (2*(l:ℤ)+1) (table l (2*(l:ℤ)+1) 1 1) ∧
      ∀ p, 0 < table l (2*(l:ℤ)+1) 1 1 p := by
  constructor
  · apply target_table
    ring
  · intro p
    rcases p with ⟨i,k,b⟩
    cases b <;> simp [table]
    omega

private theorem saturation_lower {l : ℕ} (hl : 1 ≤ l) {m : ℤ} (hm : 0 < m)
    (x : Carrier l → ℤ) (hx : Target l m x) (hn : ∀ p, 0 ≤ x p) :
    (l:ℤ) ≤ m := by
  have HE := uniform_repr x hx.1
  let a := x (0,0,true)
  let b := x (1,0,true)
  have ha : 0 ≤ a := hn _
  have hb : 0 ≤ b := hn _
  have HE' : x = table l m a b := HE
  have ht := hx.2.1
  rw [HE',binary_table] at ht
  have hl' : (0:ℤ) ≤ l := by omega
  have hla : 0 ≤ (l+1:ℤ)*a := Int.mul_nonneg (by omega) ha
  have hlb : 0 ≤ (l:ℤ)*b := Int.mul_nonneg hl' hb
  by_cases h0 : a = 0
  · have hb1 : 1 ≤ b := by
      by_contra! h
      have hb0 : b = 0 := by omega
      simp [h0,hb0] at ht
      omega
    have h := Int.mul_le_mul_of_nonneg_left hb1 hl'
    rw [mul_one] at h
    omega
  · have ha1 : 1 ≤ a := by omega
    have h := Int.mul_le_mul_of_nonneg_left ha1 (show 0 ≤ (l+1:ℤ) by omega)
    rw [mul_one] at h
    omega

private theorem saturation_attained (l : ℕ) (hl : 1 ≤ l) :
    Target l l (table l l 0 1) ∧ ∀ p, 0 ≤ table l l 0 1 p := by
  constructor
  · apply target_table
    ring
  · rintro ⟨i,k,b⟩
    cases b <;> by_cases hi : i = 0 <;> simp [table,hi]
    omega

/-- All attainable scales of this fixed lattice target form exactly the
two-generator numerical semigroup, including scale zero. -/
theorem scaled_feasible_iff (l : ℕ) (hl : 1 ≤ l) (m : ℤ) :
    (∃ x, Target l m x ∧ ∀ p, 0 ≤ x p) ↔
    ∃ a b : ℤ, 0 ≤ a ∧ 0 ≤ b ∧ m = (l+1 : ℤ)*a + l*b := by
  constructor
  · rintro ⟨x,hx,hn⟩
    have ht := hx.2.1
    rw [uniform_repr x hx.1,binary_table] at ht
    exact ⟨x (0,0,true),x (1,0,true),hn _, hn _,ht.symm⟩
  · rintro ⟨a,b,ha,hb,hm⟩
    have hl1 : (1:ℤ) ≤ l := by omega
    have Ha := Int.mul_le_mul_of_nonneg_right (show (1:ℤ) ≤ l+1 by omega) ha
    have Hb := Int.mul_le_mul_of_nonneg_right hl1 hb
    rw [one_mul] at Ha Hb
    have ha' : a ≤ m := by omega
    have hb' : b ≤ m := by omega
    refine ⟨table l m a b, target_table l m a b hm.symm,?_⟩
    rintro ⟨i,k,v⟩
    by_cases hi : i = 0 <;> cases v <;> simp [table,hi,ha,hb,ha',hb']

/-- A true hole in the lattice generated by the incidence columns, not merely
a missing integer point outside that lattice. Its least positive scaling is l. -/
theorem exact_hole (l : ℕ) (hl : 2 ≤ l) :
    (∃ x, Target l 1 x) ∧
    (∃ x, Target l (2*(l:ℤ)+1) x ∧ ∀ p, 0 < x p) ∧
    (∀ m : ℤ, 0 < m → m < l → ¬ ∃ x, Target l m x ∧ ∀ p, 0 ≤ x p) ∧
    (∃ x, Target l l x ∧ ∀ p, 0 ≤ x p) := by
  refine ⟨⟨_,signed_target l⟩, ⟨_,strictly_positive_multiple l (by omega)⟩,
    ?_, ⟨_,saturation_attained l (by omega)⟩⟩
  rintro m hm hml ⟨x,hx,hx0⟩
  have h := saturation_lower (by omega : 1 ≤ l) hm x hx hx0
  omega

end D5.S3.Combinatorics.Probability.MarginalScaleHoles
