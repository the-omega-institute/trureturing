/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATSparseBoardMatchings
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATSparseBoardMatchings
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A board containing at most three quarters of the cells carries at most (64/75) to the floor of n/16 times n factorial permutations, by counting allowed assignments on low-degree columns and their completions. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATSignatureSupport

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATSparseBoardMatchings
set_option autoImplicit false

open Finset Equiv KleinOctantSATBalancedCellPacking KleinOctantSATMatchingCutSignature
variable {n : ℕ}

def column (H : Finset (Cell n)) (j : Fin n) := univ.filter fun i => (i,j)∈H
def permutations (H : Finset (Cell n)) := univ.filter fun p : Permutation n => ∀ j,(p j,j)∈H

private theorem column_sum (H : Finset (Cell n)) : (∑ j,(column H j).card)=H.card := by
  rw [Finset.card_eq_sum_card_fiberwise (s:=H) (t:=univ) (f:=Prod.snd) (by simp)]
  apply sum_congr rfl
  intro j _
  let e : Fin n ↪ Cell n := ⟨fun i => (i,j),fun _ _ h => congrArg Prod.fst h⟩
  have eq : (column H j).map e=H.filter (fun p => p.2=j) := by
    ext ⟨i,k⟩
    constructor
    · intro h
      obtain ⟨r,hr,hp⟩ := mem_map.mp h
      change (r,j)=(i,k) at hp
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj hp
      exact mem_filter.mpr ⟨(mem_filter.mp hr).2,rfl⟩
    · intro h
      obtain ⟨inside,rfl⟩ := mem_filter.mp h
      exact mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,inside⟩,rfl⟩
  rw [←eq,card_map]

/-- At least floor(n/16) columns have degree at most floor(4n/5). -/
theorem thin_columns (H : Finset (Cell n)) (density : 4*H.card≤3*n*n) :
    ∃ S : Finset (Fin n),S.card=n/16 ∧ ∀ j∈S,(column H j).card≤4*n/5 := by
  let thin := univ.filter fun j => (column H j).card≤4*n/5
  have many : n/16≤thin.card := by
    by_contra! few
    have deg (j) (hj : j∈thinᶜ) : 4*n < 5*(column H j).card := by
      have outside := mem_compl.mp hj
      simp [thin] at outside
      omega
    have count : 15*n < 16*thinᶜ.card := by
      rw [card_compl,Fintype.card_fin]
      omega
    have low : thinᶜ.card*(4*n)≤5*H.card := calc
      _ = ∑ _ ∈ thinᶜ,4*n := by simp
      _ ≤ ∑ j ∈ thinᶜ,5*(column H j).card := sum_le_sum (fun j hj => (deg j hj).le)
      _ ≤ ∑ j,5*(column H j).card := sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
      _ = _ := by rw [←mul_sum,column_sum]
    have pos : 0<n := by omega
    have impossible := Nat.mul_lt_mul_of_pos_right count pos
    linarith only [impossible,low,density]
  obtain ⟨S,inc,sz⟩ := exists_subset_card_eq many
  exact ⟨S,sz,fun j hj => (mem_filter.mp (inc hj)).2⟩

private theorem completions (Z : Finset (Permutation n)) (S : Finset (Fin n))
    (u : ↥S → Fin n) :
    (Z.filter (fun p => (fun j : ↥S => p j)=u)).card ≤ (n-S.card).factorial := by
  classical
  let F := Z.filter fun p => (fun j : ↥S => p j)=u
  change F.card≤_
  by_cases empty : F=∅
  · simp [empty]
  obtain ⟨base,mem⟩ := nonempty_iff_ne_empty.mpr empty
  let rel : Permutation n ↪ Permutation n :=
    ⟨fun p => p.trans base.symm,fun p q h => Equiv.ext fun i => base.symm.injective (Equiv.congr_fun h i)⟩
  have inc : F.map rel⊆permsOfFinset Sᶜ := by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_map.mp hq
    apply mem_perms_of_finset_iff.mpr
    intro i moved
    apply mem_compl.mpr
    intro hi
    have agrees := congrFun ((mem_filter.mp hp).2.trans (mem_filter.mp mem).2.symm) (⟨i,hi⟩ : ↥S)
    apply moved
    change base.symm (p i)=i
    rw [show p i=base i from agrees,base.symm_apply_apply]
  simpa [card_perms_of_finset,card_compl] using card_le_card inc

theorem restricted_count (H : Finset (Cell n)) (S : Finset (Fin n)) (d : ℕ)
    (degree : ∀ j∈S,(column H j).card≤d) :
    (permutations H).card ≤ (n-S.card).factorial*d^S.card := by
  classical
  let choices := Fintype.piFinset fun j : ↥S => column H j
  let read (p : Permutation n) (j : ↥S) := p j
  have lands (p) (hp : p∈permutations H) : read p∈choices :=
    Fintype.mem_piFinset.mpr (fun j => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hp).2 j⟩)
  have le := card_le_mul_card_image_of_maps_to lands (n-S.card).factorial
    (fun f _ => completions (permutations H) S f)
  have cap : choices.card≤d^S.card := calc
    _ = ∏ j : ↥S,(column H j).card := Fintype.card_piFinset _
    _ ≤ ∏ _ : ↥S,d := Finset.prod_le_prod (fun j _ => degree j j.property)
    _ = _ := by simp
  exact le.trans (Nat.mul_le_mul_left _ cap)

theorem sparse_capacity (H : Finset (Cell n)) (density : 4*H.card≤3*n*n) :
    75^(n/16)*(permutations H).card ≤ 64^(n/16)*n.factorial := by
  let k := n/16
  obtain ⟨S,sz,degree⟩ := thin_columns H density
  have count := restricted_count H S _ degree
  rw [sz] at count
  have step : 75*(4*n/5) ≤ 64*(n+1-k) := by dsimp [k]; omega
  have power := Nat.pow_le_pow_left step k
  rw [mul_pow,mul_pow] at power
  have desc := Nat.pow_sub_le_descFactorial n k
  have kn : k≤n := by dsimp [k]; omega
  calc
    _ ≤ 75^k*((n-k).factorial*(4*n/5)^k) := Nat.mul_le_mul_left _ count
    _ = (n-k).factorial*(75^k*(4*n/5)^k) := by ring
    _ ≤ (n-k).factorial*(64^k*(n+1-k)^k) := Nat.mul_le_mul_left _ power
    _ ≤ (n-k).factorial*(64^k*n.descFactorial k) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ desc)
    _ = _ := by rw [←Nat.mul_left_comm, Nat.factorial_mul_descFactorial kn]


end D5.S3.Geometry.AngularReadouts.KleinOctantSATSparseBoardMatchings
