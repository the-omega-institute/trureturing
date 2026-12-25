/- GID: D5/S3/Combinatorics/Permutations/BinaryRiseBound
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Permutations/BinaryRiseBound
   mirror-E: none(waiver:symbolic-finite-cycle-bound)
   anchors: [mathlib/module/Mathlib.GroupTheory.Perm.Cycle.Factors]
   utility: none
   digest: Sharp count of false-to-true edges on a selected subset of a finite permutation. -/

import Mathlib.GroupTheory.Perm.Cycle.Factors

/-! Boolean rises correspond to independent edge origins. The selected origins split into
closed cycles and maximal open runs. -/

set_option autoImplicit false

open Equiv Function Finset

namespace D5.S3.Combinatorics.Permutations.BinaryRiseBound

variable {I : Type*} [DecidableEq I]

/-- A directed edge whose source has label false and target has label true. -/
def Rising (p : Perm I) (b : I → Bool) (i : I) : Prop :=
  b i = false ∧ b (p i) = true

instance (p : Perm I) (b : I → Bool) (i : I) : Decidable (Rising p b i) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- Selected origins of directed rising edges. -/
def successes (p : Perm I) (S : Finset I) (b : I → Bool) : Finset I :=
  S.filter (Rising p b)

private def independent (p : Perm I) (T : Finset I) : Prop :=
  ∀ i ∈ T, p i ∉ T

omit [DecidableEq I] in
private theorem independent_feasible_iff (p : Perm I) (S T : Finset I) (h : T ⊆ S) :
    (∃ b : I → Bool, successes p S b = T) ↔ independent p T := by
  classical
  constructor
  · rintro ⟨b,hb⟩ i hi hj
    have h₁ : i ∈ successes p S b := hb.symm ▸ hi
    have h₂ : p i ∈ successes p S b := hb.symm ▸ hj
    exact Bool.false_ne_true
      (((Finset.mem_filter.mp h₂).2).1.symm.trans ((Finset.mem_filter.mp h₁).2).2)
  · intro hind
    refine ⟨fun i => if i ∈ T then false else true,?_⟩
    ext i
    by_cases hi : i ∈ T
    · simp [successes,Rising,hi,h hi,hind i hi]
    · simp [successes,Rising,hi]

omit [DecidableEq I] in
private theorem independent_iff_disjoint (p : Perm I) (T : Finset I) :
    independent p T ↔ Disjoint T (T.map p.toEmbedding) := by
  rw [Finset.disjoint_left]
  constructor
  · rintro h x hx h'
    obtain ⟨i,hi,rfl⟩ := Finset.mem_map.mp h'
    exact h i hi hx
  · intro h i hi hh
    exact h hh (Finset.mem_map.mpr ⟨i,hi,rfl⟩)

omit [DecidableEq I] in
/-- The prescribed origins can be the entire rising edge set precisely when they lie in
the selection and no origin is also a prescribed successor. -/
theorem feasible_iff (p : Perm I) (S T : Finset I) :
    (∃ b : I → Bool, successes p S b = T) ↔ T ⊆ S ∧ Disjoint T (T.map p.toEmbedding) := by
  constructor
  · rintro ⟨b,hb⟩
    have ht : T ⊆ S := by rw [← hb]; exact Finset.filter_subset _ _
    exact ⟨ht,(independent_iff_disjoint p T).mp
      ((independent_feasible_iff p S T ht).mp ⟨b,hb⟩)⟩
  · rintro ⟨ht,hd⟩
    exact (independent_feasible_iff p S T ht).mpr ((independent_iff_disjoint p T).mpr hd)

omit [DecidableEq I] in
private theorem independent_of_successes (p : Perm I) (S : Finset I) (b : I → Bool) :
    independent p (successes p S b) :=
  (independent_iff_disjoint p _).mpr ((feasible_iff p S _).mp ⟨b,rfl⟩).2

private theorem card_bound_of_closed (p : Perm I) (T U : Finset I)
    (hU : ∀ i ∈ U, p i ∈ U) (ht : T ⊆ U) (hi : independent p T) :
    T.card ≤ U.card / 2 := by
  have hm : T.map p.toEmbedding ⊆ U := by
    rintro x hx
    obtain ⟨i,hi',rfl⟩ := Finset.mem_map.mp hx
    exact hU i (ht hi')
  have hc := Finset.card_le_card (Finset.union_subset ht hm)
  rw [Finset.card_union_of_disjoint ((independent_iff_disjoint p T).mp hi),Finset.card_map] at hc
  omega

private theorem card_bound_of_one_exit (p : Perm I) (T U : Finset I) (e : I)
    (hU : ∀ i ∈ U, p i ∈ insert e U) (ht : T ⊆ U) (hi : independent p T) :
    T.card ≤ (U.card + 1) / 2 := by
  have hm : T.map p.toEmbedding ⊆ insert e U := by
    rintro x hx
    obtain ⟨i,hi',rfl⟩ := Finset.mem_map.mp hx
    exact hU i (ht hi')
  have hc := Finset.card_le_card
    (Finset.union_subset (fun i hi => Finset.mem_insert_of_mem (ht hi)) hm)
  rw [Finset.card_union_of_disjoint ((independent_iff_disjoint p T).mp hi),Finset.card_map] at hc
  have := Finset.card_insert_le e U
  omega

/-- The least forward exit time, with value zero when the entire orbit stays selected. -/
noncomputable def firstExit (p : Perm I) (S : Finset I) (a : I) : ℕ := by
  classical
  exact
    if h : ∃ n : ℕ, (p ^ n) a ∉ S then Nat.find h else 0

private theorem firstExit_spec (p : Perm I) (S : Finset I) (a : I)
    (h : ∃ n : ℕ, (p ^ n) a ∉ S) :
    (p ^ firstExit p S a) a ∉ S := by
  classical
  simpa only [firstExit, dite_eq_left h] using Nat.find_spec h

private theorem before_firstExit (p : Perm I) (S : Finset I) (a : I) {n : ℕ}
    (hn : n < firstExit p S a) : (p ^ n) a ∈ S := by
  classical
  have h : ∃ k : ℕ, (p ^ k) a ∉ S := by
    by_contra h
    simp [firstExit,h] at hn
  exact not_not.mp (Nat.find_min h (by simpa only [firstExit,dite_eq_left h] using hn))

/-- Selected points whose predecessors lie outside the selection. -/
def starts (p : Perm I) (S : Finset I) : Finset I :=
  S.filter fun a => p.symm a ∉ S

private theorem mem_starts (p : Perm I) (S : Finset I) (a : I) :
    a ∈ starts p S ↔ a ∈ S ∧ p.symm a ∉ S := Finset.mem_filter

/-- Forward iterates strictly before the first exit. -/
noncomputable def run (p : Perm I) (S : Finset I) (a : I) : Finset I :=
  (range (firstExit p S a)).image (fun n => (p ^ n) a)

private theorem run_subset (p : Perm I) (S : Finset I) (a : I) : run p S a ⊆ S := by
  rintro x hx
  obtain ⟨n,hn,rfl⟩ := Finset.mem_image.mp hx
  exact before_firstExit p S a (Finset.mem_range.mp hn)

omit [DecidableEq I] in
private theorem pow_add_apply (p : Perm I) (i j : ℕ) (x : I) :
    (p ^ (i + j)) x = (p ^ i) ((p ^ j) x) := by
  rw [pow_add,Equiv.Perm.mul_apply]

omit [DecidableEq I] in
private theorem cancel_power (p : Perm I) (a b : I) {i j : ℕ} (hle : i ≤ j)
    (he : (p ^ i) a = (p ^ j) b) : a = (p ^ (j-i)) b := by
  have he' := he
  rw [← Nat.add_sub_of_le hle, pow_add_apply] at he'
  exact (p ^ i).injective he'

omit [DecidableEq I] in
private theorem forward_exit_of_start [Fintype I] (p : Perm I) (S : Finset I) {a : I}
    (ha : p.symm a ∉ S) : ∃ n : ℕ, (p ^ n) a ∉ S := by
  refine ⟨orderOf p - 1, ?_⟩
  have he : (p ^ (orderOf p - 1)) a = p.symm a := by
    apply p.injective
    rw [p.apply_symm_apply, ← show (p ^ 1) ((p ^ (orderOf p - 1)) a) =
      p ((p ^ (orderOf p - 1)) a) by simp]
    rw [← pow_add_apply, show 1 + (orderOf p - 1) = orderOf p by have := orderOf_pos p; omega,
      pow_orderOf_eq_one]
    rfl
  rwa [he]

omit [DecidableEq I] in
private theorem before_predecessor (p : Perm I) (a : I) {n : ℕ} (hn : n > 0) :
    (p ^ (n-1)) a = p.symm ((p ^ n) a) := by
  apply p.injective
  rw [p.apply_symm_apply, ← show (p ^ 1) ((p ^ (n-1)) a) = p ((p ^ (n-1)) a) by simp,
    ← pow_add_apply, show 1 + (n-1) = n by omega]

private theorem steps_after_start (p : Perm I) (S : Finset I) {a b : I}
    (ha : p.symm a ∉ S) {j : ℕ} (hj : j < firstExit p S b)
    (he : a = (p ^ j) b) : j = 0 := by
  by_contra! h
  have hpre : (p ^ (j-1)) b = p.symm a := by rw [before_predecessor p b (by omega),← he]
  exact ha (hpre ▸ before_firstExit p S b (by omega))

private theorem equal_starts_of_meet (p : Perm I) (S : Finset I) {a b : I}
    (ha : p.symm a ∉ S) (hb : p.symm b ∉ S) {i j : ℕ}
    (hi : i < firstExit p S a) (hj : j < firstExit p S b)
    (he : (p ^ i) a = (p ^ j) b) : a = b := by
  rcases le_total i j with h | h
  · have hc := cancel_power p a b h he
    have hn := steps_after_start p S ha (show j-i < firstExit p S b by omega) hc
    simpa [hn] using hc
  · have hc := cancel_power p b a h he.symm
    have hn := steps_after_start p S hb (show i-j < firstExit p S a by omega) hc
    simpa [hn] using hc.symm

private theorem run_injOn (p : Perm I) (S : Finset I) {a : I} (ha : p.symm a ∉ S) :
    Set.InjOn (fun n : ℕ => (p ^ n) a) (Set.Iio (firstExit p S a)) := by
  intro i hi j hj he
  change i < firstExit p S a at hi
  change j < firstExit p S a at hj
  rcases le_total i j with h | h
  · have hc := steps_after_start p S ha (show j-i < firstExit p S a by omega) (cancel_power p a a h he)
    omega
  · have hc := steps_after_start p S ha (show i-j < firstExit p S a by omega) (cancel_power p a a h he.symm)
    omega

private theorem run_card (p : Perm I) (S : Finset I) {a : I} (ha : p.symm a ∉ S) :
    (run p S a).card = firstExit p S a := by
  rw [run,Finset.card_image_of_injOn,Finset.card_range]
  exact fun i hi j hj => run_injOn p S ha (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)

private theorem run_successor (p : Perm I) (S : Finset I) {a : I}
    {x : I} (hx : x ∈ run p S a) : p x ∈ insert ((p ^ firstExit p S a) a) (run p S a) := by
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
  have h := Finset.mem_range.mp hi
  have hi' : p ((p ^ i) a) = (p ^ (i+1)) a := by
    rw [pow_succ',Equiv.Perm.mul_apply]
  rw [hi']
  by_cases he : i+1 = firstExit p S a
  · simp [he]
  · exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨i+1,Finset.mem_range.mpr (by omega),rfl⟩)

private theorem run_successor_of_mem [Fintype I] (p : Perm I) (S : Finset I)
    {a : I} (ha : p.symm a ∉ S) {x : I} (hx : x ∈ run p S a) (h : p x ∈ S) :
    p x ∈ run p S a := by
  rcases Finset.mem_insert.mp (run_successor p S hx) with he | he
  · exact (firstExit_spec p S a (forward_exit_of_start p S ha) (he ▸ h)).elim
  · exact he

variable [Fintype I]

/-- The nontrivial cycle factors whose entire supports are selected. -/
def fullCycles (p : Perm I) (S : Finset I) : Finset (Perm I) :=
  p.cycleFactorsFinset.filter fun c => c.support ⊆ S

private theorem mem_full (p : Perm I) (S : Finset I) (c : Perm I) :
    c ∈ fullCycles p S ↔ c ∈ p.cycleFactorsFinset ∧ c.support ⊆ S := Finset.mem_filter

private theorem exists_factor (p : Perm I) {x : I} (hx : x ∈ p.support) :
    ∃ c ∈ p.cycleFactorsFinset, x ∈ c.support := by
  let c := p.cycleOf x
  have hc : c ∈ p.cycleFactorsFinset := Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr hx
  exact ⟨c,hc,(Equiv.Perm.eq_cycleOf_of_mem_cycleFactorsFinset_iff p c hc x).mp rfl⟩

omit [Fintype I] [DecidableEq I] in
private theorem orbit_inverse_closed (p : Perm I) (U : Finset I)
    (hc : p.IsCycleOn (↑U : Set I)) {x : I} (hx : x ∈ U) :
    p.symm x ∈ U := by
  exact hc.apply_mem_iff.mp (by simpa using hx)

omit [Fintype I] [DecidableEq I] in
private theorem outside_pow_inverse (p : Perm I) (U S : Finset I) (hcy : p.IsCycleOn (↑U : Set I))
    {x : I} (hx : x ∈ U) (hU : ¬ U ⊆ S) :
    ∃ n : ℕ, (p⁻¹ ^ n) x ∉ S := by
  obtain ⟨y,hy,hyn⟩ := Finset.not_subset.mp hU
  obtain ⟨n,hn,he⟩ := hcy.exists_pow_eq hy hx
  exact ⟨n,by rw [inv_pow,← he]; simpa using hyn⟩

private theorem first_backward_exit (p : Perm I) (S : Finset I)
    {x : I} (hx : x ∈ S) (hex : ∃ n : ℕ, (p⁻¹ ^ n) x ∉ S) :
    ∃ a ∈ starts p S, x ∈ run p S a := by
  let k := firstExit p⁻¹ S x
  have hk : 0 < k := by
    by_contra! h
    have hn : k = 0 := by omega
    have he := firstExit_spec p⁻¹ S x hex
    change (p⁻¹ ^ k) x ∉ S at he
    exact he (by simpa [hn] using hx)
  let a := (p⁻¹ ^ (k-1)) x
  have ha : a ∈ S := before_firstExit p⁻¹ S x (show k-1 < k by omega)
  have hpre : p.symm a = (p⁻¹ ^ k) x := by
    change p⁻¹ ((p⁻¹ ^ (k-1)) x) = _
    rw [← Equiv.Perm.mul_apply, ← pow_succ', Nat.sub_add_cancel hk]
  have hstart : a ∈ starts p S :=
    Finset.mem_filter.mpr ⟨ha,by rw [hpre]; exact firstExit_spec p⁻¹ S x hex⟩
  refine ⟨a,hstart,Finset.mem_image.mpr ⟨k-1, Finset.mem_range.mpr ?_,?_⟩⟩
  · have hh (j : ℕ) (hj : j ≤ k-1) :
        (p ^ j) a = (p⁻¹ ^ (k-1-j)) x := by
      rw [show a = (p⁻¹ ^ (k-1)) x from rfl, ← Nat.add_sub_of_le hj,
        pow_add_apply, inv_pow]
      simp
    by_contra! hn
    have ho := firstExit_spec p S a (forward_exit_of_start p S (Finset.mem_filter.mp hstart).2)
    exact ho ((hh _ hn).symm ▸ before_firstExit p⁻¹ S x (show k-1-firstExit p S a < k by omega))
  · simp [a,inv_pow]

private theorem cycle_run_partition (p : Perm I) (S : Finset I) (hS : S ⊆ p.support) :
    (fullCycles p S).biUnion (fun c => c.support) ∪ (starts p S).biUnion (run p S) = S := by
  apply Finset.Subset.antisymm
  · intro i hi
    rcases Finset.mem_union.mp hi with h | h
    · obtain ⟨c,hc,hi⟩ := Finset.mem_biUnion.mp h
      exact ((mem_full p S c).mp hc).2 hi
    · obtain ⟨a,_,hi⟩ := Finset.mem_biUnion.mp h
      exact run_subset p S a hi
  · intro x hx
    obtain ⟨c,hc,hxc⟩ := exists_factor p (hS hx)
    by_cases hcS : c.support ⊆ S
    · exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨c,(mem_full p S c).mpr ⟨hc,hcS⟩,hxc⟩)
    · have ho := outside_pow_inverse p c.support S
        (Equiv.Perm.isCycleOn_support_of_mem_cycleFactorsFinset hc) hxc hcS
      obtain ⟨a,ha,hxa⟩ := first_backward_exit p S hx ho
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨a,ha,hxa⟩)

omit [Fintype I] in
private theorem runs_disjoint (p : Perm I) (S : Finset I) :
    (↑(starts p S) : Set I).PairwiseDisjoint (run p S) := by
  intro a ha b hb hab
  apply Finset.disjoint_left.mpr
  intro x hxa hxb
  obtain ⟨i,hi,hei⟩ := Finset.mem_image.mp hxa
  obtain ⟨j,hj,hej⟩ := Finset.mem_image.mp hxb
  exact hab (equal_starts_of_meet p S (Finset.mem_filter.mp ha).2 (Finset.mem_filter.mp hb).2
    (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) (hei.trans hej.symm))

private theorem cycles_disjoint (p : Perm I) (S : Finset I) :
    (↑(fullCycles p S) : Set (Perm I)).PairwiseDisjoint (fun c => c.support) := by
  intro c hc d hd hcd
  have h := p.cycleFactorsFinset_pairwise_disjoint (Finset.mem_filter.mp hc).1
    (Finset.mem_filter.mp hd).1 hcd
  exact Equiv.Perm.disjoint_iff_disjoint_support.mp h

private theorem cycle_run_disjoint (p : Perm I) (S : Finset I) {c : Perm I} {a : I}
    (hc : c ∈ fullCycles p S) (ha : a ∈ starts p S) : Disjoint c.support (run p S a) := by
  apply Finset.disjoint_left.mpr
  intro x hxc hxr
  obtain ⟨n,_,rfl⟩ := Finset.mem_image.mp hxr
  obtain ⟨hcf,hcs⟩ := (mem_full p S c).mp hc
  have hinv : ∀ k : ℕ, (p ^ k) a ∈ c.support ↔ a ∈ c.support := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ',Equiv.Perm.mul_apply,
        Equiv.Perm.mem_cycleFactorsFinset_support hcf,ih]
  have hac := (hinv n).mp hxc
  have hap := orbit_inverse_closed p c.support (Equiv.Perm.isCycleOn_support_of_mem_cycleFactorsFinset hcf) hac
  exact (Finset.mem_filter.mp ha).2 (hcs hap)

omit [Fintype I] in
private theorem alternate (p : Perm I) (a : I) (U : Finset I) (L B : ℕ)
    (hinj : Set.InjOn (fun n : ℕ => (p ^ n) a) (Set.Iio L))
    (hinside : ∀ i < L, (p ^ i) a ∈ U)
    (hindex : ∀ i < B, 2*i < L)
    (hfinal : ∀ i < B, 2*i+1 = L → (p ^ L) a ∉ U) :
    ∃ T : Finset I, T ⊆ U ∧ independent p T ∧ T.card = B := by
  let T := (range B).image (fun i => (p ^ (2*i)) a)
  have hT : T ⊆ U := by
    rintro x hx
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    exact hinside _ (hindex _ (Finset.mem_range.mp hi))
  refine ⟨T,hT,?_,?_⟩
  · intro x hx hy
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j,hj,he⟩ := Finset.mem_image.mp hy
    have hi' := hindex i (Finset.mem_range.mp hi)
    have hj' := hindex j (Finset.mem_range.mp hj)
    rw [← Equiv.Perm.mul_apply,← pow_succ'] at he
    by_cases hl : 2*i+1 < L
    · have e := hinj (show 2*j ∈ Set.Iio L from hj') (show 2*i+1 ∈ Set.Iio L from hl) he
      omega
    · have h := hfinal i (Finset.mem_range.mp hi) (by omega)
      have he' : (p ^ (2*j)) a = (p ^ L) a := by rw [he,show 2*i+1=L by omega]
      exact h (he' ▸ hinside _ hj')
  · rw [Finset.card_image_of_injOn, Finset.card_range]
    intro i hi j hj he
    have h := hinj (show 2*i ∈ Set.Iio L from hindex _ (Finset.mem_range.mp hi))
      (show 2*j ∈ Set.Iio L from hindex _ (Finset.mem_range.mp hj)) he
    omega

private theorem cycle_witness (p : Perm I) (S : Finset I) {c : Perm I}
    (hc : c ∈ fullCycles p S) :
    ∃ T : Finset I, T ⊆ c.support ∧ independent p T ∧ T.card = c.support.card / 2 := by
  have hf := (mem_full p S c).mp hc |>.1
  obtain ⟨a,ha⟩ := Equiv.Perm.IsCycle.nonempty_support (Equiv.Perm.mem_cycleFactorsFinset_iff.mp hf).1
  have hcy := Equiv.Perm.isCycleOn_support_of_mem_cycleFactorsFinset hf
  apply alternate p a c.support c.support.card (c.support.card / 2) (hcy.injOn_pow_apply ha)
  · suffices ∀ n : ℕ, (p ^ n) a ∈ c.support from fun n _ => this n
    intro n
    induction n with
    | zero => simpa using ha
    | succ n ih => rw [pow_succ',Equiv.Perm.mul_apply,Equiv.Perm.mem_cycleFactorsFinset_support hf]; exact ih
  · intro i hi
    omega
  · intro i hi h
    omega

private theorem run_witness (p : Perm I) (S : Finset I) {a : I} (ha : a ∈ starts p S) :
    ∃ T : Finset I, T ⊆ run p S a ∧ independent p T ∧ T.card = (firstExit p S a + 1) / 2 := by
  have hp := (mem_starts p S a).mp ha |>.2
  apply alternate p a (run p S a) (firstExit p S a) ((firstExit p S a + 1) / 2) (run_injOn p S hp)
  · intro i hi
    exact Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr hi,rfl⟩
  · intro i hi
    omega
  · intro _ _ _
    exact fun h => firstExit_spec p S a (forward_exit_of_start p S hp) (run_subset p S a h)

/-- The sum of the half-length floor on complete cycles and half-length ceiling on open runs. -/
noncomputable def capacity (p : Perm I) (S : Finset I) : ℕ :=
  (∑ c ∈ fullCycles p S, c.support.card / 2) +
  (∑ a ∈ starts p S, (firstExit p S a + 1) / 2)

private theorem total_card (p : Perm I) (S T : Finset I) (hS : S ⊆ p.support) (hT : T ⊆ S) :
    T.card = (∑ c ∈ fullCycles p S, (T ∩ c.support).card) +
      (∑ a ∈ starts p S, (T ∩ run p S a).card) := by
  have h : T = (fullCycles p S).biUnion (fun c => T ∩ c.support) ∪
      (starts p S).biUnion (fun a => T ∩ run p S a) := by
    rw [← Finset.inter_biUnion,← Finset.inter_biUnion,← Finset.inter_union_distrib_left,
      cycle_run_partition p S hS,Finset.inter_eq_left.mpr hT]
  have hc : (↑(fullCycles p S) : Set (Perm I)).PairwiseDisjoint (fun c => T ∩ c.support) := by
    intro c hc d hd ne
    exact (cycles_disjoint p S hc hd ne).mono
      Finset.inter_subset_right Finset.inter_subset_right
  have hr : (↑(starts p S) : Set I).PairwiseDisjoint (fun a => T ∩ run p S a) := by
    intro a ha b hb ne
    exact (runs_disjoint p S ha hb ne).mono
      Finset.inter_subset_right Finset.inter_subset_right
  have hd : Disjoint ((fullCycles p S).biUnion (fun c => T ∩ c.support))
      ((starts p S).biUnion (fun a => T ∩ run p S a)) := by
    rw [Finset.disjoint_biUnion_left]
    intro c hc
    rw [Finset.disjoint_biUnion_right]
    intro a ha
    exact (cycle_run_disjoint p S hc ha).mono Finset.inter_subset_right Finset.inter_subset_right
  calc
    T.card = _ := congrArg Finset.card h
    _ = _ := by rw [Finset.card_union_of_disjoint hd,Finset.card_biUnion hc,Finset.card_biUnion hr]

omit [Fintype I] [DecidableEq I] in
private theorem sub_independent (p : Perm I) {T U : Finset I} (hT : T ⊆ U) (h : independent p U) :
    independent p T :=
  fun i hi hp => h i (hT hi) (hT hp)

private theorem bound_independent (p : Perm I) (S T : Finset I) (hS : S ⊆ p.support)
    (hT : T ⊆ S) (hi : independent p T) :
    T.card ≤ capacity p S := by
  rw [total_card p S T hS hT,capacity]
  apply Nat.add_le_add
  · apply Finset.sum_le_sum
    intro c hc
    apply card_bound_of_closed p (T ∩ c.support) c.support _ Finset.inter_subset_right
      (sub_independent p Finset.inter_subset_left hi)
    exact fun i h => (Equiv.Perm.mem_cycleFactorsFinset_support ((mem_full p S c).mp hc).1 i).mpr h
  · apply Finset.sum_le_sum
    intro a ha
    rw [← run_card p S (mem_starts p S a |>.mp ha |>.2)]
    exact card_bound_of_one_exit p (T ∩ run p S a) (run p S a) ((p ^ firstExit p S a) a)
      (fun _ => run_successor p S) Finset.inter_subset_right
      (sub_independent p Finset.inter_subset_left hi)

private theorem attain_independent (p : Perm I) (S : Finset I) :
    ∃ T : Finset I, T ⊆ S ∧ independent p T ∧ T.card = capacity p S := by
  classical
  have hc (c : Perm I) : ∃ T : Finset I, T ⊆ c.support ∧ independent p T ∧
      (c ∈ fullCycles p S → T.card = c.support.card / 2) := by
    by_cases hm : c ∈ fullCycles p S
    · obtain ⟨T,hT,hi,hn⟩ := cycle_witness p S hm
      exact ⟨T,hT,hi,fun _ => hn⟩
    · exact ⟨∅,Finset.empty_subset _,by simp [independent],fun h => (hm h).elim⟩
  have hr (a : I) : ∃ T : Finset I, T ⊆ run p S a ∧ independent p T ∧
      (a ∈ starts p S → T.card = (firstExit p S a + 1) / 2) := by
    by_cases hm : a ∈ starts p S
    · obtain ⟨T,hT,hi,hn⟩ := run_witness p S hm
      exact ⟨T,hT,hi,fun _ => hn⟩
    · exact ⟨∅,Finset.empty_subset _,by simp [independent],fun h => (hm h).elim⟩
  choose C hC hCi hCc using hc
  choose R hR hRi hRc using hr
  let T := (fullCycles p S).biUnion C ∪ (starts p S).biUnion R
  have hT : T ⊆ S := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨c,c_mem,hx⟩ := Finset.mem_biUnion.mp hx
      exact (mem_full p S c |>.mp c_mem |>.2) (hC c hx)
    · obtain ⟨a,_,hx⟩ := Finset.mem_biUnion.mp hx
      exact run_subset p S a (hR a hx)
  have cd : (↑(fullCycles p S) : Set (Perm I)).PairwiseDisjoint C :=
    fun c hc d hd ne => (cycles_disjoint p S hc hd ne).mono (hC c) (hC d)
  have rd : (↑(starts p S) : Set I).PairwiseDisjoint R :=
    fun a ha b hb ne => (runs_disjoint p S ha hb ne).mono (hR a) (hR b)
  have cr : Disjoint ((fullCycles p S).biUnion C) ((starts p S).biUnion R) := by
    rw [Finset.disjoint_biUnion_left]
    intro c hc
    rw [Finset.disjoint_biUnion_right]
    intro a ha
    exact (cycle_run_disjoint p S hc ha).mono (hC c) (hR a)
  refine ⟨T,hT,?_,?_⟩
  · intro x hx hy
    rcases Finset.mem_union.mp hx with hx | hx
    · obtain ⟨c,hc,hxc⟩ := Finset.mem_biUnion.mp hx
      have hpc := (Equiv.Perm.mem_cycleFactorsFinset_support (mem_full p S c |>.mp hc |>.1) x).mpr
        (hC c hxc)
      rcases Finset.mem_union.mp hy with hy | hy
      · obtain ⟨d,hd,hyd⟩ := Finset.mem_biUnion.mp hy
        by_cases hcd : c = d
        · exact hCi c x hxc (hcd ▸ hyd)
        · exact Finset.disjoint_left.mp (cycles_disjoint p S hc hd hcd) hpc (hC d hyd)
      · obtain ⟨a,ha,hya⟩ := Finset.mem_biUnion.mp hy
        exact Finset.disjoint_left.mp (cycle_run_disjoint p S hc ha) hpc (hR a hya)
    · obtain ⟨a,ha,hxa⟩ := Finset.mem_biUnion.mp hx
      have hpa := run_successor_of_mem p S (mem_starts p S a |>.mp ha |>.2)
        (hR a hxa) (hT hy)
      rcases Finset.mem_union.mp hy with hy | hy
      · obtain ⟨c,hc,hyc⟩ := Finset.mem_biUnion.mp hy
        exact Finset.disjoint_left.mp (cycle_run_disjoint p S hc ha) (hC c hyc) hpa
      · obtain ⟨b,hb,hyb⟩ := Finset.mem_biUnion.mp hy
        by_cases hab : a=b
        · exact hRi a x hxa (hab ▸ hyb)
        · exact Finset.disjoint_left.mp (runs_disjoint p S ha hb hab) hpa (hR b hyb)
  · dsimp only [T,capacity]
    rw [Finset.card_union_of_disjoint cr,Finset.card_biUnion cd,Finset.card_biUnion rd]
    exact congrArg₂ (· + ·) (Finset.sum_congr rfl hCc) (Finset.sum_congr rfl hRc)

/-- The bound by the sum over the selected components, with a realizing labeling. -/
private theorem sharp_successes_on_support (p : Perm I) (S : Finset I) (hS : S ⊆ p.support) :
    (∀ b, (successes p S b).card ≤ capacity p S) ∧
    (∃ b, (successes p S b).card = capacity p S) := by
  have upper (b : I → Bool) := bound_independent p S (successes p S b) hS
    (Finset.filter_subset _ _) (independent_of_successes p S b)
  refine ⟨upper,?_⟩
  obtain ⟨T,hT,hi,hc⟩ := attain_independent p S
  obtain ⟨b,hb⟩ := (independent_feasible_iff p S T hT).mpr hi
  exact ⟨b,hb.symm ▸ hc⟩


private theorem mem_support_pow (p : Perm I) (x : I) (j : ℕ) :
    (p ^ j) x ∈ p.support ↔ x ∈ p.support := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ',Equiv.Perm.mul_apply,Equiv.Perm.apply_mem_support,ih]

private theorem capacity_moved (p : Perm I) (S : Finset I) :
    capacity p (S ∩ p.support) = capacity p S := by
  have hc : fullCycles p (S ∩ p.support) = fullCycles p S := by
    ext c
    rw [mem_full,mem_full]
    constructor
    · intro h
      exact ⟨h.1,h.2.trans Finset.inter_subset_left⟩
    · intro h
      exact ⟨h.1,Finset.subset_inter h.2 (Equiv.Perm.mem_cycleFactorsFinset_support_le h.1)⟩
  have hs : starts p (S ∩ p.support) = starts p S := by
    ext a
    rw [mem_starts,mem_starts, Finset.mem_inter]
    have hi : p.symm a ∈ p.support ↔ a ∈ p.support := by
      simpa using (Equiv.Perm.apply_mem_support (f := p) (x := p.symm a)).symm
    constructor
    · rintro ⟨⟨ha,hm⟩,hn⟩
      exact ⟨ha,fun h => hn (Finset.mem_inter.mpr ⟨h,hi.mpr hm⟩)⟩
    · intro h
      have hm : a ∈ p.support := by
        by_contra! hn
        have ha := Equiv.Perm.notMem_support.mp hn
        have he : p.symm a = a := p.symm_apply_eq.mpr ha.symm
        exact h.2 (he.symm ▸ h.1)
      exact ⟨⟨h.1,hm⟩,fun ht => h.2 (Finset.mem_inter.mp ht).1⟩
  unfold capacity
  rw [hc,hs]
  congr 1
  apply Finset.sum_congr rfl
  intro a ha
  have hp := (mem_starts p S a).mp ha |>.2
  have hm : a ∈ p.support := by
    by_contra! hn
    have he := Equiv.Perm.notMem_support.mp hn
    have hfix : p.symm a = a := p.symm_apply_eq.mpr he.symm
    exact hp (hfix.symm ▸ (mem_starts p S a).mp ha |>.1)
  congr 2
  classical
  have hpred : (fun n : ℕ => (p ^ n) a ∉ S ∩ p.support) =
      (fun n : ℕ => (p ^ n) a ∉ S) := by
    funext n
    simp [(mem_support_pow p a n).mpr hm]
  unfold firstExit
  simp only [hpred]

/-- The bound given by the open runs and full cycles is attained on every selection. -/
theorem sharp_successes (p : Perm I) (S : Finset I) :
    (∀ b, (successes p S b).card ≤ capacity p S) ∧
    (∃ b, (successes p S b).card = capacity p S) := by
  have hb (b : I → Bool) : successes p (S ∩ p.support) b = successes p S b := by
    ext x
    simp only [successes, Finset.mem_filter, Finset.mem_inter]
    constructor
    · exact fun h => ⟨h.1.1,h.2⟩
    · intro h
      apply And.intro (And.intro h.1 ?_) h.2
      apply Equiv.Perm.mem_support.mpr
      intro he
      exact Bool.false_ne_true (h.2.1.symm.trans (he ▸ h.2.2))
  simpa only [hb,capacity_moved] using
    sharp_successes_on_support p (S ∩ p.support) Finset.inter_subset_right


end D5.S3.Combinatorics.Permutations.BinaryRiseBound
