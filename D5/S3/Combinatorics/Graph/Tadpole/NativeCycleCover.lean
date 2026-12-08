/- GID: D5/S3/Combinatorics/Graph/Tadpole/NativeCycleCover
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Tadpole/NativeCycleCover
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Admissible tadpole cycle parts and maximality of the attached path. -/

/- proof_shape: content
   escape_witness: no_zero_residue forces the first tail vertex using equal attachment
   depths, then constructs a mixed observer outside the zero residue class.
   consumer: IsDDD.admissibleCyclePart uses no_zero_residue to establish a positive residue.
   admission_basis: escape-witness -/

module

public import D5.S3.Combinatorics.Graph.Tadpole.CycleClassification
public import Mathlib.Data.Finset.Sum
import Lean.Elab.Tactic.Omega
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Nat.ModEq

/-! Admissible cycle parts and the attached-path case for native tadpole DDD sets. -/

@[expose] public section

namespace AlsinaiAhmed.Tadpole

/-- The cycle families that can occur in a proper native DDD set with a
nonempty cycle part. -/
def AdmissibleCyclePart {m : ℕ} (C : Finset (Fin m)) : Prop :=
  (∃ u : Fin m, C = {u}) ∨
    (m % 2 = 0 ∧ ∃ u v : Fin m, C = {u, v} ∧ u.val % 2 ≠ v.val % 2) ∨
    (∃ a q : ℕ, 1 < q ∧ q % 2 = 1 ∧ q ∣ m ∧ 3 ≤ m / q ∧
      1 ≤ a ∧ a < q ∧ ∀ x : Fin m, x ∈ C ↔ x.val % q = a)

private theorem cycleDepth_of_pos {m : ℕ} {u : Fin m} (hu : 0 < u.val) :
    cycleDepth u = m - min u.val (m - u.val) := by
  let z : Fin m := ⟨0, Nat.zero_lt_of_lt u.isLt⟩
  have hzu : z ≠ u := by
    intro h
    have he := congrArg Fin.val h
    change 0 = u.val at he
    omega
  change cycleDistance z u = _
  simpa [z] using cycleDistance_eq_of_ne hzu

private theorem reflected_cycleDepth {m : ℕ} {u v : Fin m}
    (h : u.val + v.val = m) : cycleDepth u = cycleDepth v := by
  have hu := u.isLt
  have hv := v.isLt
  rw [cycleDepth_of_pos (show 0 < u.val by omega),
    cycleDepth_of_pos (show 0 < v.val by omega)]
  have huv : m - u.val = v.val := by omega
  have hvu : m - v.val = u.val := by omega
  rw [huv, hvu, min_comm]

private theorem cycleDistance_small_gap {m : ℕ} {x u : Fin m} (hxu : x ≠ u)
    {g : ℕ} (hg : (x.val - u.val) + (u.val - x.val) = g)
    (hshort : 2 * g ≤ m) : cycleDistance x u = m - g := by
  have he := cycleDistance_eq_of_ne hxu
  dsimp only at he
  rw [hg, min_eq_left (show g ≤ m - g by omega)] at he
  exact he

private theorem mixed_tie_at_height_one {m : ℕ} {x u : Fin m} {k : ℕ}
    (hx : 0 < x.val) (hxu : x ≠ u) (hk : 0 < k)
    (hshort : 2 * k ≤ m) (hdepth : min x.val (m - x.val) = k)
    (hgap : (x.val - u.val) + (u.val - x.val) = k - 1) :
    cycleDistance x u = cycleDepth x + 1 := by
  rw [cycleDistance_small_gap hxu hgap (by omega), cycleDepth_of_pos hx, hdepth]
  omega

/-- A full cycle forces every tail observer via the reflected pair at labels
one and `m - 1`, contradicting properness. -/
private theorem IsDDD.cyclePart_ne_univ {m n : ℕ} (hm : 3 ≤ m)
    {S : Finset (Vertex m n)} (hS : IsDDD S) : S.toLeft ≠ Finset.univ := by
  intro hfull
  have hobs := ((isDDD_iff_observerConditions hm S).mp hS).2.2
  let u : Fin m := ⟨1, by omega⟩
  let v : Fin m := ⟨m - 1, by omega⟩
  have hu : u ∈ S.toLeft := by rw [hfull]; exact Finset.mem_univ _
  have hv : v ∈ S.toLeft := by rw [hfull]; exact Finset.mem_univ _
  have huv : u ≠ v := by
    intro h
    have he := congrArg Fin.val h
    change 1 = m - 1 at he
    omega
  have hdepth : cycleDepth u = cycleDepth v :=
    reflected_cycleDepth (by change 1 + (m - 1) = m; omega)
  have htail := hobs.cycle_pair_tail u hu v hv huv hdepth
  apply hS.2.1
  apply Finset.eq_univ_of_forall
  intro w
  rcases w with x | i
  · exact Finset.mem_toLeft.mp (by rw [hfull]; exact Finset.mem_univ x)
  · exact Finset.mem_toRight.mp (htail i)

private theorem no_zero_residue {m n q : ℕ} (hn : 1 ≤ n)
    {C : Finset (Fin m)} {T : Finset (Fin n)}
    (hobs : ObserverConditions C T) (hq : 1 < q) (hodd : q % 2 = 1)
    (hdiv : q ∣ m) (hsize : 3 ≤ m / q)
    (hres : ∀ x : Fin m, x ∈ C ↔ x.val % q = 0) : False := by
  have hmul : 3 * q ≤ m := (Nat.le_div_iff_mul_le (by omega : 0 < q)).mp hsize
  let u : Fin m := ⟨q, by omega⟩
  let v : Fin m := ⟨m - q, by omega⟩
  have hu : u ∈ C := (hres u).mpr (by simp [u])
  have hv : v ∈ C := (hres v).mpr (Nat.mod_eq_zero_of_dvd (Nat.dvd_sub hdiv (dvd_refl q)))
  have huv : u ≠ v := by
    intro h
    have he := congrArg Fin.val h
    change q = m - q at he
    omega
  have hdepth : cycleDepth u = cycleDepth v :=
    reflected_cycleDepth (by change q + (m - q) = m; omega)
  let i : Fin n := ⟨0, by omega⟩
  have hi : i ∈ T := hobs.cycle_pair_tail u hu v hv huv hdepth i
  let k := (q + 1) / 2
  have hk : 0 < k := by dsimp [k]; omega
  have hkq : k < q := by dsimp [k]; omega
  have hqk : q - k = k - 1 := by dsimp [k]; omega
  let x : Fin m := ⟨k, by omega⟩
  have hxu : x ≠ u := by
    intro h
    have he := congrArg Fin.val h
    change k = q at he
    omega
  have htie : cycleDistance x u = cycleDepth x + 1 :=
    mixed_tie_at_height_one (by change 0 < k; exact hk) hxu hk (by omega)
      (by change min k (m - k) = k; exact min_eq_left (by omega))
      (by change (k - q) + (q - k) = k - 1; omega)
  have hx : x ∈ C := hobs.mixed_pair_cycle u hu i hi x
    (by simpa only [tailHeight, i, Nat.zero_add] using htie)
  have he := (hres x).mp hx
  change k % q = 0 at he
  rw [Nat.mod_eq_of_lt hkq] at he
  omega

/-- Every proper native DDD set with nonempty cycle part has an admissible
cycle part. Modulus one gives the full cycle, and a larger class through zero
is excluded by a mixed tie with the first tail vertex. -/
theorem IsDDD.admissibleCyclePart {m n : ℕ} (hm : 3 ≤ m) (hn : 1 ≤ n)
    {S : Finset (Vertex m n)} (hS : IsDDD S) (hne : S.toLeft.Nonempty) :
    AdmissibleCyclePart S.toLeft := by
  rcases hS.cycleMidpointShape hm hne with hsingle | hpair | ⟨a, q, hodd, hdiv, hsize, haq, hres⟩
  · exact Or.inl hsingle
  · exact Or.inr (Or.inl hpair)
  · have hq : 1 < q := by
      by_contra h
      have hq1 : q = 1 := by omega
      have ha0 : a = 0 := by omega
      apply hS.cyclePart_ne_univ hm
      apply Finset.eq_univ_of_forall
      intro x
      exact (hres x).mpr (by rw [hq1, ha0, Nat.mod_one])
    have ha : 1 ≤ a := by
      by_contra h
      have ha0 : a = 0 := by omega
      have hobs := ((isDDD_iff_observerConditions hm S).mp hS).2.2
      exact no_zero_residue hn hobs hq hodd hdiv hsize (by simpa only [ha0] using hres)
    exact Or.inr (Or.inr ⟨a, q, hq, hodd, hdiv, hsize, ha, haq, hres⟩)

private theorem AdmissibleCyclePart.midpointShape {m : ℕ} {C : Finset (Fin m)}
    (hC : AdmissibleCyclePart C) : CycleMidpointShape C := by
  rcases hC with hsingle | hpair | ⟨a, q, _, hodd, hdiv, hsize, _, haq, hres⟩
  · exact Or.inl hsingle
  · exact Or.inr (Or.inl hpair)
  · exact Or.inr (Or.inr ⟨a, q, hodd, hdiv, hsize, haq, hres⟩)

theorem AdmissibleCyclePart.nonempty {m : ℕ} {C : Finset (Fin m)}
    (hC : AdmissibleCyclePart C) : C.Nonempty := by
  rcases hC with ⟨u, rfl⟩ | ⟨_, u, v, rfl, _⟩ | ⟨a, q, hq, _, _, hsize, _, haq, hres⟩
  · exact ⟨u, by simp⟩
  · exact ⟨u, by simp⟩
  · have hmul : 3 * q ≤ m := (Nat.le_div_iff_mul_le (by omega : 0 < q)).mp hsize
    let x : Fin m := ⟨a, by omega⟩
    exact ⟨x, (hres x).mpr (Nat.mod_eq_of_lt haq)⟩

theorem AdmissibleCyclePart.ne_univ {m : ℕ} (hm : 3 ≤ m) {C : Finset (Fin m)}
    (hC : AdmissibleCyclePart C) : C ≠ Finset.univ := by
  intro hfull
  have hcard : C.card = m := by rw [hfull]; simp
  rcases hC with ⟨u, he⟩ | ⟨_, u, v, he, hp⟩ | ⟨a, q, _, _, _, _, ha, _, hres⟩
  · have hc : C.card = 1 := by rw [he]; simp
    omega
  · have huv : u ≠ v := fun h => hp (congrArg (fun x : Fin m => x.val % 2) h)
    have hc : C.card = 2 := by rw [he]; exact Finset.card_pair_eq_two_iff.mpr huv
    omega
  · let z : Fin m := ⟨0, by omega⟩
    have hz : z ∈ C := by rw [hfull]; exact Finset.mem_univ _
    have he := (hres z).mp hz
    change 0 % q = a at he
    simp only [Nat.zero_mod] at he
    omega

theorem AdmissibleCyclePart.midpointClosed {m : ℕ} (hm : 3 ≤ m)
    {C : Finset (Fin m)} (hC : AdmissibleCyclePart C) : CycleMidpointClosed C :=
  (cycleMidpointClosed_iff_cycleMidpointShape (by omega) hC.nonempty).mpr hC.midpointShape

/-- Attachment depths distinguish all distinct indices in every admissible
cycle family. -/
theorem AdmissibleCyclePart.injOn_cycleDepth {m : ℕ} (hm : 3 ≤ m)
    {C : Finset (Fin m)} (hC : AdmissibleCyclePart C) :
    Set.InjOn cycleDepth (↑C : Set (Fin m)) := by
  have hnz : NeZero m := ⟨by omega⟩
  have hmid := hC.midpointClosed hm
  intro u hu v hv hdepth
  change u ∈ C at hu
  change v ∈ C at hv
  by_contra huv
  let z : Fin m := ⟨0, by omega⟩
  have he : z + z = u + v :=
    (@cycleDistance_eq_iff_add_eq m hnz z u v huv).mp hdepth
  rcases hC with ⟨p, hp⟩ | ⟨heven, p, r, hp, hpar⟩ | ⟨a, q, _, _, _, _, ha, _, hres⟩
  · rw [hp, Finset.mem_singleton] at hu hv
    exact huv (hu.trans hv.symm)
  · have hmod : z.val + z.val ≡ u.val + v.val [MOD m] := by
      simpa only [Fin.ext_iff, Fin.val_add, Nat.ModEq] using he
    have hparity := hmod.of_dvd (Nat.dvd_of_mod_eq_zero heven)
    change (0 + 0) % 2 = (u.val + v.val) % 2 at hparity
    rw [hp] at hu hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
    · exact huv rfl
    · omega
    · omega
    · exact huv rfl
  · have hz := hmid u hu v hv huv z he
    have hzero := (hres z).mp hz
    change 0 % q = a at hzero
    simp only [Nat.zero_mod] at hzero
    omega

/-- The graph's complete attached path, including the attachment vertex. -/
def attachedPath {m : ℕ} (hm : 3 ≤ m) (n : ℕ) : Finset (Vertex m n) :=
  ({⟨0, by omega⟩} : Finset (Fin m)).disjSum Finset.univ

theorem attachedPath_isDDD {m n : ℕ} (hm : 3 ≤ m) :
    IsDDD (attachedPath hm n) := by
  let z : Fin m := ⟨0, by omega⟩
  change IsDDD (({z} : Finset (Fin m)).disjSum (Finset.univ : Finset (Fin n)))
  apply (isDDD_disjSum_iff hm _ _).mpr
  refine ⟨⟨Sum.inl z, by simp⟩, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro hfull
    let x : Fin m := ⟨1, by omega⟩
    have hx : Sum.inl x ∈ ({z} : Finset (Fin m)).disjSum (Finset.univ : Finset (Fin n)) := by
      rw [hfull]
      exact Finset.mem_univ _
    have he : x = z := by simpa only [Finset.inl_mem_disjSum, Finset.mem_singleton] using hx
    have hval := congrArg Fin.val he
    change 1 = 0 at hval
    omega
  · intro u hu v hv huv x _
    simp only [Finset.mem_singleton] at hu hv
    exact (huv (hu.trans hv.symm)).elim
  · intro u hu v hv huv _
    simp only [Finset.mem_singleton] at hu hv
    exact (huv (hu.trans hv.symm)).elim
  · intro i hi j hj k _
    exact Finset.mem_univ k
  · intro u hu i hi x htie
    rw [Finset.mem_singleton] at hu
    subst u
    have he : cycleDistance x z = cycleDepth x := by
      change cycleDistance x z = cycleDistance z x
      unfold cycleDistance
      exact max_comm _ _
    rw [he] at htie
    unfold tailHeight at htie
    omega
  · intro u hu i hi j _
    exact Finset.mem_univ j

theorem attachedPath_card {m n : ℕ} (hm : 3 ≤ m) :
    (attachedPath hm n).card = n + 1 := by
  simp [attachedPath, Finset.card_disjSum, Nat.add_comm]

/-- Any tail-only finset lies in the complete attached path. -/
theorem subset_attachedPath_of_toLeft_empty {m n : ℕ} (hm : 3 ≤ m)
    {S : Finset (Vertex m n)} (hC : S.toLeft = ∅) :
    S ⊆ attachedPath hm n := by
  unfold attachedPath
  apply Finset.subset_disjSum.mpr
  rw [hC]
  exact ⟨Finset.empty_subset _, Finset.subset_univ _⟩

private theorem odd_short_arc_witness {m r : ℕ} (hm : 4 ≤ m)
    (hr : 0 < r) (hshort : 2 * r ≤ m) (hodd : r % 2 = 1) :
    ∃ k : ℕ, 0 < k ∧ 2 * k ≤ m ∧ k ≠ r ∧
      (k - r) + (r - k) = k - 1 := by
  by_cases hr1 : r = 1
  · exact ⟨2, by omega, by omega, by omega, by omega⟩
  · exact ⟨(r + 1) / 2, by omega, by omega, by omega, by omega⟩

/-- On an even cycle, adjoining an odd index to zero yields a mixed tie
with the first tail vertex at a cycle observer distinct from both indices. -/
private theorem odd_index_mixed_witness {m : ℕ} (hm : 3 ≤ m) (heven : m % 2 = 0)
    {u : Fin m} (hu : u.val % 2 = 1) :
    ∃ x : Fin m, 0 < x.val ∧ x ≠ u ∧ cycleDistance x u = cycleDepth x + 1 := by
  have hm4 : 4 ≤ m := by omega
  have huPos : 0 < u.val := by omega
  have huBound := u.isLt
  by_cases hdir : 2 * u.val ≤ m
  · obtain ⟨k, hk, hshort, hne, hgap⟩ := odd_short_arc_witness hm4 huPos hdir hu
    let x : Fin m := ⟨k, by omega⟩
    have hx : 0 < x.val := hk
    have hxu : x ≠ u := fun h => hne (congrArg Fin.val h)
    exact ⟨x, hx, hxu, mixed_tie_at_height_one hx hxu hk hshort
      (by change min k (m - k) = k; exact min_eq_left (by omega)) hgap⟩
  · let r := m - u.val
    have hr : 0 < r := by dsimp [r]; omega
    have hshort : 2 * r ≤ m := by dsimp [r]; omega
    have hodd : r % 2 = 1 := by dsimp [r]; omega
    obtain ⟨k, hk, hkshort, hne, hgap⟩ := odd_short_arc_witness hm4 hr hshort hodd
    let x : Fin m := ⟨m - k, by omega⟩
    have hx : 0 < x.val := by change 0 < m - k; omega
    have hrEq : u.val = m - r := by dsimp [r]; omega
    have hxu : x ≠ u := by
      intro h
      have he := congrArg Fin.val h
      change m - k = u.val at he
      exact hne (by omega)
    have hdepth : min x.val (m - x.val) = k := by
      change min (m - k) (m - (m - k)) = k
      rw [show m - (m - k) = k by omega, min_eq_right (by omega)]
    have hgap' : (x.val - u.val) + (u.val - x.val) = k - 1 := by
      change (m - k - u.val) + (u.val - (m - k)) = k - 1
      omega
    exact ⟨x, hx, hxu, mixed_tie_at_height_one hx hxu hk hkshort hdepth hgap'⟩

/-- The full attached path is a maximal native DDD set for every tadpole in
the stipulated parameter range. -/
theorem attachedPath_maximal {m n : ℕ} (hm : 3 ≤ m) (hn : 1 ≤ n) :
    Maximal IsDDD (attachedPath hm n) := by
  let z : Fin m := ⟨0, by omega⟩
  refine ⟨attachedPath_isDDD hm, ?_⟩
  intro S hS hsub
  change ({z} : Finset (Fin m)).disjSum (Finset.univ : Finset (Fin n)) ⊆ S at hsub
  have hparts := Finset.disjSum_subset.mp hsub
  have hz : z ∈ S.toLeft := hparts.1 (Finset.mem_singleton_self _)
  have htail : ∀ i : Fin n, i ∈ S.toRight := fun i => hparts.2 (Finset.mem_univ i)
  have hobs := ((isDDD_iff_observerConditions hm S).mp hS).2.2
  have hC := hS.admissibleCyclePart hm hn ⟨z, hz⟩
  have no_pair (u : Fin m) (heven : m % 2 = 0) (hodd : u.val % 2 = 1)
      (he : S.toLeft = {z, u}) : False := by
    obtain ⟨x, hx, hxu, htie⟩ := odd_index_mixed_witness hm heven hodd
    let i : Fin n := ⟨0, by omega⟩
    have hu : u ∈ S.toLeft := by rw [he]; simp
    have hxC := hobs.mixed_pair_cycle u hu i (htail i) x
      (by simpa only [tailHeight, i, Nat.zero_add] using htie)
    rw [he] at hxC
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxC
    rcases hxC with h | h
    · have hval := congrArg Fin.val h
      change x.val = 0 at hval
      omega
    · exact hxu h
  change S ⊆ ({z} : Finset (Fin m)).disjSum (Finset.univ : Finset (Fin n))
  apply Finset.subset_disjSum.mpr
  refine ⟨?_, Finset.subset_univ _⟩
  rcases hC with ⟨u, he⟩ | ⟨heven, u, v, he, hpar⟩ | ⟨a, q, _, _, _, _, ha, _, hres⟩
  · have hzero : z = u := by simpa only [he, Finset.mem_singleton] using hz
    intro x hx
    simpa only [he, ← hzero] using hx
  · have hzero : z = u ∨ z = v := by
      simpa only [he, Finset.mem_insert, Finset.mem_singleton] using hz
    rcases hzero with h | h
    · subst u
      change 0 % 2 ≠ v.val % 2 at hpar
      exact (no_pair v heven (by omega) he).elim
    · subst v
      change u.val % 2 ≠ 0 % 2 at hpar
      have he' : S.toLeft = {z, u} := he.trans (Finset.pair_comm u z)
      exact (no_pair u heven (by omega) he').elim
  · have hzero := (hres z).mp hz
    change 0 % q = a at hzero
    simp only [Nat.zero_mod] at hzero
    omega

end AlsinaiAhmed.Tadpole
