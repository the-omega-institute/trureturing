/- GID: D5/S3/Combinatorics/Polycubes/IntervalRowFiber
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polycubes/IntervalRowFiber
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: An integer edge fiber on a two-change row path attains its highest root coordinate at integer counts. -/

import D5.S3.Combinatorics.Polycubes.TreeGroupedFillTick
import D5.S3.HomologicalAlgebra.TotalUnimodularL1Repair
import D5.S3.Fourier.CharacterSelection.SignedIncidenceTotalUnimodularity
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option autoImplicit false

open scoped BigOperators

namespace D5.S3.Combinatorics.Polycubes.IntervalRowFiber

open Matrix Set
open D5.S3.HomologicalAlgebra.TotalUnimodularL1Repair (exists_integer_l1_repair)

variable {M N : Type*} [Fintype M] [Fintype N]

/-- The real count box at a prescribed integer edge vector. -/
def boxFiber (A : Matrix M N ℤ) (b : M → ℤ) (capacity : N → ℤ) : Set (N → ℝ) :=
  {x | A.map (Int.castRingHom ℝ) *ᵥ x = (fun i => (b i : ℝ)) ∧
    ∀ j, 0 ≤ x j ∧ x j ≤ (capacity j : ℝ)}

omit [Fintype M] in
private theorem boxFiber_isCompact (A : Matrix M N ℤ) (b : M → ℤ) (capacity : N → ℤ) :
    IsCompact (boxFiber A b capacity) := by
  let R := A.map (Int.castRingHom ℝ)
  have continuousRow (i : M) : Continuous (fun x : N → ℝ => (R *ᵥ x) i) := by
    change Continuous (fun x : N → ℝ => ∑ j, R i j * x j)
    fun_prop
  have eqClosed : IsClosed {x : N → ℝ | R *ᵥ x = fun i => (b i : ℝ)} :=
    isClosed_eq (continuous_pi continuousRow) continuous_const
  have boxCompact : IsCompact (Icc (0 : N → ℝ) (fun j => (capacity j : ℝ))) :=
    isCompact_Icc
  have fiberEq : boxFiber A b capacity =
      {x : N → ℝ | R *ᵥ x = fun i => (b i : ℝ)} ∩ Icc 0 (fun j => (capacity j : ℝ)) := by
    ext x
    constructor
    · intro hx
      exact ⟨hx.1, fun j => (hx.2 j).1, fun j => (hx.2 j).2⟩
    · intro hx
      exact ⟨hx.1, fun j => ⟨hx.2.1 j, hx.2.2 j⟩⟩
  rw [fiberEq]
  exact boxCompact.of_isClosed_subset (eqClosed.inter isClosed_Icc) inter_subset_right

omit [Fintype M] in
private theorem vertex_direction_zero (A : Matrix M N ℤ) (b : M → ℤ) (capacity : N → ℤ)
    {x d : N → ℝ} (vx : x ∈ (boxFiber A b capacity).extremePoints ℝ)
    (direction : A.map (Int.castRingHom ℝ) *ᵥ d = 0)
    (fixed : ∀ j, x j = 0 ∨ x j = (capacity j : ℝ) → d j = 0) : d = 0 := by
  classical
  have hx := (mem_extremePoints_iff_left.mp vx).1
  let Interior := {j : N // x j ≠ 0 ∧ x j ≠ (capacity j : ℝ)}
  let small : Set ℝ := ⋂ j : Interior, {t | 0 < x j.val + t * d j.val ∧
    x j.val + t * d j.val < (capacity j.val : ℝ)}
  have openSmall : IsOpen small := by
    apply isOpen_iInter_of_finite
    intro j
    have continuous : Continuous (fun t : ℝ => x j.val + t * d j.val) := by fun_prop
    exact (isOpen_lt continuous_const continuous).inter (isOpen_lt continuous continuous_const)
  have zeroSmall : (0 : ℝ) ∈ small := by
    apply mem_iInter.mpr
    intro j
    simpa using And.intro (lt_of_le_of_ne (hx.2 j.val).1 j.property.1.symm)
      (lt_of_le_of_ne (hx.2 j.val).2 j.property.2)
  obtain ⟨ε, positive, ball⟩ := Metric.isOpen_iff.mp openSmall 0 zeroSmall
  have stays (t : ℝ) (ht : |t| < ε) : x + t • d ∈ boxFiber A b capacity := by
    have ht' : t ∈ small := ball (by simpa [Metric.mem_ball, Real.dist_eq] using ht)
    refine ⟨?_, fun j => ?_⟩
    · rw [Matrix.mulVec_add, hx.1, Matrix.mulVec_smul, direction, smul_zero, add_zero]
    · change 0 ≤ x j + t * d j ∧ x j + t * d j ≤ (capacity j : ℝ)
      by_cases edge : x j = 0 ∨ x j = (capacity j : ℝ)
      · simpa [fixed j edge] using hx.2 j
      · have inside := mem_iInter.mp ht' ⟨j, not_or.mp edge⟩
        exact ⟨inside.1.le, inside.2.le⟩
  let t := ε / 2
  have pos : 0 < t := half_pos positive
  have ht : |t| < ε := by rw [abs_of_pos pos]; dsimp [t]; linarith
  have segment : x ∈ openSegment ℝ (x + t • d) (x + (-t) • d) := by
    refine ⟨1/2, 1/2, by norm_num, by norm_num, by norm_num, ?_⟩
    funext j
    change (1/2 : ℝ) * (x j + t * d j) + (1/2 : ℝ) * (x j + (-t) * d j) = x j
    ring
  have same := (mem_extremePoints_iff_left.mp vx).2 _ (stays t ht) _
    (stays (-t) (by rwa [abs_neg])) segment
  funext j
  have eqn : x j + t * d j = x j := congrFun same j
  exact (mul_eq_zero.mp (by linarith : t * d j = 0)).resolve_left pos.ne'

private theorem integral_vertex (A : Matrix M N ℤ) (b : M → ℤ) (capacity : N → ℤ)
    (total : A.IsTotallyUnimodular) {x : N → ℝ}
    (vx : x ∈ (boxFiber A b capacity).extremePoints ℝ) :
    ∃ z : N → ℤ, (fun i => (z i : ℝ)) = x := by
  classical
  let Active := {j : N // x j = 0 ∨ x j = (capacity j : ℝ)}
  let I : Matrix Active N ℤ := (1 : Matrix N N ℤ).submatrix Subtype.val id
  let B := A.fromRows I
  let rhs : M ⊕ Active → ℤ :=
    Sum.elim b (fun j => if x j.val = 0 then 0 else capacity j.val)
  let castReal := Int.castRingHom ℝ
  have Bsub : B = (A.fromRows (1 : Matrix N N ℤ)).submatrix (Sum.map id Subtype.val) id := by
    ext i j
    cases i <;> rfl
  have hB : B.IsTotallyUnimodular :=
    Bsub ▸ total.fromRows_one.submatrix (Sum.map id Subtype.val) id
  have eval (v : N → ℝ) (j : Active) : (I.map castReal *ᵥ v) j = v j.val := by
    simp [I, Matrix.mulVec, dotProduct, Matrix.one_apply]
  have mul (v : N → ℝ) : B.map castReal *ᵥ v =
      Sum.elim (A.map castReal *ᵥ v) (fun j : Active => v j.val) := by
    have mapB : B.map castReal = (A.map castReal).fromRows (I.map castReal) := by
      ext i j
      cases i <;> rfl
    rw [mapB, Matrix.fromRows_mulVec]
    funext i
    cases i with
    | inl _ => rfl
    | inr j => exact eval v j
  have hx := (mem_extremePoints_iff_left.mp vx).1
  have sol : B.map castReal *ᵥ x = fun j => (rhs j : ℝ) := by
    rw [mul]
    funext j
    cases j with
    | inl i => exact congrFun hx.1 i
    | inr j =>
      change x j.val = ((if x j.val = 0 then 0 else capacity j.val : ℤ) : ℝ)
      by_cases zero : x j.val = 0
      · simp [zero]
      · simpa [zero] using j.property.resolve_left zero
  have injectiveKernel (d : N → ℝ) (hd : B.map castReal *ᵥ d = 0) : d = 0 := by
    rw [mul] at hd
    apply vertex_direction_zero A b capacity vx
    · funext i
      exact congrFun hd (.inl i)
    · intro j tight
      exact congrFun hd (.inr ⟨j, tight⟩)
  obtain ⟨z, integerSol, _⟩ := exists_integer_l1_repair B hB rhs x sol
  have realSol : B.map castReal *ᵥ (fun j => (z j : ℝ)) = fun i => (rhs i : ℝ) := by
    funext i
    exact (castReal.map_mulVec B z i).symm.trans (congrArg castReal (congrFun integerSol i))
  have zero := injectiveKernel ((fun j => (z j : ℝ)) - x) (by
    rw [Matrix.mulVec_sub, realSol, sol, sub_self])
  exact ⟨z, sub_eq_zero.mp zero⟩

/-- An integral totally unimodular box fiber has an integer maximizer of any linear objective. -/
private theorem integer_maximizer (A : Matrix M N ℤ) (b : M → ℤ) (capacity : N → ℤ)
    (total : A.IsTotallyUnimodular) (nonempty : (boxFiber A b capacity).Nonempty)
    (objective : (N → ℝ) →L[ℝ] ℝ) :
    ∃ z : N → ℤ, A *ᵥ z = b ∧ (∀ j, 0 ≤ z j ∧ z j ≤ capacity j) ∧
      ∀ y ∈ boxFiber A b capacity, objective y ≤ objective (fun j => (z j : ℝ)) := by
  have compact := boxFiber_isCompact A b capacity
  obtain ⟨y, hy, opt⟩ := compact.exists_isMaxOn nonempty objective.continuous.continuousOn
  let F := objective.toExposed (boxFiber A b capacity)
  have exposed : IsExposed ℝ (boxFiber A b capacity) F :=
    ContinuousLinearMap.toExposed.isExposed
  obtain ⟨x, hx⟩ := (exposed.isCompact compact).extremePoints_nonempty ⟨y, hy, opt⟩
  obtain ⟨z, hz⟩ := integral_vertex A b capacity total
    (exposed.isExtreme.extremePoints_subset_extremePoints hx)
  have maximizer := extremePoints_subset hx
  have feasible : x ∈ boxFiber A b capacity := maximizer.1
  refine ⟨z, ?_, ?_, fun u hu => ?_⟩
  · funext i
    have castEq : (((A *ᵥ z) i : ℤ) : ℝ) = (b i : ℝ) := by
      calc
        _ = (A.map (Int.castRingHom ℝ) *ᵥ (fun j => (z j : ℝ))) i :=
          (Int.castRingHom ℝ).map_mulVec A z i
        _ = (b i : ℝ) := by rw [hz]; exact congrFun feasible.1 i
    exact_mod_cast castEq
  · intro j
    have bound : 0 ≤ (z j : ℝ) ∧ (z j : ℝ) ≤ (capacity j : ℝ) := by
      simpa only [congrFun hz j] using feasible.2 j
    exact ⟨by exact_mod_cast bound.1, by exact_mod_cast bound.2⟩
  · rw [hz]
    exact maximizer.2 u hu

section Path

variable {m : ℕ} {G : Type*}

private def orientedBit (member : Fin (m + 1) → G → Bool) (row : Fin (m + 1))
    (group : G) : ℤ :=
  if member row group = member 0 group then 1 else 0

/-- Half the parent-minus-child difference of the root-oriented signed column. -/
private def pathEdges (member : Fin (m + 1) → G → Bool) : Matrix (Fin m) G ℤ :=
  fun i g => orientedBit member i.castSucc g - orientedBit member i.succ g

/-- The positions where the group's membership bit changes along the ordered rows. -/
def changes (member : Fin (m + 1) → G → Bool) (g : G) : Finset (Fin m) :=
  Finset.univ.filter fun i => member i.castSucc g ≠ member i.succ g

private theorem edge_range (member : Fin (m + 1) → G → Bool) (i : Fin m) (g : G) :
    pathEdges member i g = 1 ∨ pathEdges member i g = 0 ∨ pathEdges member i g = -1 := by
  unfold pathEdges orientedBit
  split <;> split <;> simp

private theorem edge_nonzero (member : Fin (m + 1) → G → Bool) (i : Fin m) (g : G) :
    pathEdges member i g ≠ 0 ↔ i ∈ changes member g := by
  cases a : member i.castSucc g <;> cases b : member i.succ g <;>
    cases r : member 0 g <;> simp [pathEdges, orientedBit, changes, a, b, r]

private theorem edge_sum (member : Fin (m + 1) → G → Bool) (g : G) :
    (∑ i : Fin m, pathEdges member i g) = 1 - orientedBit member (Fin.last m) g := by
  let f (n : ℕ) : ℤ := if h : n < m + 1 then orientedBit member ⟨n, h⟩ g else 0
  calc
    _ = ∑ i : Fin m, (f i.val - f (i.val + 1)) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [show f i.val = orientedBit member i.castSucc g by simp [f]; rfl,
        show f (i.val + 1) = orientedBit member i.succ g by simp [f]; rfl]
      rfl
    _ = ∑ i ∈ Finset.range m, (f i - f (i + 1)) := Fin.sum_univ_eq_sum_range (fun n => f n - f (n + 1)) m
    _ = f 0 - f m := Finset.sum_range_sub' f m
    _ = _ := by simp [f, orientedBit, Fin.last]

private theorem at_most_one_of_each (member : Fin (m + 1) → G → Bool) (g : G)
    (bound : (changes member g).card ≤ 2) :
    let pos := Finset.univ.filter fun i => pathEdges member i g = 1
    let neg := Finset.univ.filter fun i => pathEdges member i g = -1
    pos.card ≤ 1 ∧ neg.card ≤ 1 := by
  classical
  dsimp
  let pos := Finset.univ.filter fun i => pathEdges member i g = 1
  let neg := Finset.univ.filter fun i => pathEdges member i g = -1
  have disjoint : Disjoint pos neg := by
    rw [Finset.disjoint_left]
    intro i hp hn
    have hp' : pathEdges member i g = 1 := (Finset.mem_filter.mp hp).2
    have hn' : pathEdges member i g = -1 := (Finset.mem_filter.mp hn).2
    omega
  have support : pos ∪ neg = changes member g := by
    ext i
    rw [← edge_nonzero]
    simp only [pos, neg, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases edge_range member i g with h | h | h <;> simp [h]
  have support_bound : pos.card + neg.card ≤ 2 := by
    rw [← Finset.card_union_of_disjoint disjoint, support]
    exact bound
  have signedCard : (∑ i : Fin m, pathEdges member i g) = (pos.card : ℤ) - neg.card := by
    calc
      _ = ∑ i : Fin m, ((if pathEdges member i g = 1 then (1 : ℤ) else 0) -
          if pathEdges member i g = -1 then 1 else 0) := by
        apply Finset.sum_congr rfl
        intro i _
        rcases edge_range member i g with h | h | h <;> simp [h]
      _ = _ := by rw [Finset.sum_sub_distrib, Finset.sum_boole, Finset.sum_boole]
  have endpoints := (edge_sum member g).symm.trans signedCard
  have ends : orientedBit member (Fin.last m) g = 1 ∨
      orientedBit member (Fin.last m) g = 0 := by unfold orientedBit; split <;> simp
  change pos.card ≤ 1 ∧ neg.card ≤ 1
  omega

private theorem endpoint_of_small {V : Type*} [DecidableEq V] (s : Finset V) (bound : s.card ≤ 1) :
    ∃ endpoint : Option V, ∀ i, some i = endpoint ↔ i ∈ s := by
  by_cases empty : s = ∅
  · exact ⟨none, by simp [empty]⟩
  · obtain ⟨j, hj⟩ := Finset.nonempty_iff_ne_empty.mpr empty
    exact ⟨some j, fun i => ⟨fun eqn => (Option.some.inj eqn).symm ▸ hj,
      fun hi => congrArg some (Finset.card_le_one.mp bound i hi j hj)⟩⟩

private theorem pathEdges_tu (member : Fin (m + 1) → G → Bool)
    (bound : ∀ g, (changes member g).card ≤ 2) : (pathEdges member).IsTotallyUnimodular := by
  classical
  open D5.S3.Fourier.CharacterSelection.SignedIncidenceTotalUnimodularity in
  have represented :
      ∃ head tail : G → Option (Fin m),
        pathEdges member = (signedIncidence tail head).submatrix some id := by
    have each (g : G) := at_most_one_of_each member g (bound g)
    choose head head_eq using fun g => endpoint_of_small _ (each g).1
    choose tail tail_eq using fun g => endpoint_of_small _ (each g).2
    refine ⟨head, tail, ?_⟩
    ext i g
    change pathEdges member i g = (if some i = head g then 1 else 0) -
        if some i = tail g then 1 else 0
    have headAt : some i = head g ↔ pathEdges member i g = 1 := by
      simpa using head_eq g i
    have tailAt : some i = tail g ↔ pathEdges member i g = -1 := by
      simpa using tail_eq g i
    rcases edge_range member i g with h | h | h <;> simp [headAt, tailAt, h]
  obtain ⟨head, tail, eqn⟩ := represented
  rw [eqn]
  open D5.S3.Fourier.CharacterSelection.SignedIncidenceTotalUnimodularity in
  exact (signed_incidence_is_totally_unimodular tail head).submatrix some id

/-- Two membership changes per group suffice for an integer highest root coordinate in every
nonempty real fiber at an integer path-edge vector. -/
private theorem path_root_height_attained [Fintype G] (member : Fin (m + 1) → G → Bool)
    (bound : ∀ g, (changes member g).card ≤ 2) (b : Fin m → ℤ) (capacity : G → ℤ)
    (nonempty : (boxFiber (pathEdges member) b capacity).Nonempty) :
    ∃ z : G → ℤ, pathEdges member *ᵥ z = b ∧ (∀ g, 0 ≤ z g ∧ z g ≤ capacity g) ∧
      ∀ y ∈ boxFiber (pathEdges member) b capacity, (∑ g, y g) ≤ ∑ g, (z g : ℝ) := by
  let objective : (G → ℝ) →L[ℝ] ℝ := ∑ g : G, ContinuousLinearMap.proj g
  obtain ⟨z, hEq, hBox, hOpt⟩ :=
    integer_maximizer (pathEdges member) b capacity (pathEdges_tu member bound) nonempty objective
  exact ⟨z, hEq, hBox, by
    simpa only [objective, _root_.sum_apply, ContinuousLinearMap.proj_apply] using hOpt⟩

end Path

section Cover

open GroupedFillTick MembershipParityFill CompactGroupedFillTick

variable {k m : ℕ} {cover : Finset (Finset (Fin k))}

/-- The membership bit in the direction cover at one occupied axis pattern. -/
def groupMember (rows : Fin (m + 1) → ↥cover) (j : Fin (m + 1)) (g : ↥(groups cover)) : Bool :=
  decide ((rows j).val ∈ g.val)

/-- The capacity for the count used after root orientation in the exact grouped evaluator. -/
def groupCapacity (r : ℕ) (g : ↥(groups cover)) : ℤ :=
  ((axesAt cover g.val).card * (r / 2) : ℕ)

/-- Half differences of the exact evaluator's oriented columns along consecutive rows. -/
def groupEdges (rows : Fin (m + 1) → ↥cover) (r : ℕ) : Matrix (Fin m) ↥(groups cover) ℤ :=
  fun i g =>
    let c := groupColumn cover r (fun j => (rows j).val) g.val
    let oriented := normalizedColumn (asSigned c).orient
    (oriented i.castSucc - oriented i.succ) / 2

private theorem group_normalized (rows : Fin (m + 1) → ↥cover) (r : ℕ)
    (g : ↥(groups cover)) (j : Fin (m + 1)) :
    normalizedColumn (asSigned (groupColumn cover r (fun i => (rows i).val) g.val)).orient j =
      2 * orientedBit (groupMember rows) j g - 1 := by
  have sign (i : Fin (m + 1)) :
      (groupColumn cover r (fun l => (rows l).val) g.val).vector i =
        if (rows i).val ∈ g.val then 1 else -1 := rfl
  refine Fin.cases ?_ (fun j => ?_) j
  · simp [normalizedColumn, orientedBit]
  · by_cases member : (rows j.succ).val ∈ g.val <;> by_cases root : (rows 0).val ∈ g.val <;>
      simp [normalizedColumn, SignedColumn.orient, asSigned, sign, orientedBit, groupMember,
        member, root]

private theorem groupEdges_eq_pathEdges (rows : Fin (m + 1) → ↥cover) (r : ℕ) :
    groupEdges rows r = pathEdges (groupMember rows) := by
  ext i g
  change
    (normalizedColumn (asSigned (groupColumn cover r (fun j => (rows j).val) g.val)).orient i.castSucc -
      normalizedColumn (asSigned (groupColumn cover r (fun j => (rows j).val) g.val)).orient i.succ) / 2
      = orientedBit (groupMember rows) i.castSucc g - orientedBit (groupMember rows) i.succ g
  rw [group_normalized, group_normalized]
  omega

/-- In a path with at most two changes per occupied membership pattern, the highest root
coordinate over any nonempty real fiber at an integer edge vector is attained by bounded
integer counts. The capacities and oriented half differences are those of the grouped evaluator. -/
theorem grouped_root_height_attained (rows : Fin (m + 1) → ↥cover) (r : ℕ)
    (bound : ∀ g, (changes (groupMember rows) g).card ≤ 2) (b : Fin m → ℤ)
    (nonempty : (boxFiber (groupEdges rows r) b (groupCapacity r)).Nonempty) :
    ∃ z : ↥(groups cover) → ℤ, groupEdges rows r *ᵥ z = b ∧
      (∀ g, 0 ≤ z g ∧ z g ≤ groupCapacity r g) ∧
      ∀ y ∈ boxFiber (groupEdges rows r) b (groupCapacity r),
        (∑ g, y g) ≤ ∑ g, (z g : ℝ) := by
  rw [groupEdges_eq_pathEdges] at nonempty ⊢
  exact path_root_height_attained (groupMember rows) bound b (groupCapacity r) nonempty

end Cover

end D5.S3.Combinatorics.Polycubes.IntervalRowFiber
