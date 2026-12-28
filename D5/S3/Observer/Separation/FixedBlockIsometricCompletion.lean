/- GID: D5/S3/Observer/Separation/FixedBlockIsometricCompletion
   generality: G
   mirror-B: D5/B/S3/Observer/Separation/FixedBlockIsometricCompletion
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: One-coordinate observed geodesics characterize universal sufficiency of independent local block-color constraints, including arbitrary fixed-block capacities and Cartesian holes. -/

import D5.S3.Observer.Separation.FixedBlockBoxCompletion

set_option autoImplicit false

namespace D5.S3.Observer.Separation.FixedBlockIsometricCompletion

open Function Finset
open D5.S3.Observer.Separation.FixedBlockSliceCapacity
open D5.S3.Observer.Separation.FixedBlockBoxCompletion (Observed)

universe u v w z
variable {I : Type u} {X : I → Type v} {Y : Type w} {C : I → Type z}

/-- A one-step descent criterion for induced Hamming-geodesic support. On a
finite axis set, repeated descent changes each differing coordinate once. -/
def Geodesic [DecidableEq I] (S : Set ((i : I) → X i)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x ≠ y →
    ∃ i, x i ≠ y i ∧ Function.update x i (y i) ∈ S

/-- Each block coloring preserves labels on all observed one-coordinate pairs. -/
def Local [DecidableEq I] (S : Set ((i : I) → X i))
    (F : ((i : I) → X i) → Y) (b : ∀ i, X i → C i) : Prop :=
  ∀ (x : (i : I) → X i) (i : I) (a : X i), x ∈ S →
    Function.update x i a ∈ S → b i (x i) = b i a →
    F x = F (Function.update x i a)

/-- Same product code forces equal labels at every pair of observed points. -/
def FibreConstant (S : Set ((i : I) → X i))
    (F : ((i : I) → X i) → Y) (b : ∀ i, X i → C i) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, (∀ i, b i (x i) = b i (y i)) → F x = F y

/-- A local edge is a special case of fibre constancy. -/
theorem local_of_fibre [DecidableEq I] (S : Set ((i : I) → X i))
    (F : ((i : I) → X i) → Y) (b : ∀ i, X i → C i)
    (h : FibreConstant S F b) : Local S F b := by
  intro x i a hx ha hb
  apply h x hx (Function.update x i a) ha
  intro j
  rcases eq_or_ne j i with rfl | hj
  · simpa using hb
  · simp [Function.update_of_ne hj]

/-- Descending on the number of differing coordinates proves global fibre
constancy without requiring the full product to be observed. -/
theorem fibre_of_geodesic [DecidableEq I] [Fintype I]
    (S : Set ((i : I) → X i)) (F : ((i : I) → X i) → Y)
    (b : ∀ i, X i → C i) (hS : Geodesic S) (h : Local S F b) :
    FibreConstant S F b := by
  classical
  intro x hx y hy hb
  let D : ((i : I) → X i) → Finset I := fun x => Finset.univ.filter (fun i => x i ≠ y i)
  have aux (n : ℕ) : ∀ x ∈ S, (∀ i, b i (x i) = b i (y i)) →
      (D x).card = n → F x = F y := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro x hx hb hn
      by_cases he : x = y
      · simp [he]
      obtain ⟨i, hi, hstep⟩ := hS x hx y hy he
      let x' := Function.update x i (y i)
      have hD : D x' = (D x).erase i := by
        ext j
        rcases eq_or_ne j i with rfl | hj
        · simp [D, x']
        · simp [D, x', hj]
      have himem : i ∈ D x := by simp [D, hi]
      have hlt : (D x').card < n := by
        rw [hD, ← hn]
        exact Finset.card_erase_lt_of_mem himem
      have hb' (j : I) : b j (x' j) = b j (y j) := by
        rcases eq_or_ne j i with rfl | hj
        · simp [x']
        · simpa [x', Function.update_of_ne hj] using hb j
      exact (h x i (y i) hx hstep (hb i)).trans (ih _ hlt x' hstep hb' rfl)
  exact aux (D x).card x hx hb rfl

/-- Binary labels and binary summaries already detect every failure of
one-coordinate descent. This is the converse, not only a sufficient condition. -/
theorem geodesic_of_universal_binary_local [DecidableEq I]
    (S : Set ((i : I) → X i))
    (h : ∀ (F : ((i : I) → X i) → Bool) (b : ∀ i, X i → Bool),
      Local S F b → FibreConstant S F b) : Geodesic S := by
  classical
  intro x hx y hy hxy
  by_contra hs
  push Not at hs
  let b (i : I) (a : X i) : Bool := if a = x i ∨ a = y i then false else true
  let F (a : (i : I) → X i) : Bool := if a = x then true else false
  have hlocal : Local S F b := by
    intro z i a hz ha hb
    by_cases hzx : z = x
    · subst z
      have hh : a = x i ∨ a = y i := by
        by_contra hh
        simp [b] at hb
        exact hh (Or.inr (hb (fun he => hh (Or.inl he))))
      rcases hh with ha' | ha'
      · subst a
        simp [F]
      · subst a
        by_cases he : x i = y i
        · rw [← he]
          simp [F]
        · exact (hs i he ha).elim
    · by_cases huz : Function.update z i a = x
      · have hai : a = x i := by
          simpa using congrFun huz i
        have hzi : z i = x i ∨ z i = y i := by
          by_contra hzi
          simp [b,hai] at hb
          exact hzi (Or.inr (hb (fun he => hzi (Or.inl he))))
        have hsame (j : I) (hj : j ≠ i) : z j = x j := by
          simpa [Function.update_of_ne hj] using congrFun huz j
        rcases hzi with hzi | hzi
        · have hzx' : z = x := by
            funext j
            rcases eq_or_ne j i with rfl | hj
            · exact hzi
            · exact hsame j hj
          exact (hzx hzx').elim
        · have hz' : Function.update x i (y i) = z := by
            funext j
            rcases eq_or_ne j i with rfl | hj
            · simpa using hzi.symm
            · simpa [Function.update_of_ne hj] using (hsame j hj).symm
          have hne : x i ≠ y i := by
            intro he
            apply hzx
            rw [← hz', ← he]
            simp
          exact (hs i hne (hz' ▸ hz)).elim
      · simp [F,hzx,huz]
  have heq := h F b hlocal x hx y hy (fun i => by simp [b])
  simp [F, Ne.symm hxy] at heq

/-- Exact geometric characterization of universal local-to-global inference. -/
theorem geodesic_iff_universal_binary_local [DecidableEq I] [Fintype I]
    (S : Set ((i : I) → X i)) :
    Geodesic S ↔ ∀ (F : ((i : I) → X i) → Bool) (b : ∀ i, X i → Bool),
      Local S F b → FibreConstant S F b := by
  exact ⟨fun hS F b h => fibre_of_geodesic S F b hS h,
    geodesic_of_universal_binary_local S⟩

/-- Any observed support, independent of geometry: constancy on observed
fibres is exactly the existence of an outer table matching the observations. -/
theorem fibre_iff_outer [Nonempty Y] (S : Set ((i : I) → X i))
    (F : ((i : I) → X i) → Y) (b : ∀ i, X i → C i) :
    FibreConstant S F b ↔ ∃ H : ((i : I) → C i) → Y,
      ∀ x ∈ S, F x = H (fun i => b i (x i)) := by
  classical
  constructor
  · intro h
    let H (c : (i : I) → C i) : Y :=
      if hc : ∃ x ∈ S, (fun i => b i (x i)) = c then
        F (Classical.choose hc)
      else Classical.choice inferInstance
    refine ⟨H, ?_⟩
    intro x hx
    have hc : ∃ z ∈ S, (fun i => b i (z i)) = (fun i => b i (x i)) := ⟨x,hx,rfl⟩
    simp only [H, dite_eq_left hc]
    exact h x hx (Classical.choose hc) (Classical.choose_spec hc).1
      (fun i => (congrFun (Classical.choose_spec hc).2 i).symm)
  · rintro ⟨H,hH⟩ x hx y hy hb
    rw [hH x hx, hH y hy]
    exact congrArg H (funext hb)


/-- Two axis values conflict if a common observed context distinguishes
them. A proper coloring of each conflict graph is exactly local admissibility. -/
def Conflict [DecidableEq I] (S : Set ((i : I) → X i))
    (F : ((i : I) → X i) → Y) (i : I) (a a' : X i) : Prop :=
  ∃ x : (j : I) → X j, Function.update x i a ∈ S ∧
    Function.update x i a' ∈ S ∧ F (Function.update x i a) ≠ F (Function.update x i a')

theorem local_iff_proper [DecidableEq I] (S : Set ((i : I) → X i))
    (F : ((i : I) → X i) → Y) (b : ∀ i, X i → C i) :
    Local S F b ↔ ∀ i a a', Conflict S F i a a' → b i a ≠ b i a' := by
  classical
  constructor
  · intro h i a a' hc he
    obtain ⟨x,hx,hx',hne⟩ := hc
    apply hne
    have hh := h (Function.update x i a) i a' hx (by simpa using hx')
      (by simpa using he)
    simpa using hh
  · intro h x i a hx ha he
    by_contra hf
    apply h i (x i) a _ he
    exact ⟨x,by simpa using hx,ha,by simpa using hf⟩

/-- On geodesic support, independent proper colorings characterize the
existence of a total completion in the actual FixedBlockSliceCapacity model. -/
theorem compatible_iff_independent_colorings [DecidableEq I] [Fintype I]
    [Nonempty Y] (S : Set ((i : I) → X i)) (F : ((i : I) → X i) → Y)
    (k : I → ℕ) (hS : Geodesic S) :
    (∃ G : ((i : I) → X i) → Y, Realizable k G ∧ ∀ x ∈ S, G x = F x) ↔
    ∃ b : ∀ i, X i → Fin (k i), ∀ i a a', Conflict S F i a a' → b i a ≠ b i a' := by
  constructor
  · rintro ⟨G,⟨b,H,hH⟩,hobs⟩
    refine ⟨b,(local_iff_proper S F b).mp (local_of_fibre S F b ?_)⟩
    apply (fibre_iff_outer S F b).mpr
    exact ⟨H,fun x hx => (hobs x hx).symm.trans (hH x)⟩
  · rintro ⟨b,hb⟩
    obtain ⟨H,hH⟩ := (fibre_iff_outer S F b).mp
      (fibre_of_geodesic S F b hS ((local_iff_proper S F b).mpr hb))
    exact ⟨fun x => H (fun i => b i (x i)),⟨b,H,fun _ => rfl⟩,
      fun x hx => (hH x hx).symm⟩

/-- The actual Cartesian-hole observation supplier satisfies the stronger
geodesic descent condition. -/
theorem box_complement_geodesic [DecidableEq I]
    (H : (i : I) → Set (X i)) : Geodesic {x | Observed H x} := by
  classical
  intro x _hx y hy hxy
  obtain ⟨j,hj⟩ := hy
  by_cases h : x j = y j
  · have hdiff : ∃ i, x i ≠ y i := by
      by_contra hh
      push Not at hh
      exact hxy (funext hh)
    obtain ⟨i,hi⟩ := hdiff
    have hij : j ≠ i := by
      intro he
      subst i
      exact hi h
    exact ⟨i,hi,⟨j,by simpa [Function.update_of_ne hij,h] using hj⟩⟩
  · exact ⟨j,h,⟨j,by simpa using hj⟩⟩

/-- Exact fixed-color missing-point label criterion. No geodesic hypothesis
is needed once the original observed fibre-constancy has been established. -/
theorem fixed_color_label_iff [Nonempty Y]
    (S : Set ((i : I) → X i)) (F : ((i : I) → X i) → Y)
    (b : ∀ i, X i → C i) (h : FibreConstant S F b)
    (x : (i : I) → X i) (t : Y) :
    (∃ H : ((i : I) → C i) → Y, (∀ y ∈ S, F y = H (fun i => b i (y i))) ∧
      H (fun i => b i (x i)) = t) ↔
      ∀ y ∈ S, (∀ i, b i (y i) = b i (x i)) → F y = t := by
  classical
  constructor
  · rintro ⟨H,hH,ht⟩ y hy hb
    rw [hH y hy, funext hb, ht]
  · intro ht
    obtain ⟨H,hH⟩ := (fibre_iff_outer S F b).mp h
    let H' (c : (i : I) → C i) := if c = (fun i => b i (x i)) then t else H c
    refine ⟨H',?_,by simp [H']⟩
    intro y hy
    by_cases he : (fun i => b i (y i)) = (fun i => b i (x i))
    · simpa [H',he] using ht y hy (congrFun he)
    · simpa [H',he] using hH y hy


/-- Geodesic support gives a weighted one-coordinate stability bound on
each observed product fibre. Every differing coordinate is paid once. -/
theorem weighted_fibre_bound [DecidableEq I] [Fintype I] [∀ i, DecidableEq (X i)]
    (S : Set ((i : I) → X i)) (F : ((i : I) → X i) → ℝ)
    (b : ∀ i, X i → C i) (eps : I → ℝ) (hS : Geodesic S)
    (h : ∀ (x : (i : I) → X i) (i : I) (a : X i), x ∈ S →
      Function.update x i a ∈ S → b i (x i) = b i a →
      |F x - F (Function.update x i a)| ≤ eps i)
    (x y : (i : I) → X i) (hx : x ∈ S) (hy : y ∈ S)
    (hb : ∀ i, b i (x i) = b i (y i)) :
    |F x - F y| ≤ ∑ i ∈ Finset.univ.filter (fun i => x i ≠ y i), eps i := by
  classical
  let D : ((i : I) → X i) → Finset I := fun x => Finset.univ.filter (fun i => x i ≠ y i)
  have aux (n : ℕ) : ∀ x ∈ S, (∀ i, b i (x i) = b i (y i)) →
      (D x).card = n → |F x - F y| ≤ ∑ i ∈ D x, eps i := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro x hx hb hn
      by_cases he : x = y
      · simp [he,D]
      obtain ⟨i, hi, hstep⟩ := hS x hx y hy he
      let x' := Function.update x i (y i)
      have hD : D x' = (D x).erase i := by
        ext j
        rcases eq_or_ne j i with rfl | hj
        · simp [D, x']
        · simp [D, x', hj]
      have himem : i ∈ D x := by simp [D, hi]
      have hlt : (D x').card < n := by
        rw [hD, ← hn]
        exact Finset.card_erase_lt_of_mem himem
      have hb' (j : I) : b j (x' j) = b j (y j) := by
        rcases eq_or_ne j i with rfl | hj
        · simp [x']
        · simpa [x',Function.update_of_ne hj] using hb j
      calc
        |F x - F y| ≤ |F x - F x'| + |F x' - F y| := abs_sub_le _ _ _
        _ ≤ eps i + ∑ j ∈ D x', eps j :=
          add_le_add (h x i (y i) hx hstep (hb i)) (ih _ hlt x' hstep hb' rfl)
        _ = ∑ j ∈ D x, eps j := by
          rw [hD,add_comm]
          exact Finset.sum_erase_add _ _ himem
  exact aux (D x).card x hx hb rfl

/-- Uniform local tolerances give a global whole-fibre diameter bound. -/
theorem weighted_fibre_bound_full [DecidableEq I] [Fintype I] [∀ i, DecidableEq (X i)]
    (S : Set ((i : I) → X i)) (F : ((i : I) → X i) → ℝ)
    (b : ∀ i, X i → C i) (eps : I → ℝ) (heps : ∀ i, 0 ≤ eps i)
    (hS : Geodesic S)
    (h : ∀ (x : (i : I) → X i) (i : I) (a : X i), x ∈ S →
      Function.update x i a ∈ S → b i (x i) = b i a →
      |F x - F (Function.update x i a)| ≤ eps i)
    (x y : (i : I) → X i) (hx : x ∈ S) (hy : y ∈ S)
    (hb : ∀ i, b i (x i) = b i (y i)) :
    |F x - F y| ≤ ∑ i, eps i := by
  classical
  exact (weighted_fibre_bound S F b eps hS h x y hx hy hb).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i _ _ => heps i))


/-- A rook step changes one coordinate while remaining observed. -/
def RookStep [DecidableEq I] (S : Set ((i : I) → X i))
    (x y : (i : I) → X i) : Prop :=
  x ∈ S ∧ y ∈ S ∧ ∃ i : I, ∃ a : X i, y = Function.update x i a

/-- Every Cartesian restriction of the support is connected by rook steps
whenever it has two observed points. -/
def AllBoxesConnected [DecidableEq I] (S : Set ((i : I) → X i)) : Prop :=
  ∀ B : (i : I) → Set (X i), ∀ x y : (i : I) → X i,
    x ∈ S → y ∈ S → (∀ i, x i ∈ B i) → (∀ i, y i ∈ B i) →
    Relation.ReflTransGen (RookStep {z | z ∈ S ∧ ∀ i, z i ∈ B i}) x y

/-- Hamming descent yields a rook path in every Cartesian restriction. -/
theorem boxes_connected_of_geodesic [DecidableEq I] [Fintype I]
    (S : Set ((i : I) → X i)) (hS : Geodesic S) : AllBoxesConnected S := by
  classical
  intro B x y hx hy bx by'
  let T : Set ((i : I) → X i) := {z | z ∈ S ∧ ∀ i, z i ∈ B i}
  let D : ((i : I) → X i) → Finset I := fun x => Finset.univ.filter (fun i => x i ≠ y i)
  have aux (n : ℕ) : ∀ x ∈ T, (D x).card = n →
      Relation.ReflTransGen (RookStep T) x y := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro x hx hn
      by_cases he : x = y
      · subst x
        exact Relation.ReflTransGen.refl
      obtain ⟨i,hi,hstep⟩ := hS x hx.1 y hy he
      let x' := Function.update x i (y i)
      have hx' : x' ∈ T := by
        refine ⟨hstep, ?_⟩
        intro j
        rcases eq_or_ne j i with rfl | hj
        · simpa [x'] using by' j
        · simpa [x',Function.update_of_ne hj] using hx.2 j
      have hD : D x' = (D x).erase i := by
        ext j
        rcases eq_or_ne j i with rfl | hj
        · simp [D,x']
        · simp [D,x',hj]
      have himem : i ∈ D x := by simp [D,hi]
      have hlt : (D x').card < n := by
        rw [hD, ← hn]
        exact Finset.card_erase_lt_of_mem himem
      exact (Relation.ReflTransGen.single (show RookStep T x x' from
        ⟨hx,hx',i,y i,rfl⟩)).trans (ih _ hlt x' hx' rfl)
  exact aux (D x).card x ⟨hx,bx⟩ rfl

/-- A Cartesian connectedness test implies local-to-global constancy:
each block code fibre is itself a Cartesian box. -/
theorem fibre_of_boxes_connected [DecidableEq I]
    (S : Set ((i : I) → X i)) (F : ((i : I) → X i) → Y)
    (b : ∀ i, X i → C i) (hS : AllBoxesConnected S) (h : Local S F b) :
    FibreConstant S F b := by
  intro x hx y hy hb
  let B (i : I) : Set (X i) := {a | b i a = b i (x i)}
  let T : Set ((i : I) → X i) := {z | z ∈ S ∧ ∀ i, z i ∈ B i}
  have hp : Relation.ReflTransGen (RookStep T) x y :=
    hS B x y hx hy (fun i => rfl) (fun i => (hb i).symm)
  induction hp with
  | refl => rfl
  | @tail a c hp hstep ih =>
    obtain ⟨ha,hc,i,v,hvc⟩ := hstep
    rw [hvc] at hc
    have he : b i (a i) = b i v :=
      (ha.2 i).trans (by simpa [B] using (hc.2 i).symm)
    exact (ih ha.1 (fun j => (ha.2 j).symm)).trans (h a i v ha.1 hc.1 he |>.trans (congrArg F hvc.symm))

/-- Exact equivalence between Hamming descent and Cartesian connectedness. -/
theorem geodesic_iff_boxes_connected [DecidableEq I] [Fintype I]
    (S : Set ((i : I) → X i)) : Geodesic S ↔ AllBoxesConnected S := by
  refine ⟨boxes_connected_of_geodesic S, ?_⟩
  intro hS
  exact geodesic_of_universal_binary_local S
    (fun F b h => fibre_of_boxes_connected S F b hS h)

#print axioms local_of_fibre
#print axioms fibre_of_geodesic
#print axioms geodesic_of_universal_binary_local
#print axioms geodesic_iff_universal_binary_local
#print axioms fibre_iff_outer
#print axioms local_iff_proper
#print axioms compatible_iff_independent_colorings
#print axioms box_complement_geodesic
#print axioms fixed_color_label_iff
#print axioms weighted_fibre_bound
#print axioms weighted_fibre_bound_full
#print axioms boxes_connected_of_geodesic
#print axioms fibre_of_boxes_connected
#print axioms geodesic_iff_boxes_connected

end D5.S3.Observer.Separation.FixedBlockIsometricCompletion
