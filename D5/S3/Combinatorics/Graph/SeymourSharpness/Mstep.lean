/- GID: D5/S3/Combinatorics/Graph/SeymourSharpness/Mstep
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/SeymourSharpness/Mstep
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Corrected minimum-root radius in balanced successor-window compositions. -/

module

public import D5.S3.Combinatorics.Graph.SeymourSharpness.Construction.Functional
import all D5.S3.Combinatorics.Graph.SeymourSharpness.Construction.Functional
import all D5.S3.Combinatorics.Graph.SeymourSharpness.Construction.Neighborhoods
import Batteries.Tactic.OpenPrivate
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Rooted bounds in compositions over several successor fibers

Finite windows of a successor orbit define complete cross edges between
dependent finite fibers. No return through twice the window length separates
the first and exact second windows, without injectivity of the successor or
finiteness of its index type. The actual first and exact second degrees are
the internal degrees plus the corresponding sums of fiber sizes.

For a minimum root of degree delta and internal degree d, put tau = sigma^m.
If all reachable endpoints through T are bad, the successive window sums S_j
satisfy S_j + j <= S_0. A vertex of the last fiber of S_T has internal degree e;
internal capacity and the other nonempty fibers give 2e + m <= S_T, while
minimality gives delta <= e + S_(T+1). These imply
3(T + d) + m + 2 <= delta. Taking T = ((delta - (m-1))/3) - d contradicts
natural floor division, including both truncated subtractions. All counts,
minimum comparisons, endpoint predicates and walks concern the same graph.
-/

@[expose] public section

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.SeymourSharpness.Mstep

open Omega.Combinatorics.Graph.SeymourSharpness

open private neighborhood_capacity from D5.S3.Combinatorics.Graph.SeymourSharpness.Construction.Functional
open private fiberEquiv fiber_card from D5.S3.Combinatorics.Graph.SeymourSharpness.Construction.Neighborhoods

universe u v

/-- The orbit positions strictly after `l`, through `l + m`. -/
def iterateWindow {I : Type u} (σ : I → I) (l m : ℕ) (i j : I) : Prop :=
  ∃ t, l < t ∧ t ≤ l + m ∧ j = (σ^[t]) i

/-- Total size of a finite window of dependent fibers. -/
noncomputable def windowSize {I : Type u} (σ : I → I) (C : I → Type v)
    (l m : ℕ) (i : I) : ℕ :=
  ∑ s : Fin m, Nat.card (C ((σ^[l + s.val + 1]) i))

private theorem orbit_injective {I : Type u} (σ : I → I) (L : ℕ)
    (hn : ∀ i t, 1 ≤ t → t ≤ L → (σ^[t]) i ≠ i)
    (i : I) {s t : ℕ} (hs : s ≤ L) (ht : t ≤ L)
    (he : (σ^[s]) i = (σ^[t]) i) : s = t := by
  have hlt {a b : ℕ} (ha : a ≤ L) (hb : b ≤ L) (hab : a < b)
      (heq : (σ^[a]) i = (σ^[b]) i) : False := by
    apply hn ((σ^[a]) i) (b - a) (by omega) (by omega)
    rw [← Function.iterate_add_apply]
    simpa only [Nat.sub_add_cancel (by omega : a ≤ b)] using heq.symm
  rcases lt_trichotomy s t with h | h | h
  · exact (hlt hs ht h he).elim
  · exact h
  · exact (hlt ht hs h he.symm).elim

/-- Short successor windows form an asymmetric base relation. -/
theorem mstep_asymm {I : Type u} (σ : I → I) (m : ℕ)
    (hn : ∀ i t, 1 ≤ t → t ≤ 2 * m → (σ^[t]) i ≠ i) :
    ∀ ⦃i j⦄, iterateWindow σ 0 m i j → ¬ iterateWindow σ 0 m j i := by
  rintro i j ⟨s,hs,hsm,rfl⟩ ⟨t,ht,htm,he⟩
  apply hn i (t + s) (by omega) (by omega)
  rw [Function.iterate_add_apply]
  exact he.symm

private theorem mstep_second {I : Type u} (σ : I → I) (m : ℕ) (hm : 1 ≤ m)
    (hn : ∀ i t, 1 ≤ t → t ≤ 2 * m → (σ^[t]) i ≠ i) (i j : I) :
    ExactSecond (iterateWindow σ 0 m) i j ↔ iterateWindow σ m m i j := by
  constructor
  · rintro ⟨_,hna,k,⟨s,hs,hsm,rfl⟩,⟨t,ht,htm,rfl⟩⟩
    have hsum : (σ^[t]) ((σ^[s]) i) = (σ^[t + s]) i :=
      (Function.iterate_add_apply σ t s i).symm
    refine ⟨t + s,?_,by omega,hsum⟩
    by_contra h
    exact hna ⟨t + s,by omega,by omega,hsum⟩
  · rintro ⟨t,ht,htm,rfl⟩
    refine ⟨hn i t (by omega) (by omega),?_,(σ^[m]) i,
      ⟨m,by omega,by omega,rfl⟩,t - m,by omega,by omega,?_⟩
    · rintro ⟨s,hs,hsm,he⟩
      have := orbit_injective σ (2 * m) hn i (by omega : t ≤ 2 * m)
        (by omega : s ≤ 2 * m) he
      omega
    · rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega : m ≤ t)]

private noncomputable def windowEquiv {I : Type u} {C : I → Type v}
    (σ : I → I) (l m : ℕ) (i : I)
    (hi : ∀ ⦃s t : ℕ⦄, l < s → s ≤ l + m → l < t → t ≤ l + m →
      (σ^[s]) i = (σ^[t]) i → s = t) :
    (Σ s : Fin m, C ((σ^[l + s.val + 1]) i)) ≃
      {z : Σ j, C j // iterateWindow σ l m i z.1} := by
  classical
  apply Equiv.ofBijective (fun (z : Σ s : Fin m, C ((σ^[l + s.val + 1]) i)) =>
    (⟨⟨_,z.2⟩,l + z.1.val + 1,by omega,by omega,rfl⟩ :
      {z : Σ j, C j // iterateWindow σ l m i z.1}))
  constructor
  · rintro ⟨s,a⟩ ⟨t,b⟩ he
    have hx := congrArg (fun z => z.val.fst) he
    change (σ^[l + s.val + 1]) i = (σ^[l + t.val + 1]) i at hx
    have hst : s = t := Fin.ext (by
      have := hi (by omega) (by omega) (by omega) (by omega) hx
      omega)
    subst t
    have hab := (Sigma.mk.inj (congrArg Subtype.val he)).2
    exact congrArg (Sigma.mk s) (eq_of_heq hab)
  · rintro ⟨⟨j,b⟩,hz⟩
    obtain ⟨t,ht,htm,he⟩ := hz
    change j = (σ^[t]) i at he
    subst j
    let s : Fin m := ⟨t - l - 1,by omega⟩
    have he : l + s.val + 1 = t := by dsimp [s]; omega
    refine ⟨⟨s,he.symm ▸ b⟩,?_⟩
    apply Subtype.ext
    have hc {p q : ℕ} (h : p = q) (c : C ((σ^[q]) i)) : HEq (h.symm ▸ c) c := by
      subst q
      rfl
    exact Sigma.ext (congrArg (fun n => (σ^[n]) i) he) (hc he b)

private theorem window_card {I : Type u} {C : I → Type v}
    [∀ i, Finite (C i)] (σ : I → I) (l m : ℕ) (i : I)
    (hi : ∀ ⦃s t : ℕ⦄, l < s → s ≤ l + m → l < t → t ≤ l + m →
      (σ^[s]) i = (σ^[t]) i → s = t) :
    Nat.card {z : Σ j, C j // iterateWindow σ l m i z.1} =
      windowSize σ C l m i := by
  classical
  rw [Nat.card_congr (windowEquiv σ l m i hi).symm, Nat.card_sigma]
  rfl

private theorem fiber_window_card {I : Type u} {C : I → Type v}
    [∀ i, Finite (C i)] (σ : I → I) (l m : ℕ) (i : I) (P : C i → Prop)
    (hn : ¬ iterateWindow σ l m i i)
    (hi : ∀ ⦃s t : ℕ⦄, l < s → s ≤ l + m → l < t → t ≤ l + m →
      (σ^[s]) i = (σ^[t]) i → s = t) :
    Nat.card {z : Σ j, C j //
      (∃ h : z.1 = i, P (h ▸ z.2)) ∨ iterateWindow σ l m i z.1} =
      Nat.card {a // P a} + windowSize σ C l m i := by
  classical
  let (j : I) : Fintype (C j) := Fintype.ofFinite (C j)
  let Q : (Σ j, C j) → Prop := fun z => ∃ h : z.1 = i, P (h ▸ z.2)
  let W : (Σ j, C j) → Prop := fun z => iterateWindow σ l m i z.1
  have hd : Disjoint Q W := by
    apply disjoint_iff.mpr
    funext z
    apply propext
    constructor
    · rintro ⟨⟨h,_⟩,hw⟩
      change iterateWindow σ l m i z.1 at hw
      exact hn (by simpa only [h] using hw)
    · exact False.elim
  let e := windowEquiv (C := C) σ l m i hi
  have : Finite {z // W z} := Finite.of_injective e.symm e.symm.injective
  have : Finite {z // Q z} :=
    Finite.of_injective (fiberEquiv i P).symm (fiberEquiv i P).symm.injective
  change Nat.card {z // Q z ∨ W z} = _
  rw [Nat.card_congr (subtypeOrEquiv Q W hd),Nat.card_sum]
  exact congrArg₂ Nat.add (fiber_card i P) (window_card σ l m i hi)

/-- Both degrees count finite windows in the same actual dependent composition. -/
theorem mstep_degrees {I : Type u} {C : I → Type v}
    [∀ i, Finite (C i)] (σ : I → I) (m : ℕ) (hm : 1 ≤ m)
    (A : (i : I) → C i → C i → Prop)
    (hn : ∀ i t, 1 ≤ t → t ≤ 2 * m → (σ^[t]) i ≠ i)
    (inh : ∀ i, Nonempty (C i)) (i : I) (a : C i) :
    outDegree (composition (iterateWindow σ 0 m) A) ⟨i, a⟩ =
        outDegree (A i) a + windowSize σ C 0 m i ∧
    secondDegree (composition (iterateWindow σ 0 m) A) ⟨i, a⟩ =
        secondDegree (A i) a + windowSize σ C m m i := by
  have hi (l : ℕ) (hl : l + m ≤ 2 * m) :
      ∀ ⦃s t : ℕ⦄, l < s → s ≤ l + m → l < t → t ≤ l + m →
        (σ^[s]) i = (σ^[t]) i → s = t := by
    intro s t _ hs _ ht he
    exact orbit_injective σ (2 * m) hn i (by omega) (by omega) he
  have hn' (l : ℕ) (hl : l + m ≤ 2 * m) : ¬ iterateWindow σ l m i i := by
    rintro ⟨t,ht,htm,he⟩
    exact hn i t (by omega) (by omega) he.symm
  constructor
  · unfold outDegree
    have he : ∀ z : Σ j, C j,
        composition (iterateWindow σ 0 m) A ⟨i, a⟩ z ↔
        (∃ h : z.1 = i, A i a (h ▸ z.2)) ∨ iterateWindow σ 0 m i z.1 := by
      rintro ⟨j,b⟩
      exact or_comm
    rw [Nat.card_congr (Equiv.subtypeEquivRight he)]
    exact fiber_window_card σ 0 m i (A i a) (hn' 0 (by omega)) (hi 0 (by omega))
  · unfold secondDegree
    have he : ∀ z : Σ j, C j,
        ExactSecond (composition (iterateWindow σ 0 m) A) ⟨i, a⟩ z ↔
        (∃ h : z.1 = i, ExactSecond (A i) a (h ▸ z.2)) ∨
          iterateWindow σ m m i z.1 := by
      rintro ⟨j,b⟩
      rw [composition_exact_second _ A (mstep_asymm σ m hn) inh,
        mstep_second σ m hm hn]
    rw [Nat.card_congr (Equiv.subtypeEquivRight he)]
    exact fiber_window_card σ m m i (ExactSecond (A i) a)
      (hn' m (by omega)) (hi m (by omega))

private theorem window_shift {I : Type u} (σ : I → I) (C : I → Type v)
    (l m : ℕ) (i : I) :
    windowSize σ C l m i = windowSize σ C 0 m ((σ^[l]) i) := by
  classical
  unfold windowSize
  apply Finset.sum_congr rfl
  intro s _
  simp only [Nat.zero_add, ← Function.iterate_add_apply]
  rw [show l + s.val + 1 = (s.val + 1) + l from by omega]

private theorem window_last {I : Type u} (σ : I → I) (C : I → Type v)
    [∀ i, Finite (C i)] (inh : ∀ i, Nonempty (C i))
    (m : ℕ) (hm : 1 ≤ m) (i : I) :
    Nat.card (C ((σ^[m]) i)) + (m - 1) ≤ windowSize σ C 0 m i := by
  classical
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  have hp : n ≤ ∑ s : Fin n, Nat.card (C ((σ^[s.val + 1]) i)) := by
    calc n = ∑ _s : Fin n, 1 := by simp
         _ ≤ _ := Finset.sum_le_sum (fun s _ => by
           letI := inh ((σ^[s.val + 1]) i)
           exact Nat.card_pos)
  simpa only [windowSize,Fin.sum_univ_castSucc,Fin.val_castSucc,Fin.val_last,
    Nat.zero_add,Nat.add_sub_cancel_right,Nat.succ_sub_one] using
    (show Nat.card (C ((σ^[n + 1]) i)) + n ≤
      (∑ s : Fin n, Nat.card (C ((σ^[s.val + 1]) i))) +
        Nat.card (C ((σ^[n + 1]) i)) from by omega)

/-- Failure at every reachable endpoint through `T` forces a degree barrier.
The walks, minimum comparison and failed Seymour inequalities use one graph. -/
theorem mstep_bad_window_barrier {I : Type u} {C : I → Type v}
    [∀ i, Finite (C i)] (σ : I → I) (m : ℕ) (hm : 1 ≤ m)
    (A : (i : I) → C i → C i → Prop)
    (hn : ∀ i t, 1 ≤ t → t ≤ 2 * m → (σ^[t]) i ≠ i)
    (inh : ∀ i, Nonempty (C i))
    (hA : ∀ i, ∀ ⦃a b⦄, A i a b → ¬ A i b a)
    (balance : ∀ i a, outDegree (A i) a = secondDegree (A i) a)
    (i : I) (a : C i) (T : ℕ)
    (hmin : ∀ w, outDegree (composition (iterateWindow σ 0 m) A) ⟨i, a⟩ ≤
      outDegree (composition (iterateWindow σ 0 m) A) w)
    (hbad : ∀ k, k ≤ T → ∀ w,
      Walk (composition (iterateWindow σ 0 m) A) k ⟨i, a⟩ w →
      ¬ Good (composition (iterateWindow σ 0 m) A) w) :
    3 * (T + outDegree (A i) a) + m + 2 ≤
      outDegree (composition (iterateWindow σ 0 m) A) ⟨i, a⟩ := by
  classical
  let R := composition (iterateWindow σ 0 m) A
  let τ := σ^[m]
  let S := fun j => windowSize σ C 0 m ((τ^[j]) i)
  let δ := outDegree R ⟨i, a⟩
  let d := outDegree (A i) a
  have hroot : δ = d + S 0 := (mstep_degrees σ m hm A hn inh i a).1
  have hstep (j : ℕ) : (τ^[j + 1]) i = (σ^[m]) ((τ^[j]) i) :=
    Function.iterate_succ_apply' τ j i
  have hdesc_step (j : ℕ) (hj : j ≤ T) : S (j + 1) < S j := by
    obtain ⟨b,hw⟩ := functional_walk_lift τ A inh j i a
    have hw' : Walk R j ⟨i, a⟩ ⟨(τ^[j]) i,b⟩ :=
      walk_map id (fun {_ _} he => by
        rcases he with he | he
        · exact Or.inl ⟨m,by omega,by omega,he⟩
        · exact Or.inr he) hw
    have hb := hbad j hj _ hw'
    have hd := mstep_degrees σ m hm A hn inh ((τ^[j]) i) b
    change ¬ (_ ≤ _) at hb
    rw [hd.1,hd.2,← balance] at hb
    change S (j + 1) < S j
    dsimp only [S]
    rw [hstep,← window_shift σ C m m]
    omega
  have hdesc (j : ℕ) (hj : j ≤ T + 1) : S j + j ≤ S 0 := by
    induction j with
    | zero => simp
    | succ j ih =>
      have hp := ih (by omega)
      have hq := hdesc_step j (by omega)
      omega
  obtain ⟨b⟩ := inh ((τ^[T + 1]) i)
  have hc := neighborhood_capacity (A ((τ^[T + 1]) i)) (hA _) b
  rw [← balance] at hc
  have hl := window_last σ C inh m hm ((τ^[T]) i)
  rw [← hstep] at hl
  have hcap : 2 * outDegree (A ((τ^[T + 1]) i)) b + m ≤ S T := by
    change _ ≤ S T at hl
    omega
  have hmin' := hmin ⟨(τ^[T + 1]) i,b⟩
  change δ ≤ _ at hmin'
  rw [(mstep_degrees σ m hm A hn inh ((τ^[T + 1]) i) b).1] at hmin'
  change δ ≤ outDegree (A ((τ^[T + 1]) i)) b + S (T + 1) at hmin'
  have hp := hdesc T (by omega)
  have hq := hdesc (T + 1) (by omega)
  change 3 * (T + d) + m + 2 ≤ δ
  omega

/-- Every minimum root reaches a Seymour vertex within the corrected radius,
with floor division, both truncated subtractions, and zero walks retained. -/
theorem mstep_minimum_root_bound {I : Type u} {C : I → Type v}
    [∀ i, Finite (C i)] (σ : I → I) (m : ℕ) (hm : 1 ≤ m)
    (A : (i : I) → C i → C i → Prop)
    (hn : ∀ i t, 1 ≤ t → t ≤ 2 * m → (σ^[t]) i ≠ i)
    (inh : ∀ i, Nonempty (C i))
    (hA : ∀ i, ∀ ⦃a b⦄, A i a b → ¬ A i b a)
    (balance : ∀ i a, outDegree (A i) a = secondDegree (A i) a)
    (i : I) (a : C i)
    (hmin : ∀ w, outDegree (composition (iterateWindow σ 0 m) A) ⟨i, a⟩ ≤
      outDegree (composition (iterateWindow σ 0 m) A) w) :
    ∃ k w, k ≤ ((outDegree (composition (iterateWindow σ 0 m) A) ⟨i, a⟩ -
        (m - 1)) / 3) - outDegree (A i) a ∧
      Walk (composition (iterateWindow σ 0 m) A) k ⟨i, a⟩ w ∧
      Good (composition (iterateWindow σ 0 m) A) w := by
  classical
  by_contra hfail
  have hb := mstep_bad_window_barrier σ m hm A hn inh hA balance i a
    (((outDegree (composition (iterateWindow σ 0 m) A) ⟨i, a⟩ -
      (m - 1)) / 3) - outDegree (A i) a) hmin (by
        intro k hk w hw hg
        exact hfail ⟨k,w,hk,hw,hg⟩)
  omega

end D5.S3.Combinatorics.Graph.SeymourSharpness.Mstep
