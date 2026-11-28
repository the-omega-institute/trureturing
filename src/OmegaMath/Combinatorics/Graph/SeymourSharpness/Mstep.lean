module

public import OmegaMath.Combinatorics.Graph.SeymourSharpness.Functional

/-! Omega original.
# Rooted bounds in compositions over several successor fibers

Finite windows of a successor orbit define complete cross edges between
dependent finite fibers. No return through twice the window length separates
the first and exact second windows, without injectivity of the successor or
finiteness of its index type.
-/

@[expose] public section

set_option autoImplicit false

namespace Omega.Combinatorics.Graph.SeymourSharpness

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
  apply Equiv.ofBijective (fun z => ⟨⟨_,z.2⟩,l + z.1.val + 1,by omega,by omega,rfl⟩)
  constructor
  · rintro ⟨s,a⟩ ⟨t,b⟩ he
    have hx := congrArg (fun z => z.val.fst) he
    have hst : s = t := Fin.ext (by
      have := hi (by omega) (by omega) (by omega) (by omega) hx
      omega)
    subst t
    have hab := (Sigma.mk.inj (congrArg Subtype.val he)).2
    exact congrArg (Sigma.mk s) (eq_of_heq hab)
  · rintro ⟨⟨j,b⟩,t,ht,htm,rfl⟩
    let s : Fin m := ⟨t - l - 1,by omega⟩
    have he : l + s.val + 1 = t := by dsimp [s]; omega
    subst t
    exact ⟨⟨s,b⟩,rfl⟩

private theorem window_card {I : Type u} {C : I → Type v}
    [∀ i, Finite (C i)] (σ : I → I) (l m : ℕ) (i : I)
    (hi : ∀ ⦃s t : ℕ⦄, l < s → s ≤ l + m → l < t → t ≤ l + m →
      (σ^[s]) i = (σ^[t]) i → s = t) :
    Nat.card {z : Σ j, C j // iterateWindow σ l m i z.1} =
      windowSize σ C l m i := by
  classical
  rw [Nat.card_congr (windowEquiv σ l m i hi).symm, Nat.card_sigma]
  rfl

end Omega.Combinatorics.Graph.SeymourSharpness
