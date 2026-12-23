/- GID: D5/S3/FiniteGroups/CaminaFullIndex/CaminaFullIndex
   generality: G
   mirror-B: D5/B/S3/FiniteGroups/CaminaFullIndex/CaminaFullIndex
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Class-size lcm and the gcd of element centralizer orders. -/
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.Subgroup.Simple

/-! Class-size lcm and the gcd of element centralizer orders. -/

set_option autoImplicit false

/-!

The lcm is indexed by elements of the group, so repeated representatives of
a conjugacy class have the same contribution.
-/

namespace Camina

/-- The least common multiple of the sizes of the conjugacy classes. -/
noncomputable def classSizeLcm (G : Type*) [Group G] [Finite G] : ℕ :=
  letI := Fintype.ofFinite G
  Finset.univ.lcm fun x : G => (conjugatesOf x).ncard

/-- The greatest common divisor of the orders of the element centralizers. -/
noncomputable def centralizerGcd (G : Type*) [Group G] [Finite G] : ℕ :=
  letI := Fintype.ofFinite G
  Finset.univ.gcd fun x : G => Nat.card (Subgroup.centralizer ({x} : Set G))

/-- A finite group has full index when its class-size lcm equals its order. -/
def FullIndex (G : Type*) [Group G] [Finite G] : Prop :=
  classSizeLcm G = Nat.card G

/-- In the center-free case, this is the paper's predicate for a quasi-central prime. -/
def QuasiCentralPrime (G : Type*) [Group G] (p : ℕ) : Prop :=
  Nat.Prime p ∧ ∀ x : G, p ∣ Nat.card (Subgroup.centralizer ({x} : Set G))

private theorem finset_lcm_div_eq_div_gcd {ι : Type*} {s : Finset ι}
    (hs : s.Nonempty) (n : ℕ) (f : ι → ℕ) (hd : ∀ i ∈ s, f i ∣ n) :
    s.lcm (fun i => n / f i) = n / s.gcd f := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simp
  | cons i t hi ht ih =>
    rw [Finset.cons_eq_insert, Finset.lcm_insert, Finset.gcd_insert]
    have ht' : ∀ j ∈ t, f j ∣ n := fun j hj => hd j (Finset.mem_cons.mpr (Or.inr hj))
    rw [ih ht']
    obtain ⟨j, hj⟩ := ht
    exact Nat.div_lcm_eq_div_gcd
      (hd i (Finset.mem_cons.mpr (Or.inl rfl))) ((Finset.gcd_dvd hj).trans (ht' j hj))

variable {G : Type*} [Group G] [Finite G]

theorem card_centralizer_eq_of_isConj {x y : G} (h : IsConj x y) :
    Nat.card (Subgroup.centralizer ({x} : Set G)) =
      Nat.card (Subgroup.centralizer ({y} : Set G)) := by
  have hcard (z : G) : Nat.card (Subgroup.centralizer ({z} : Set G)) =
      Nat.card G / (conjugatesOf z).ncard := by
    rw [← Subgroup.index_centralizer_eq_ncard]
    exact Nat.eq_div_of_mul_eq_right
      (Subgroup.index_ne_zero_of_finite (H := Subgroup.centralizer ({z} : Set G)))
      (Subgroup.index_mul_card _)
  rw [hcard x, hcard y, isConj_iff_conjugatesOf_eq.mp h]

theorem classSizeLcm_eq_card_div_centralizerGcd :
    classSizeLcm G = Nat.card G / centralizerGcd G := by
  classical
  let _ := Fintype.ofFinite G
  unfold classSizeLcm centralizerGcd
  change (Finset.univ : Finset G).lcm _ = _
  calc
    Finset.univ.lcm (fun x : G => (conjugatesOf x).ncard) =
        Finset.univ.lcm (fun x : G =>
          Nat.card G / Nat.card (Subgroup.centralizer ({x} : Set G))) := by
      apply Finset.lcm_congr rfl
      intro x _
      rw [← Subgroup.index_centralizer_eq_ncard]
      exact Nat.eq_div_of_mul_eq_right Nat.card_pos.ne'
        (Subgroup.card_mul_index _)
    _ = _ := finset_lcm_div_eq_div_gcd Finset.univ_nonempty _ _
      (fun x _ => Subgroup.card_subgroup_dvd_card (Subgroup.centralizer ({x} : Set G)))

theorem dvd_centralizerGcd_iff {d : ℕ} :
    d ∣ centralizerGcd G ↔ ∀ x : G, d ∣ Nat.card (Subgroup.centralizer ({x} : Set G)) := by
  classical
  let _ := Fintype.ofFinite G
  unfold centralizerGcd
  rw [Finset.dvd_gcd_iff]
  simp only [Finset.mem_univ, true_implies]

private theorem centralizerGcd_dvd_card : centralizerGcd G ∣ Nat.card G :=
  ((dvd_centralizerGcd_iff (G := G)).mp dvd_rfl 1).trans
    (Subgroup.card_subgroup_dvd_card _)

theorem card_div_classSizeLcm_eq_centralizerGcd :
    Nat.card G / classSizeLcm G = centralizerGcd G := by
  rw [classSizeLcm_eq_card_div_centralizerGcd,
    Nat.div_div_self centralizerGcd_dvd_card Nat.card_pos.ne']

private theorem fullIndex_iff_centralizerGcd_eq_one : FullIndex G ↔ centralizerGcd G = 1 := by
  constructor
  · intro h
    rw [← card_div_classSizeLcm_eq_centralizerGcd, show classSizeLcm G = Nat.card G from h]
    exact Nat.div_self Nat.card_pos
  · intro h
    unfold FullIndex
    rw [classSizeLcm_eq_card_div_centralizerGcd, h, Nat.div_one]

private theorem not_fullIndex_of_dvd_all_centralizers {d : ℕ} (hd : 1 < d)
    (h : ∀ x : G, d ∣ Nat.card (Subgroup.centralizer ({x} : Set G))) : ¬ FullIndex G := by
  intro hfull
  have hdvd := dvd_centralizerGcd_iff.mpr h
  rw [fullIndex_iff_centralizerGcd_eq_one.mp hfull] at hdvd
  exact (Nat.ne_of_gt hd) (Nat.dvd_one.mp hdvd)

/-- This refutes the two alternatives in Conjecture 1 for an almost simple
group once an odd prime dividing every centralizer order has been exhibited. -/
theorem not_fullIndex_or_only_two_of_odd_prime {p : ℕ} (hp : Nat.Prime p) (hp₂ : p ≠ 2)
    (h : ∀ x : G, p ∣ Nat.card (Subgroup.centralizer ({x} : Set G))) :
    ¬ (FullIndex G ∨
      (¬ IsSimpleGroup G ∧ QuasiCentralPrime G 2 ∧
        ∀ r, QuasiCentralPrime G r → r = 2)) := by
  rintro (hfull | ⟨_, _, honly⟩)
  · exact not_fullIndex_of_dvd_all_centralizers hp.one_lt h hfull
  · exact hp₂ (honly p ⟨hp, h⟩)

/-- Two centralizer orders suffice to identify the gcd when their gcd is already
a common divisor of all the centralizer orders. -/
theorem centralizerGcd_eq_of_two_witnesses (u z : G) {d : ℕ}
    (h : ∀ x : G, d ∣ Nat.card (Subgroup.centralizer ({x} : Set G)))
    (huz : Nat.gcd (Nat.card (Subgroup.centralizer ({u} : Set G)))
      (Nat.card (Subgroup.centralizer ({z} : Set G))) = d) :
    centralizerGcd G = d := by
  have hall := (dvd_centralizerGcd_iff (G := G) (d := centralizerGcd G)).mp dvd_rfl
  exact Nat.dvd_antisymm (huz ▸ Nat.dvd_gcd (hall u) (hall z))
    (dvd_centralizerGcd_iff.mpr h)

section Semidirect

variable {N A : Type*} [Group N] [Group A] {φ : A →* MulAut N}

open SemidirectProduct

private theorem mem_centralizer_semidirect_iff (y x : N ⋊[φ] A) :
    y ∈ Subgroup.centralizer ({x} : Set (N ⋊[φ] A)) ↔
      y.left * φ y.right x.left = x.left * φ x.right y.left ∧
        y.right * x.right = x.right * y.right := by
  rw [Subgroup.mem_centralizer_singleton_iff]
  exact ⟨fun h => ⟨congrArg SemidirectProduct.left h, congrArg SemidirectProduct.right h⟩,
    fun h => SemidirectProduct.ext h.1 h.2⟩

private theorem mem_centralizer_inl_iff (y : N ⋊[φ] A) (x : N) :
    y ∈ Subgroup.centralizer ({(inl x : N ⋊[φ] A)} : Set (N ⋊[φ] A)) ↔
      y.left * φ y.right x = x * y.left := by
  simp [mem_centralizer_semidirect_iff]

/-- The outer coset labelled by `a` meets the centralizer of a base-group
element exactly when `a` fixes its conjugacy class in the base group. -/
private theorem mem_projection_centralizer_inl_iff (x : N) (a : A) :
    a ∈ (Subgroup.centralizer ({(inl x : N ⋊[φ] A)} : Set (N ⋊[φ] A))).map
      (rightHom : N ⋊[φ] A →* A) ↔ IsConj (φ a x) x := by
  rw [Subgroup.mem_map, isConj_iff]
  constructor
  · rintro ⟨⟨n, b⟩, hb, rfl⟩
    exact ⟨n, mul_inv_eq_iff_eq_mul.mpr ((mem_centralizer_inl_iff _ x).mp hb)⟩
  · rintro ⟨n, hn⟩
    exact ⟨⟨n, a⟩, (mem_centralizer_inl_iff _ x).mpr (mul_inv_eq_iff_eq_mul.mp hn), rfl⟩

/-- Any divisor of the order of the projected element divides the order of
the centralizer of the original element. -/
private theorem dvd_card_centralizer_of_dvd_orderOf_right (x : N ⋊[φ] A) {d : ℕ}
    (hd : d ∣ orderOf x.right) : d ∣ Nat.card (Subgroup.centralizer ({x} : Set (N ⋊[φ] A))) :=
  hd.trans ((orderOf_map_dvd (rightHom : N ⋊[φ] A →* A) x).trans
    (Subgroup.orderOf_dvd_natCard _ (Subgroup.mem_centralizer_singleton_iff.mpr rfl)))

theorem prime_dvd_card_centralizer_of_right_ne_one (x : N ⋊[φ] A) {p : ℕ}
    (hp : Nat.Prime p) (hA : Nat.card A = p) (hx : x.right ≠ 1) :
    p ∣ Nat.card (Subgroup.centralizer ({x} : Set (N ⋊[φ] A))) := by
  have hd : orderOf x.right ∣ p := hA ▸ orderOf_dvd_natCard x.right
  have he := ((Nat.dvd_prime hp).mp hd).resolve_left (fun h => hx (orderOf_eq_one_iff.mp h))
  exact dvd_card_centralizer_of_dvd_orderOf_right x (he ▸ dvd_rfl)

/-- The centralizer order of a base-group element is its base centralizer order
times the order of the outer conjugacy-class stabilizer. -/
theorem card_centralizer_inl (x : N) :
    Nat.card (Subgroup.centralizer ({(inl x : N ⋊[φ] A)} : Set (N ⋊[φ] A))) =
      Nat.card (Subgroup.centralizer ({x} : Set N)) *
        Nat.card ((Subgroup.centralizer ({(inl x : N ⋊[φ] A)} : Set (N ⋊[φ] A))).map
          (rightHom : N ⋊[φ] A →* A)) := by
  let C := Subgroup.centralizer ({(inl x : N ⋊[φ] A)} : Set (N ⋊[φ] A))
  let projection := (rightHom : N ⋊[φ] A →* A).subgroupMap C
  let e : projection.ker ≃ Subgroup.centralizer ({x} : Set N) :=
    { toFun := fun y => ⟨y.1.1.left, by
        have hy : y.1.1.right = 1 := congrArg Subtype.val y.2
        have hcomm := (mem_centralizer_inl_iff y.1.1 x).mp y.1.2
        exact Subgroup.mem_centralizer_singleton_iff.mpr (by simpa [hy] using hcomm)⟩
      invFun := fun n => ⟨⟨inl n.1, (mem_centralizer_inl_iff _ x).mpr
        (by simpa using Subgroup.mem_centralizer_singleton_iff.mp n.2)⟩, rfl⟩
      left_inv := fun y => by
        have hy : y.1.1.right = 1 := congrArg Subtype.val y.2
        apply Subtype.ext
        apply Subtype.ext
        exact SemidirectProduct.ext rfl hy.symm
      right_inv := fun _ => rfl }
  have hcard := Subgroup.card_ker_mul_card_of_surjective
    ((rightHom : N ⋊[φ] A →* A).subgroupMap_surjective C)
  change Nat.card projection.ker * _ = Nat.card C at hcard
  rw [Nat.card_congr e] at hcard
  exact hcard.symm

/-- If no nonidentity outer element preserves the conjugacy class, the
centralizer has the same order as in the base group. -/
theorem card_centralizer_inl_of_no_outer_conjugacy (x : N)
    (hx : ∀ a : A, IsConj (φ a x) x → a = 1) :
    Nat.card (Subgroup.centralizer ({(inl x : N ⋊[φ] A)} : Set (N ⋊[φ] A))) =
      Nat.card (Subgroup.centralizer ({x} : Set N)) := by
  rw [card_centralizer_inl]
  have hbot :
      (Subgroup.centralizer ({(inl x : N ⋊[φ] A)} : Set (N ⋊[φ] A))).map
        (rightHom : N ⋊[φ] A →* A) = ⊥ := by
    apply bot_unique
    intro a ha
    exact Subgroup.mem_bot.mpr (hx a ((mem_projection_centralizer_inl_iff x a).mp ha))
  rw [hbot, Subgroup.card_bot, mul_one]

/-- If the outer group preserves the conjugacy class, the full outer order
contributes to the centralizer. -/
theorem card_centralizer_inl_of_all_outer_conjugacy (x : N)
    (hx : ∀ a : A, IsConj (φ a x) x) :
    Nat.card (Subgroup.centralizer ({(inl x : N ⋊[φ] A)} : Set (N ⋊[φ] A))) =
      Nat.card (Subgroup.centralizer ({x} : Set N)) * Nat.card A := by
  rw [card_centralizer_inl]
  have htop :
      (Subgroup.centralizer ({(inl x : N ⋊[φ] A)} : Set (N ⋊[φ] A))).map
        (rightHom : N ⋊[φ] A →* A) = ⊤ := by
    apply top_unique
    intro a _
    exact (mem_projection_centralizer_inl_iff x a).mpr (hx a)
  rw [htop, Subgroup.card_top]

end Semidirect


end Camina
