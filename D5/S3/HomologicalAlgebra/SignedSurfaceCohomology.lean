/- GID: D5/S3/HomologicalAlgebra/SignedSurfaceCohomology
   generality: G
   mirror-B: D5/B/S3/HomologicalAlgebra/SignedSurfaceCohomology
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Second cohomology of a signed cell surface with removed faces, and the order of its first cohomology. -/

import D5.S3.HomologicalAlgebra.SurfaceFaceRemoval
import Mathlib.Algebra.BigOperators.GroupWithZero.Action
import Mathlib.Data.Int.Order.Units
import Mathlib.GroupTheory.Index

/-!
The data are combinatorial. Every edge records the face on its left, the face on its right and a
sign, and its two ends. The sign is `1` when the two faces run along the edge in opposite
directions and `-1` when they run along it in the same direction. The constant sign `1` gives the
curl of `SurfaceFaceRemoval`. A general sign also covers nonorientable surfaces.

A finite cell structure on a closed surface provides such data. The converse fails: faces need not
be discs, and surfaces may be pinched together at a vertex. No connectedness is assumed, and any
set of faces may be removed.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.HomologicalAlgebra.SignedSurfaceCohomology

open D5.S3.HomologicalAlgebra.SurfaceFaceRemoval (curl linked mem_range_curl_iff)

variable {E F V G : Type*} [AddCommGroup G]

/-- The coboundary of a vertex function: the value at the head minus the value at the tail. -/
def gradient (tail head : E → V) : (V → G) →+ (E → G) where
  toFun g e := g (head e) - g (tail e)
  map_zero' := by ext; simp
  map_add' g h := by ext; simp only [Pi.add_apply]; abel

/-- The signed curl. An edge enters the face on its left with coefficient `1` and the face on
its right with coefficient `-σ e`. The constant sign `1` is the coherently oriented case. -/
def signedCurl [Fintype E] [DecidableEq F] (left right : E → F) (σ : E → ℤˣ) :
    (E → G) →+ (F → G) where
  toFun c f := ∑ e, ((if left e = f then c e else 0) - (if right e = f then σ e • c e else 0))
  map_zero' := by ext; simp
  map_add' c d := by
    ext f
    simp only [Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    split_ifs <;> (try rw [smul_add]) <;> abel

/-- The signed curl read only at the faces outside `S`. Its kernel consists of the cochains that
are closed once the faces in `S` are removed. -/
def curlOff [Fintype E] [DecidableEq F] (left right : E → F) (σ : E → ℤˣ) (S : Set F) :
    (E → G) →+ ({f // f ∉ S} → G) where
  toFun c f := signedCurl left right σ c f
  map_zero' := by ext; simp
  map_add' c d := by ext; simp

/-- The signs `ε` orient the face component `q`: after re-signing its faces by `ε`, every edge
of the component enters its two faces with opposite coefficients. -/
def Orients (left right : E → F) (σ : E → ℤˣ) (q : Quotient (linked left right))
    (ε : F → ℤˣ) : Prop :=
  ∀ e, Quotient.mk (linked left right) (left e) = q → ε (left e) = σ e * ε (right e)

/-- Signed faces are linked when a chain of shared edges carries one sign to the other. -/
private def signLinked (left right : E → F) (σ : E → ℤˣ) : Setoid (F × ℤˣ) :=
  linked (fun p : E × ℤˣ => (left p.1, p.2)) (fun p => (right p.1, σ p.1 * p.2))

variable (left right : E → F) (σ : E → ℤˣ)

private theorem signLinked_base {p q : F × ℤˣ} (h : signLinked left right σ p q) :
    linked left right p.1 q.1 := by
  induction h with
  | rel p q h => obtain ⟨e, rfl, rfl⟩ := h; exact .rel _ _ ⟨e.1, rfl, rfl⟩
  | refl p => exact .refl _
  | symm p q _ ih => exact .symm _ _ ih
  | trans p q r _ _ h₁ h₂ => exact .trans _ _ _ h₁ h₂

private theorem signLinked_mul (u : ℤˣ) {p q : F × ℤˣ} (h : signLinked left right σ p q) :
    signLinked left right σ (p.1, u * p.2) (q.1, u * q.2) := by
  induction h with
  | rel p q h =>
    obtain ⟨e, rfl, rfl⟩ := h
    exact .rel _ _ ⟨(e.1, u * e.2), rfl, by simp only [mul_left_comm]⟩
  | refl p => exact .refl _
  | symm p q _ ih => exact .symm _ _ ih
  | trans p q r _ _ h₁ h₂ => exact .trans _ _ _ h₁ h₂

private theorem exists_signLinked {f g : F} (h : linked left right f g) :
    ∃ s, signLinked left right σ (f, 1) (g, s) := by
  induction h with
  | rel f g h =>
    obtain ⟨e, rfl, rfl⟩ := h
    exact ⟨σ e * 1, .rel _ _ ⟨(e, 1), rfl, rfl⟩⟩
  | refl f => exact ⟨1, .refl _⟩
  | symm f g _ ih =>
    obtain ⟨s, hs⟩ := ih
    have := signLinked_mul left right σ s hs
    refine ⟨s, ?_⟩
    simpa using Setoid.symm' _ this
  | trans f g k _ _ h₁ h₂ =>
    obtain ⟨s, hs⟩ := h₁
    obtain ⟨t, ht⟩ := h₂
    exact ⟨s * t, Setoid.trans' _ hs (by simpa using signLinked_mul left right σ s ht)⟩

private theorem orients_signLinked {q : Quotient (linked left right)} {ε : F → ℤˣ}
    (hε : Orients left right σ q ε) {a b : F × ℤˣ} (h : signLinked left right σ a b) :
    Quotient.mk (linked left right) a.1 = q → ε a.1 * a.2 = ε b.1 * b.2 := by
  induction h with
  | rel a b h =>
    obtain ⟨e, rfl, rfl⟩ := h
    intro hq
    change ε (left e.1) * e.2 = ε (right e.1) * (σ e.1 * e.2)
    rw [hε e.1 hq]
    ac_rfl
  | refl a => exact fun _ => rfl
  | symm a b h ih =>
    intro hq
    exact (ih ((Quotient.sound (signLinked_base left right σ h)).trans hq)).symm
  | trans a b c h _ h₁ h₂ =>
    intro hq
    exact (h₁ hq).trans (h₂ ((Quotient.sound (signLinked_base left right σ h)).symm.trans hq))

/-- On a component without orientation some chain returns to `f` with the opposite sign. -/
private theorem signLinked_neg_of_not_orients (f : F)
    (h : ¬ ∃ ε, Orients left right σ (Quotient.mk (linked left right) f) ε) :
    signLinked left right σ (f, 1) (f, -1) := by
  classical
  by_contra hn
  let ε : F → ℤˣ := fun g =>
    if hg : linked left right f g then (exists_signLinked left right σ hg).choose else 1
  have hε {g : F} (hg : linked left right f g) :
      signLinked left right σ (f, 1) (g, ε g) := by
    simp only [ε, hg, dite_true]
    exact (exists_signLinked left right σ hg).choose_spec
  refine h ⟨ε, fun e he => ?_⟩
  have hl : linked left right f (left e) := Setoid.symm' _ (Quotient.exact he)
  have hr : linked left right f (right e) := Setoid.trans' _ hl (.rel _ _ ⟨e, rfl, rfl⟩)
  have h₁ : signLinked left right σ (f, 1) (right e, σ e * ε (left e)) :=
    Setoid.trans' _ (hε hl) (.rel _ _ ⟨(e, ε (left e)), rfl, rfl⟩)
  by_contra hne
  have h₂ : ε (right e) = -(σ e * ε (left e)) := by
    refine (Int.units_ne_iff_eq_neg.mp fun k => hne ?_)
    rw [k, ← mul_assoc, Int.units_mul_self, one_mul]
  refine hn (Setoid.trans' _ (hε hr) (Setoid.symm' _ ?_))
  rw [h₂]
  simpa using signLinked_mul left right σ (-1) h₁

section Curl

variable [Fintype E] [DecidableEq F]

/-- A chain of signed faces carries a cochain whose curl sits at its two ends. The curls of the
double cover provide it, and adding the two sheets with their signs brings it down. -/
private theorem exists_signed_transport [Fintype F] (x : G) {a b : F × ℤˣ}
    (h : signLinked left right σ a b) :
    ∃ c : E → G, signedCurl left right σ c =
      Pi.single a.1 (a.2 • x) - Pi.single b.1 (b.2 • x) := by
  classical
  let l : E × ℤˣ → F × ℤˣ := fun p => (left p.1, p.2)
  let r : E × ℤˣ → F × ℤˣ := fun p => (right p.1, σ p.1 * p.2)
  obtain ⟨c, hc⟩ := (mem_range_curl_iff l r (Pi.single a x - Pi.single b x : F × ℤˣ → G)).mpr
    (by
      intro f
      have : linked l r f a ↔ linked l r f b :=
        ⟨fun k => Setoid.trans' _ k h, fun k => Setoid.trans' _ k (Setoid.symm' _ h)⟩
      simp [Finset.sum_sub_distrib, this])
  refine ⟨fun e => ∑ s : ℤˣ, s • c (e, s), ?_⟩
  have down (f : F) : signedCurl left right σ (fun e => ∑ s : ℤˣ, s • c (e, s)) f =
      ∑ s : ℤˣ, s • curl l r c (f, s) := by
    change ∑ e, _ = ∑ s : ℤˣ, s • ∑ p : E × ℤˣ, _
    simp_rw [Finset.smul_sum]
    rw [Finset.sum_comm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun e _ => ?_
    rcases Int.units_eq_one_or (σ e) with k | k <;>
      by_cases h₁ : left e = f <;> by_cases h₂ : right e = f <;>
      simp [l, r, k, h₁, h₂, Units.neg_smul] <;> abel
  have single (a : F × ℤˣ) (f : F) :
      ∑ s : ℤˣ, s • (Pi.single a x : F × ℤˣ → G) (f, s) =
        (Pi.single a.1 (a.2 • x) : F → G) f := by
    obtain ⟨a, t⟩ := a
    rcases Int.units_eq_one_or t with rfl | rfl <;> by_cases h₁ : f = a <;>
      simp [Pi.single_apply, Prod.ext_iff, h₁, Units.neg_smul]
  ext f
  rw [down, hc]
  simp only [Pi.sub_apply, smul_sub, Finset.sum_sub_distrib, single]

open Classical in
private theorem sum_smul_curl [Fintype F] (q : Quotient (linked left right)) (ε : F → ℤˣ)
    (c : E → G) :
    ∑ f with Quotient.mk (linked left right) f = q, ε f • signedCurl left right σ c f =
      ∑ e, if Quotient.mk (linked left right) (left e) = q then
        ε (left e) • c e - (σ e * ε (right e)) • c e else 0 := by
  change ∑ f with _, ε f • ∑ e, _ = _
  simp_rw [Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  have he : Quotient.mk (linked left right) (left e) = Quotient.mk _ (right e) :=
    Quotient.sound (.rel _ _ ⟨e, rfl, rfl⟩)
  simp only [smul_sub, smul_ite, smul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq,
    Finset.mem_filter, Finset.mem_univ, true_and, ← he]
  split_ifs
  · rw [mul_comm, mul_smul]
  · exact sub_zero _

open Classical in
/-- Prescribed values off `S` are curls exactly when each component disjoint from `S` has an
even total, and total zero after any orientation. Components meeting `S` impose nothing. -/
private theorem exists_signedCurl_iff [Fintype F] (S : Set F) (v : F → G) :
    (∃ c : E → G, ∀ f, f ∉ S → signedCurl left right σ c f = v f) ↔
      ∀ q : Quotient (linked left right),
        (∀ f, Quotient.mk (linked left right) f = q → f ∉ S) →
          (∃ x : G, ∑ f with Quotient.mk (linked left right) f = q, v f = 2 • x) ∧
          ∀ ε, Orients left right σ q ε →
            ∑ f with Quotient.mk (linked left right) f = q, ε f • v f = 0 := by
  constructor
  · rintro ⟨c, hc⟩ q hq
    have hs (ε : F → ℤˣ) :
        ∑ f with Quotient.mk (linked left right) f = q, ε f • v f =
          ∑ f with Quotient.mk (linked left right) f = q,
            ε f • signedCurl left right σ c f :=
      Finset.sum_congr rfl fun f hf => by rw [hc f (hq f (Finset.mem_filter.mp hf).2)]
    refine ⟨⟨∑ e, if Quotient.mk (linked left right) (left e) = q then
      (if σ e = 1 then 0 else c e) else 0, ?_⟩, fun ε hε => ?_⟩
    · have := hs 1
      rw [sum_smul_curl] at this
      simp only [Pi.one_apply, one_smul, mul_one] at this
      rw [this, Finset.smul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rcases Int.units_eq_one_or (σ e) with h | h <;> simp [h, two_nsmul]
    · rw [hs, sum_smul_curl]
      refine Finset.sum_eq_zero fun e _ => ?_
      split_ifs with h
      · rw [hε e h, sub_self]
      · rfl
  · intro h
    let K : AddSubgroup (F → G) :=
      { carrier := {v | ∃ c : E → G, ∀ f, f ∉ S → signedCurl left right σ c f = v f}
        zero_mem' := ⟨0, by simp⟩
        add_mem' := by
          rintro v w ⟨c, hc⟩ ⟨d, hd⟩
          exact ⟨c + d, fun f hf => by rw [map_add, Pi.add_apply, hc f hf, hd f hf]; rfl⟩
        neg_mem' := by
          rintro v ⟨c, hc⟩
          exact ⟨-c, fun f hf => by rw [map_neg, Pi.neg_apply, hc f hf]; rfl⟩ }
    change v ∈ K
    have hroot (q : Quotient (linked left right)) :
        ∃ r, Quotient.mk (linked left right) r = q ∧
          ((∃ f, Quotient.mk (linked left right) f = q ∧ f ∈ S) → r ∈ S) := by
      by_cases hq : ∃ f, Quotient.mk (linked left right) f = q ∧ f ∈ S
      · obtain ⟨f, hf, hS⟩ := hq
        exact ⟨f, hf, fun _ => hS⟩
      · exact ⟨q.out, Quotient.out_eq q, fun k => (hq k).elim⟩
    choose r hr hrS using hroot
    let ρ : F → F := fun f => r (Quotient.mk _ f)
    choose s hs using fun f => exists_signLinked left right σ
      (Quotient.exact (hr (Quotient.mk (linked left right) f)).symm)
    have move (f : F) : Pi.single f (v f) - Pi.single (ρ f) (s f • v f) ∈ K := by
      obtain ⟨c, hc⟩ := exists_signed_transport left right σ (v f) (hs f)
      exact ⟨c, fun g _ => by rw [hc]; simp [ρ]⟩
    have hv : v = ∑ f, (Pi.single f (v f) - Pi.single (ρ f) (s f • v f)) +
        ∑ q, (Pi.single (r q)
          (∑ f with Quotient.mk (linked left right) f = q, s f • v f) : F → G) := by
      rw [Finset.sum_sub_distrib, Finset.univ_sum_single]
      have : ∑ f, (Pi.single (ρ f) (s f • v f) : F → G) = ∑ q, Pi.single (r q)
          (∑ f with Quotient.mk (linked left right) f = q, s f • v f) := by
        rw [← Finset.sum_fiberwise (s := Finset.univ)
          (g := fun f => Quotient.mk (linked left right) f)]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [← AddMonoidHom.single_apply, map_sum]
        refine Finset.sum_congr rfl fun f hf => ?_
        simp [ρ, (Finset.mem_filter.mp hf).2]
      rw [this, sub_add_cancel]
    rw [hv]
    refine K.add_mem (K.sum_mem fun f _ => move f) (K.sum_mem fun q _ => ?_)
    by_cases hq : ∃ f, Quotient.mk (linked left right) f = q ∧ f ∈ S
    · refine ⟨0, fun g hg => ?_⟩
      have : g ≠ r q := fun k => hg (by rw [k]; exact hrS q hq)
      rw [Pi.single_eq_of_ne this]
      simp
    · obtain ⟨⟨x, hx⟩, ho⟩ := h q fun f hf hS => hq ⟨f, hf, hS⟩
      by_cases hor : ∃ ε, Orients left right σ q ε
      · obtain ⟨ε, hε⟩ := hor
        have : ∑ f with Quotient.mk (linked left right) f = q, s f • v f = 0 := by
          rw [← smul_zero (ε (r q)), ← ho ε hε, Finset.smul_sum]
          refine Finset.sum_congr rfl fun f hf => ?_
          have hf := (Finset.mem_filter.mp hf).2
          have := orients_signLinked left right σ hε (hs f) hf
          simp only [mul_one, hf] at this
          rw [this, smul_smul, ← mul_assoc, Int.units_mul_self, one_mul]
        rw [this, Pi.single_zero]
        exact K.zero_mem
      · have hl : signLinked left right σ (r q, 1) (r q, -1) := by
          rw [← hr q] at hor
          exact signLinked_neg_of_not_orients left right σ _ hor
        have hy : ∑ f with Quotient.mk (linked left right) f = q, s f • v f =
            2 • (x - ∑ f with Quotient.mk (linked left right) f = q,
              if s f = 1 then 0 else v f) := by
          rw [smul_sub, ← hx, Finset.smul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun f _ => ?_
          rcases Int.units_eq_one_or (s f) with h | h
          · simp [h]
          · simp [h, two_nsmul]
        rw [hy]
        obtain ⟨c, hc⟩ := exists_signed_transport left right σ (x - ∑ f with
          Quotient.mk (linked left right) f = q, if s f = 1 then 0 else v f) hl
        refine ⟨c, fun g _ => ?_⟩
        rw [hc, one_smul, Units.neg_smul, one_smul, Pi.single_neg, sub_neg_eq_add, two_nsmul,
          Pi.single_add]

end Curl

/-- A vertex function has zero gradient exactly when it is constant on edge components. -/
private theorem gradient_eq_zero_iff (tail head : E → V) (g : V → G) :
    gradient tail head g = 0 ↔ ∀ a b, linked tail head a b → g a = g b := by
  constructor
  · intro h a b hab
    induction hab with
    | rel a b k => obtain ⟨e, rfl, rfl⟩ := k; exact (sub_eq_zero.mp (congrFun h e)).symm
    | refl a => rfl
    | symm a b _ ih => exact ih.symm
    | trans a b c _ _ h₁ h₂ => exact h₁.trans h₂
  · intro h
    ext e
    exact sub_eq_zero.mpr (h _ _ (.rel _ _ ⟨e, rfl, rfl⟩)).symm

private theorem card_ker_gradient [Finite V] (tail head : E → V) :
    Nat.card (gradient tail head : (V → G) →+ (E → G)).ker =
      Nat.card G ^ Nat.card (Quotient (linked tail head)) := by
  rw [← Nat.card_fun]
  refine Nat.card_congr
    { toFun := fun g => Quotient.lift g.1 ((gradient_eq_zero_iff tail head _).mp g.2)
      invFun := fun g => ⟨fun a => g (Quotient.mk _ a),
        (gradient_eq_zero_iff tail head _).mpr fun a b h => congrArg g (Quotient.sound h)⟩
      left_inv := fun g => rfl
      right_inv := fun g => by ext q; induction q using Quotient.ind; rfl }

/-- Components disjoint from `S` that admit an orientation. -/
abbrev OrientableComponent (S : Set F) : Type _ :=
  {q : Quotient (linked left right) //
    (∀ f, Quotient.mk (linked left right) f = q → f ∉ S) ∧ ∃ ε, Orients left right σ q ε}

/-- Components disjoint from `S` that admit no orientation. -/
abbrev NonorientableComponent (S : Set F) : Type _ :=
  {q : Quotient (linked left right) //
    (∀ f, Quotient.mk (linked left right) f = q → f ∉ S) ∧ ¬ ∃ ε, Orients left right σ q ε}

private theorem card_mod_two [Finite G] :
    Nat.card (G ⧸ (nsmulAddMonoidHom 2 : G →+ G).range) = Nat.card {x : G // 2 • x = 0} := by
  have h₁ := AddSubgroup.card_ker_mul_card_range (nsmulAddMonoidHom 2 : G →+ G)
  have h₂ := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup
    (nsmulAddMonoidHom 2 : G →+ G).range
  exact Nat.eq_of_mul_eq_mul_right Nat.card_pos (h₂.symm.trans h₁.symm)

/-- Restriction to the faces outside `S`. -/
private def restrict (S : Set F) : (F → G) →+ ({f // f ∉ S} → G) where
  toFun v f := v f
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem restrict_surjective (S : Set F) :
    Function.Surjective (restrict S : (F → G) →+ _) := by
  classical
  exact fun w => ⟨fun f => if h : f ∈ S then 0 else w ⟨f, h⟩,
    funext fun f => dite_eq_right f.2⟩

open Classical in
/-- Oriented totals of the closed orientable components, and totals modulo doubles of the closed
nonorientable ones. -/
private noncomputable def totals [Fintype F] (S : Set F)
    (ε : OrientableComponent left right σ S → F → ℤˣ) :
    (F → G) →+ (OrientableComponent left right σ S → G) ×
      (NonorientableComponent left right σ S → G ⧸ (nsmulAddMonoidHom 2 : G →+ G).range) where
  toFun v :=
    (fun q => ∑ f with Quotient.mk (linked left right) f = q.1, ε q f • v f,
     fun q => QuotientAddGroup.mk (∑ f with Quotient.mk (linked left right) f = q.1, v f))
  map_zero' := by ext <;> simp
  map_add' v w := by ext <;> simp [Finset.sum_add_distrib]

private theorem ker_totals [Fintype E] [DecidableEq F] [Fintype F] (S : Set F)
    (ε : OrientableComponent left right σ S → F → ℤˣ)
    (hε : ∀ q, Orients left right σ q.1 (ε q)) :
    (totals left right σ S ε : (F → G) →+ _).ker =
      (curlOff left right σ S : (E → G) →+ _).range.comap (restrict S) := by
  classical
  ext v
  have h₁ : v ∈ (curlOff left right σ S : (E → G) →+ _).range.comap (restrict S) ↔
      ∃ c : E → G, ∀ f, f ∉ S → signedCurl left right σ c f = v f :=
    exists_congr fun c => ⟨fun h f hf => congrFun h ⟨f, hf⟩, fun h => funext fun f => h f f.2⟩
  rw [h₁, exists_signedCurl_iff, AddMonoidHom.mem_ker]
  constructor
  · intro h q hq
    by_cases ho : ∃ ε, Orients left right σ q ε
    · let o := ε ⟨q, hq, ho⟩
      have hz : ∑ f with Quotient.mk (linked left right) f = q, o f • v f = 0 :=
        congrFun (congrArg Prod.fst h) ⟨q, hq, ho⟩
      refine ⟨⟨∑ f with Quotient.mk (linked left right) f = q,
        if o f = 1 then 0 else v f, ?_⟩, fun η hη => ?_⟩
      · refine (sub_zero _).symm.trans ((congrArg (HSub.hSub _) hz).symm.trans ?_)
        rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun f _ => ?_
        rcases Int.units_eq_one_or (o f) with k | k <;> simp [k, two_nsmul, Units.neg_smul]
      · have hq' : Quotient.mk (linked left right) q.out = q := Quotient.out_eq q
        have key (f : F) (hf : Quotient.mk (linked left right) f = q) :
            η f = (η q.out * o q.out) * o f := by
          obtain ⟨t, ht⟩ :=
            exists_signLinked left right σ (Quotient.exact (hf.trans hq'.symm))
          have a := orients_signLinked left right σ hη ht hf
          have b := orients_signLinked left right σ (hε ⟨q, hq, ho⟩) ht hf
          simp only [mul_one] at a b
          rw [a, show o f = o q.out * t from b]
          calc η q.out * t = η q.out * (o q.out * o q.out) * t := by
                rw [Int.units_mul_self, mul_one]
            _ = _ := by ac_rfl
        rw [← smul_zero (η q.out * o q.out), ← hz, Finset.smul_sum]
        refine Finset.sum_congr rfl fun f hf => ?_
        rw [key f (Finset.mem_filter.mp hf).2, mul_smul _ (o f)]
    · obtain ⟨x, hx⟩ := (QuotientAddGroup.eq_zero_iff _).mp
        (congrFun (congrArg Prod.snd h) ⟨q, hq, ho⟩)
      exact ⟨⟨x, hx.symm⟩, fun η hη => (ho ⟨η, hη⟩).elim⟩
  · intro h
    refine Prod.ext (funext fun q => (h q.1 q.2.1).2 _ (hε q)) (funext fun q => ?_)
    obtain ⟨x, hx⟩ := (h q.1 q.2.1).1
    exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨x, hx.symm⟩

private theorem totals_surjective [Fintype F] (S : Set F)
    (ε : OrientableComponent left right σ S → F → ℤˣ) :
    Function.Surjective (totals left right σ S ε : (F → G) →+ _) := by
  classical
  rintro ⟨a, b⟩
  let val : Quotient (linked left right) → G := fun q =>
    if h : (∀ f, Quotient.mk (linked left right) f = q → f ∉ S) ∧
        ∃ ε, Orients left right σ q ε then ε ⟨q, h⟩ q.out • a ⟨q, h⟩
    else if h : (∀ f, Quotient.mk (linked left right) f = q → f ∉ S) ∧
        ¬ ∃ ε, Orients left right σ q ε then (b ⟨q, h⟩).out else 0
  let v : F → G := fun f =>
    if f = (Quotient.mk (linked left right) f).out then val (Quotient.mk _ f) else 0
  have hv (q : Quotient (linked left right)) (u : F → ℤˣ) :
      ∑ f with Quotient.mk (linked left right) f = q, u f • v f = u q.out • val q := by
    have hq' : Quotient.mk (linked left right) q.out = q := Quotient.out_eq q
    rw [Finset.sum_eq_single q.out]
    · simp only [v, hq', ite_true]
    · intro f hf hne
      have hf := (Finset.mem_filter.mp hf).2
      simp only [v, hf, hne, ite_false, smul_zero]
    · intro h
      exact (h (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq'⟩)).elim
  refine ⟨v, Prod.ext (funext fun q => ?_) (funext fun q => ?_)⟩
  · refine (hv q.1 (ε q)).trans ?_
    rw [show val q.1 = ε q q.1.out • a q from dite_eq_left q.2, smul_smul, Int.units_mul_self,
      one_smul]
  · have := hv q.1 1
    simp only [Pi.one_apply, one_smul] at this
    refine (congrArg QuotientAddGroup.mk this).trans ?_
    rw [show val q.1 = (b q).out from
      (dite_eq_right fun h => q.2.2 h.2).trans (dite_eq_left q.2)]
    exact Quotient.out_eq _

open Classical in
/-- Second cohomology with the faces in `S` removed, for every coefficient group. An orientable
component disjoint from `S` contributes its oriented total, a nonorientable one contributes its
total modulo doubles, and a component meeting `S` contributes nothing. -/
theorem second_cohomology [Fintype E] [DecidableEq F] [Fintype F] (S : Set F)
    (ε : OrientableComponent left right σ S → F → ℤˣ)
    (hε : ∀ q, Orients left right σ q.1 (ε q)) :
    ∃ φ : ({f // f ∉ S} → G) ⧸ (curlOff left right σ S : (E → G) →+ _).range ≃+
        (OrientableComponent left right σ S → G) ×
          (NonorientableComponent left right σ S → G ⧸ (nsmulAddMonoidHom 2 : G →+ G).range),
      ∀ v : F → G, φ (QuotientAddGroup.mk fun f => v f) =
        (fun q => ∑ f with Quotient.mk (linked left right) f = q.1, ε q f • v f,
         fun q => QuotientAddGroup.mk
          (∑ f with Quotient.mk (linked left right) f = q.1, v f)) := by
  let D : (E → G) →+ ({f // f ∉ S} → G) := curlOff left right σ S
  let Φ : (F → G) →+ _ := totals left right σ S ε
  let π := (QuotientAddGroup.mk' D.range).comp (restrict S)
  have hπ : Function.Surjective π :=
    (QuotientAddGroup.mk'_surjective D.range).comp (restrict_surjective S)
  have hk : π.ker = Φ.ker := by
    rw [ker_totals left right σ S ε hε, ← AddMonoidHom.comap_ker, QuotientAddGroup.ker_mk']
  let e := QuotientAddGroup.quotientKerEquivOfSurjective π hπ
  refine ⟨e.symm.trans ((QuotientAddGroup.quotientAddEquivOfEq hk).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective Φ (totals_surjective left right σ S ε))),
    fun v => ?_⟩
  have : e.symm (QuotientAddGroup.mk fun f => v f) = QuotientAddGroup.mk v :=
    e.symm_apply_eq.mpr rfl
  rw [AddEquiv.trans_apply, this]
  rfl

/-- First cohomology with the faces in `S` removed, for every finite coefficient group. Every
vertex and every face off `S` costs one factor of the group; every edge, every edge component and
every closed orientable component gives one. A closed nonorientable component gives only the
two-torsion. The count holds exactly when gradients are closed off `S`. -/
theorem card_first_cohomology [Fintype E] [DecidableEq F] [Finite F] [Finite V] [Finite G]
    (tail head : E → V) (S : Set F) :
    (∀ g : V → G, curlOff left right σ S (gradient tail head g) = 0) ↔
      Nat.card ((curlOff left right σ S : (E → G) →+ _).ker ⧸
          (gradient tail head : (V → G) →+ (E → G)).range.addSubgroupOf
            (curlOff left right σ S).ker) *
        Nat.card G ^ (Nat.card V + Nat.card {f // f ∉ S}) =
      Nat.card G ^ (Nat.card E + Nat.card (Quotient (linked tail head)) +
          Nat.card (OrientableComponent left right σ S)) *
        Nat.card {x : G // 2 • x = 0} ^ Nat.card (NonorientableComponent left right σ S) := by
  have : Fintype F := Fintype.ofFinite F
  let D : (E → G) →+ ({f // f ∉ S} → G) := curlOff left right σ S
  let I := (gradient tail head : (V → G) →+ (E → G)).range
  obtain ⟨φ, -⟩ := second_cohomology (G := G) left right σ S (fun q => q.2.2.choose)
    fun q => q.2.2.choose_spec
  have hI : Nat.card (I.addSubgroupOf D.ker) = Nat.card (I ⊓ D.ker : AddSubgroup (E → G)) := by
    rw [← AddSubgroup.inf_addSubgroupOf_right]
    exact Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe inf_le_right).toEquiv
  have h₁ := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup (I.addSubgroupOf D.ker)
  rw [hI] at h₁
  have h₂ := AddSubgroup.card_ker_mul_card_range (gradient tail head : (V → G) →+ (E → G))
  rw [card_ker_gradient, Nat.card_fun] at h₂
  have h₃ := AddSubgroup.card_ker_mul_card_range D
  rw [Nat.card_fun, h₁] at h₃
  have h₄ := AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup D.range
  rw [Nat.card_congr φ.toEquiv, Nat.card_prod, Nat.card_fun, Nat.card_fun, Nat.card_fun,
    card_mod_two] at h₄
  have : Nonempty {x : G // 2 • x = 0} := ⟨⟨0, smul_zero 2⟩⟩
  let P := Nat.card (D.ker ⧸ I.addSubgroupOf D.ker) * Nat.card D.range *
    Nat.card G ^ Nat.card (Quotient (linked tail head)) *
    Nat.card G ^ Nat.card (OrientableComponent left right σ S) *
    Nat.card {x : G // 2 • x = 0} ^ Nat.card (NonorientableComponent left right σ S)
  have hP : 0 < P := by
    have hG : 0 < Nat.card G := Nat.card_pos
    have hT : 0 < Nat.card {x : G // 2 • x = 0} := Nat.card_pos
    have ha : 0 < Nat.card (D.ker ⧸ I.addSubgroupOf D.ker) := Nat.card_pos
    have hr : 0 < Nat.card D.range := Nat.card_pos
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ha hr) (Nat.pow_pos hG))
      (Nat.pow_pos hG)) (Nat.pow_pos hT)
  have hl : Nat.card (D.ker ⧸ I.addSubgroupOf D.ker) *
      Nat.card G ^ (Nat.card V + Nat.card {f // f ∉ S}) = P * Nat.card I := by
    rw [pow_add, ← h₂, h₄]
    ring
  have hr : Nat.card G ^ (Nat.card E + Nat.card (Quotient (linked tail head)) +
      Nat.card (OrientableComponent left right σ S)) *
        Nat.card {x : G // 2 • x = 0} ^ Nat.card (NonorientableComponent left right σ S) =
      P * Nat.card (I ⊓ D.ker : AddSubgroup (E → G)) := by
    rw [pow_add, pow_add, ← h₃]
    ring
  refine Iff.trans ?_ (Eq.congr hl hr).symm
  constructor
  · intro hd
    have hle : I ≤ D.ker := by
      rintro _ ⟨g, rfl⟩
      exact hd g
    rw [inf_eq_left.mpr hle]
  · intro h g
    have hk := AddSubgroup.eq_of_le_of_card_ge (inf_le_left : I ⊓ D.ker ≤ I)
      (Nat.eq_of_mul_eq_mul_left hP h).le
    exact inf_eq_left.mp hk ⟨g, rfl⟩

end D5.S3.HomologicalAlgebra.SignedSurfaceCohomology
