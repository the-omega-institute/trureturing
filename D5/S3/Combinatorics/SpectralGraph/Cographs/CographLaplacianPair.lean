/- GID: D5/S3/Combinatorics/SpectralGraph/Cographs/CographLaplacianPair
   generality: I
   mirror-B: none(waiver:covered-by-laplacian-cospectrality-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two nonisomorphic disconnected cographs with the same Laplacian polynomial. -/

import D5.S3.Combinatorics.SpectralGraph.Cographs.CographCotreeSwap
import Mathlib.Tactic.Ring

/-!
# A disconnected Laplacian-cospectral cograph pair

Adding a universal vertex shifts the Laplacian factors off the constant
line. Combining this shift with the product for a disjoint sum gives a
polynomial identity for two unions of connected cographs. At seven
vertices the components are a triangle and a claw versus a path and a paw.
-/

namespace CographLaplacianPair

open Matrix Polynomial SimpleGraph
open D5.S3.Combinatorics.SpectralGraph.NormalizedCographCotree

noncomputable section

attribute [local instance] Classical.propDecidable

private abbrev emptyGraph (V : Type) : SimpleGraph V := ⊥
private abbrev clique (V : Type) : SimpleGraph V := ⊤

private def cone {V : Type} (G : SimpleGraph V) : SimpleGraph (Fin 1 ⊕ V) :=
  (emptyGraph (Fin 1) ⊕g Gᶜ)ᶜ

private abbrev star (V : Type) := cone (emptyGraph V)

private theorem empty_p4Free (V : Type) : (emptyGraph V).IsP4Free := by
  intro a b c d hab _ _ _ _ _
  exact hab

private theorem clique_p4Free (V : Type) : (clique V).IsP4Free := by
  simpa using (empty_p4Free V).compl

private theorem cone_p4Free {V : Type} {G : SimpleGraph V} (h : G.IsP4Free) :
    (cone G).IsP4Free :=
  (p4Free_sum (empty_p4Free (Fin 1)) h.compl).compl

private theorem cone_center_adj {V : Type} (G : SimpleGraph V) (v : V) :
    (cone G).Adj (.inl 0) (.inr v) := by
  simp [cone, compl_adj]

private theorem cone_preconnected {V : Type} (G : SimpleGraph V) : (cone G).Preconnected := by
  have reaches (v : Fin 1 ⊕ V) : (cone G).Reachable (.inl 0) v := by
    cases v with
    | inl i => rw [Subsingleton.elim i 0]
    | inr v => exact (cone_center_adj G v).reachable
  exact fun u v => (reaches u).symm.trans (reaches v)

private theorem star_triangle_free {V : Type} (a b c : Fin 1 ⊕ V) :
    (star V).Adj a b → (star V).Adj b c → ¬ (star V).Adj a c := by
  cases a <;> cases b <;> cases c <;>
    simp [cone, compl_adj, Fin.fin_one_eq_zero]

/-- Reflect the factors off the constant line and retain one factor X. -/
private theorem compl_charpoly_of_factor {V : Type} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (q : ℤ[X]) (h : lapCharpoly G = X * q) :
    lapCharpoly Gᶜ =
      X * ((-1) ^ (Fintype.card V + 1) * q.comp (C (Fintype.card V : ℤ) - X)) := by
  apply mul_left_cancel₀ (X_sub_C_ne_zero (Fintype.card V : ℤ))
  have hreflect := compl_charpoly_identity G (Classical.arbitrary V)
  rw [← lapCharpoly_eq, ← lapCharpoly_eq] at hreflect
  rw [hreflect, h, mul_comp, X_comp, pow_succ]
  ring

private theorem sum_charpoly {V W : Type} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) :
    lapCharpoly (G ⊕g H) = lapCharpoly G * lapCharpoly H := by
  have h := lapMatrix_charpoly_sum G H
  rwa [← lapCharpoly_eq, ← lapCharpoly_eq, ← lapCharpoly_eq] at h

private theorem empty_charpoly (V : Type) [Fintype V] :
    lapCharpoly (emptyGraph V) = X ^ Fintype.card V := by
  rw [lapCharpoly_eq, lapMatrix_bot, charpoly_zero]

/-- The universal vertex adds its order as a root and shifts the remaining
factors off the constant line by one. -/
private theorem cone_charpoly {V : Type} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) (q : ℤ[X]) (h : lapCharpoly G = X * q) :
    lapCharpoly (cone G) =
      X * (X - C (1 + (Fintype.card V : ℤ))) * q.comp (X - 1) := by
  have hsum : lapCharpoly ((emptyGraph (Fin 1)) ⊕g Gᶜ) =
      X * (X * ((-1) ^ (Fintype.card V + 1) *
        q.comp (C (Fintype.card V : ℤ) - X))) := by
    rw [sum_charpoly, empty_charpoly, compl_charpoly_of_factor G q h]
    simp
  have hsign : (-1 : ℤ[X]) ^ (1 + Fintype.card V + 1) *
      (-1) ^ (Fintype.card V + 1) = -1 := by
    rw [← pow_add, show 1 + Fintype.card V + 1 + (Fintype.card V + 1) =
      2 * (Fintype.card V + 1) + 1 by omega, pow_succ, pow_mul]
    simp
  have hshift : C (Fintype.card V : ℤ) - (C (1 + (Fintype.card V : ℤ)) - X) =
      (X - 1 : ℤ[X]) := by
    simp only [map_add, map_one]
    ring
  rw [cone, compl_charpoly_of_factor _ _ hsum]
  simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add, Nat.cast_one,
    mul_comp, X_comp, pow_comp, neg_comp, one_comp, comp_assoc, sub_comp, C_comp, hshift]
  calc
    _ = X * (((-1) ^ (1 + Fintype.card V + 1) * (-1) ^ (Fintype.card V + 1)) *
        (C (1 + (Fintype.card V : ℤ)) - X) * q.comp (X - 1)) := by ring
    _ = _ := by rw [hsign]; ring

private theorem clique_charpoly (m : ℕ) :
    lapCharpoly (clique (Fin (m + 1))) = X * (X - C (m + 1 : ℤ)) ^ m := by
  have h : lapCharpoly (emptyGraph (Fin (m + 1))) = X * X ^ m := by
    rw [empty_charpoly, Fintype.card_fin, pow_succ, mul_comm]
  have hp := compl_charpoly_of_factor (emptyGraph (Fin (m + 1))) _ h
  simp only [compl_bot, Fintype.card_fin, Nat.cast_add, Nat.cast_one, pow_comp, X_comp] at hp
  have hsign : (-1 : ℤ[X]) ^ (m + 1 + 1) = (-1) ^ m := by
    rw [pow_succ, pow_succ]
    ring
  rw [hp, hsign, ← mul_pow, neg_one_mul, neg_sub]

private theorem star_charpoly (m : ℕ) :
    lapCharpoly (star (Fin (m + 1))) =
      X * (X - C (1 + (m + 1 : ℤ))) * (X - 1) ^ m := by
  have h : lapCharpoly (emptyGraph (Fin (m + 1))) = X * X ^ m := by
    rw [empty_charpoly, Fintype.card_fin, pow_succ, mul_comm]
  simpa only [Fintype.card_fin, Nat.cast_add, Nat.cast_one, pow_comp, X_comp] using
    cone_charpoly (emptyGraph (Fin (m + 1))) _ h

private abbrev UVertices (k : ℕ) := Fin (k + 3) ⊕ (Fin 1 ⊕ Fin (k + 3))
private abbrev VVertices (k : ℕ) := (Fin 1 ⊕ Fin (k + 2)) ⊕ (Fin 1 ⊕ (Fin 1 ⊕ Fin (k + 2)))

private abbrev leftGraph (k : ℕ) : SimpleGraph (UVertices k) :=
  clique (Fin (k + 3)) ⊕g star (Fin (k + 3))

private abbrev rightBase (k : ℕ) : SimpleGraph (Fin 1 ⊕ Fin (k + 2)) :=
  emptyGraph (Fin 1) ⊕g clique (Fin (k + 2))

private abbrev rightGraph (k : ℕ) : SimpleGraph (VVertices k) :=
  star (Fin (k + 2)) ⊕g cone (rightBase k)

/-- A clique and a star balance a smaller star and a cone over a clique
with one isolated vertex. The factor identity holds at every size. -/
private theorem pair_charpoly (k : ℕ) :
    lapCharpoly (leftGraph k) = lapCharpoly (rightGraph k) := by
  have hBase : lapCharpoly (rightBase k) =
      X * (X * (X - C (k + 1 + 1 : ℤ)) ^ (k + 1)) := by
    rw [sum_charpoly, empty_charpoly, clique_charpoly (k + 1)]
    simp
  have hCone := cone_charpoly (rightBase k) _ hBase
  simp only [Fintype.card_sum, Fintype.card_fin, Nat.cast_add, Nat.cast_one,
    mul_comp, pow_comp, sub_comp, X_comp, C_comp] at hCone
  rw [sum_charpoly (clique _) (star _), sum_charpoly (star _) (cone _),
    clique_charpoly (k + 2), star_charpoly (k + 2), star_charpoly (k + 1), hCone]
  push_cast
  have shift : (X - 1 - C (k + 1 + 1 : ℤ) : ℤ[X]) = X - C (k + 3 : ℤ) := by
    rw [show (k + 3 : ℤ) = k + 1 + 1 + 1 by ring]
    simp only [map_add, map_one]
    ring
  rw [show (k + 2 + 1 : ℤ) = k + 3 by ring,
    show (1 + (k + 3 : ℤ)) = k + 4 by ring,
    show (1 + (k + 1 + 1 : ℤ)) = k + 3 by ring,
    show (1 + (1 + (k + 2 : ℤ))) = k + 4 by ring, shift,
    show k + 2 = (k + 1) + 1 by omega, pow_succ (X - C (k + 3 : ℤ)),
    pow_succ (X - 1 : ℤ[X])]
  ring

/-- An isomorphism cannot map a vertex of the smaller left component into
a larger connected right component. Restricting its inverse would inject
that entire right component into the smaller component. -/
private theorem left_maps_left {A B C D : Type} [Fintype A] [Fintype D]
    {G : SimpleGraph A} {H : SimpleGraph B} {G' : SimpleGraph C} {H' : SimpleGraph D}
    (e : G ⊕g H ≃g G' ⊕g H') (hH' : H'.Preconnected) (hcard : Fintype.card A < Fintype.card D)
    (a : A) : ∃ c : C, e (.inl a) = .inl c := by
  cases he : e (.inl a) with
  | inl c => exact ⟨c, rfl⟩
  | inr d =>
    have preimage (v : D) : ∃ u : A, e.symm (.inr v) = .inl u := by
      cases hv : e.symm (.inr v) with
      | inl u => exact ⟨u, rfl⟩
      | inr w =>
        have hr : (G' ⊕g H').Reachable (e (.inl a)) (e (e.symm (.inr v))) := by
          rw [he, e.apply_symm_apply]
          exact (hH' d v).map Embedding.sumInr.toHom
        have hab := Iso.reachable_iff.mp hr
        rw [hv] at hab
        exact (not_reachable_sum_inl_inr _ _ hab).elim
    choose f hf using preimage
    have hfInj : Function.Injective f := by
      intro u v huv
      exact Sum.inr.inj (e.symm.injective ((hf u).trans ((congrArg Sum.inl huv).trans (hf v).symm)))
    exact (hcard.not_ge (Fintype.card_le_of_injective f hfInj)).elim

private theorem pair_not_iso (k : ℕ) : ¬ Nonempty (leftGraph k ≃g rightGraph k) := by
  rintro ⟨e⟩
  change (clique (Fin (k + 3)) ⊕g star (Fin (k + 3))) ≃g
    (star (Fin (k + 2)) ⊕g cone (rightBase k)) at e
  have image (a : Fin (k + 3)) := left_maps_left e (cone_preconnected (rightBase k))
    (by simp; omega) a
  let a : Fin (k + 3) := ⟨0, by omega⟩
  let b : Fin (k + 3) := ⟨1, by omega⟩
  let c : Fin (k + 3) := ⟨2, by omega⟩
  obtain ⟨a', ha⟩ := image a
  obtain ⟨b', hb⟩ := image b
  obtain ⟨c', hc⟩ := image c
  have adj {u v : Fin (k + 3)} {u' v' : Fin 1 ⊕ Fin (k + 2)}
      (hu : e (.inl u) = .inl u') (hv : e (.inl v) = .inl v') (hne : u.val ≠ v.val) :
      (star (Fin (k + 2))).Adj u' v' := by
    have h := e.map_adj_iff.mpr (show (leftGraph k).Adj (.inl u) (.inl v) from
      (top_adj u v).mpr (fun eq => hne (congrArg Fin.val eq)))
    rwa [hu, hv] at h
  exact star_triangle_free a' b' c' (adj ha hb (by simp [a, b]))
    (adj hb hc (by simp [b, c])) (adj ha hc (by simp [a, c]))

/-- Two nonisomorphic disconnected seven-vertex cographs with equal integer
Laplacian characteristic polynomials. -/
theorem exists_disconnected_cograph_lapCospectral_pair :
    ∃ U V : SimpleGraph (Fin 7),
      U.IsP4Free ∧ V.IsP4Free ∧ ¬ U.Connected ∧ ¬ V.Connected ∧
      ¬ Nonempty (U ≃g V) ∧ (U.lapMatrix ℤ).charpoly = (V.lapMatrix ℤ).charpoly := by
  let eU : UVertices 0 ≃ Fin 7 := Fintype.equivFinOfCardEq (by simp)
  let eV : VVertices 0 ≃ Fin 7 := Fintype.equivFinOfCardEq (by simp)
  let f := (Iso.comap eU.symm (leftGraph 0)).symm
  let g := (Iso.comap eV.symm (rightGraph 0)).symm
  have hU : (leftGraph 0).IsP4Free :=
    p4Free_sum (clique_p4Free _) (cone_p4Free (empty_p4Free _))
  have hV : (rightGraph 0).IsP4Free :=
    p4Free_sum (cone_p4Free (empty_p4Free _))
      (cone_p4Free (p4Free_sum (empty_p4Free _) (clique_p4Free _)))
  refine ⟨_, _, hU.comap eU.symm, hV.comap eV.symm,
    fun hc => not_connected_sum (f.connected_iff.mpr hc),
    fun hc => not_connected_sum (g.connected_iff.mpr hc), ?_, ?_⟩
  · rintro ⟨iso⟩
    exact pair_not_iso 0 ⟨(f.trans iso).trans g.symm⟩
  · rw [← lapCharpoly_eq, ← lapCharpoly_eq, ← lap_charpoly_iso f, ← lap_charpoly_iso g]
    exact pair_charpoly 0

end

end CographLaplacianPair
