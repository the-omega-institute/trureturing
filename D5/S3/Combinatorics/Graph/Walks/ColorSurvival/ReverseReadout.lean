/- GID: D5/S3/Combinatorics/Graph/Walks/ColorSurvival/ReverseReadout
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Walks/ColorSurvival/ReverseReadout
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Every feasible rational profile weighting is realized by a balanced simple regular graph. -/

import D5.S3.Combinatorics.Graph.Walks.ColorSurvival.Forward
import D5.S3.Combinatorics.Graph.Walks.ColorSurvival.Realization

noncomputable section

open scoped BigOperators Classical
open Finset

namespace GrayJohnson

private theorem sum_eq_colourMass {F : Type*} [Field F] {d t : ℕ}
    (x : Profile d t → F) : ∑ p, x p = colourMass x false + colourMass x true := by
  unfold colourMass
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  cases p.1.1.1 <;> simp

theorem Feasible.sum_eq_one {F : Type*} [Field F] [LinearOrder F] [IsStrictOrderedRing F]
    {d t : ℕ} {x : Profile d t → F} (hx : Feasible x) : ∑ p, x p = 1 := by
  rw [sum_eq_colourMass, hx.2.1 false, hx.2.1 true]
  exact add_halves 1

private theorem clear_denominators {P : Type*} [Fintype P] (x : P → ℚ)
    (hx : ∀ p, 0 ≤ x p) :
    ∃ (D : ℕ) (count : P → ℕ), 0 < D ∧ ∀ p, (count p : ℚ) = (D : ℚ) * x p := by
  let D : ℕ := ∏ p, (x p).den
  have hD : 0 < D := Finset.prod_pos fun p _ => (x p).den_pos
  have hdiv (p : P) : (x p).den ∣ D :=
    Finset.dvd_prod_of_mem (fun q => (x q).den) (Finset.mem_univ p)
  choose k hk using hdiv
  refine ⟨D, fun p => k p * (x p).num.toNat, hD, fun p => ?_⟩
  have hnum : 0 ≤ (x p).num := Rat.num_nonneg.mpr (hx p)
  have hcast : ((x p).num.toNat : ℚ) = ((x p).num : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg hnum
  have hden : ((x p).den : ℚ) ≠ 0 := by exact_mod_cast (x p).den_ne_zero
  have hmul : (x p) * ((x p).den : ℚ) = ((x p).num : ℚ) :=
    ((div_eq_iff hden).mp (x p).num_div_den).symm
  rw [Nat.cast_mul, hcast, hk p, Nat.cast_mul, ← hmul]
  ring

private theorem sum_subtype_filter {P M : Type*} [Fintype P] [AddCommMonoid M]
    (q : P → Prop) [DecidablePred q] [Fintype {p // q p}] (f : P → M) :
    (∑ p : {p // q p}, f p.1) = ∑ p ∈ univ.filter q, f p :=
  (Finset.sum_subtype _ (fun p => by simp) f).symm

private abbrev base {d t : ℕ} (p : Profile d t) : LocalType d t := p.1.1
private abbrev need {d t : ℕ} (p : Profile d t) (b : LocalType d t) : ℕ := p.1.2 b

private theorem cast_stubTotal {d t D : ℕ} {count : Profile d t → ℕ}
    {x : Profile d t → ℚ} (hcount : ∀ p, (count p : ℚ) = (D : ℚ) * x p)
    (a b : LocalType d t) :
    (GrayJohnson15.stubTotal base count need a b : ℚ) = (D : ℚ) * stubMass x a b := by
  unfold GrayJohnson15.stubTotal stubMass
  calc
    _ = ((∑ p ∈ univ.filter (fun p => base p = a), count p * need p b : ℕ) : ℚ) := by
      apply congrArg (fun n : ℕ => (n : ℚ))
      exact @sum_subtype_filter (Profile d t) ℕ _ _ (fun p => base p = a) _
        (@Subtype.fintype _ _ (fun _ => Classical.propDecidable _) _)
        (fun p => count p * need p b)
    _ = _ := by
      rw [Nat.cast_sum, Finset.mul_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro p _
      by_cases hp : base p = a <;> simp [hp, hcount, mul_assoc]

section Graph

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [DecidableRel G.Adj] {d t : ℕ}
variable (label : V → Profile d t)

private abbrev profileColour (v : V) : Bool := (base (label v)).1

private theorem walkCount_of_neighbor_counts
    (hN : ∀ v b, neighborCount G (base ∘ label) v b = need (label v) b)
    (k : Fin (t + 1)) (v : V) :
    monoWalkCount G (profileColour label) (k : ℕ) v = ((base (label v)).2 k : ℕ) := by
  induction k using Fin.induction generalizing v with
  | zero =>
    exact (walkCount_zero _ v).trans (label v).2.1.symm
  | succ k ih =>
    let weight (b : LocalType d t) : ℕ :=
      if b.1 = profileColour label v then (b.2 k.castSucc : ℕ) else 0
    have grouped :
        ∑ b, neighborCount G (base ∘ label) v b * weight b =
          ∑ u ∈ G.neighborFinset v, weight ((base ∘ label) u) := by
      simpa only [neighborCount, Nat.cast_id, Finset.sum_const, nsmul_eq_mul] using
        (Finset.sum_fiberwise' (G.neighborFinset v) (base ∘ label) weight)
    change monoWalkCount G (profileColour label) ((k : ℕ) + 1) v = _
    rw [monoWalkCount_succ, Finset.sum_filter, (label v).2.2.2 k]
    calc
      _ = ∑ u ∈ G.neighborFinset v, weight ((base ∘ label) u) := by
        apply Finset.sum_congr rfl
        intro u _
        have hu : monoWalkCount G (profileColour label) (k : ℕ) u =
            ((base (label u)).2 k.castSucc : ℕ) := ih u
        rw [hu]
        rfl
      _ = ∑ b, if b.1 = (base (label v)).1 then
          need (label v) b * (b.2 k.castSucc : ℕ) else 0 := by
        rw [← grouped]
        simp only [hN, weight, mul_ite, mul_zero]

private theorem vertexProfile_eq_label (hreg : G.IsRegularOfDegree d)
    (hN : ∀ v b, neighborCount G (base ∘ label) v b = need (label v) b)
    (v : V) : vertexProfile G (profileColour label) hreg t v = label v := by
  have hbase : ∀ u, localType G (profileColour label) hreg t u = base (label u) := by
    intro u
    apply Prod.ext
    · rfl
    funext k
    apply Fin.ext
    exact walkCount_of_neighbor_counts G label hN k u
  apply Subtype.ext
  apply Prod.ext (hbase v)
  funext b
  apply Fin.ext
  change neighborCount G (localType G (profileColour label) hreg t) v b = _
  rw [show localType G (profileColour label) hreg t = base ∘ label from funext hbase]
  exact hN v b

end Graph

/-- Every feasible rational distribution is realized by the actual uniform-neighbor walk
on a finite nonempty balanced simple regular graph. -/
theorem exists_probability_of_feasible {d t : ℕ} (hd : 0 < d)
    {x : Profile d t → ℚ} (hx : Feasible x) :
    ∃ (V : Type) (_ : Fintype V) (_ : Nonempty V) (G : SimpleGraph V) (colour : V → Bool),
      G.IsRegularOfDegree d ∧ Balanced colour ∧
      probability G colour d t = readout ℚ d t x := by
  obtain ⟨D, count, hD, hcount⟩ := clear_denominators x hx.1
  let : NeZero d := ⟨hd.ne'⟩
  have hsumQ : (∑ p, count p : ℕ) = (D : ℚ) := by
    simp only [Nat.cast_sum, hcount, ← Finset.mul_sum, hx.sum_eq_one, mul_one]
  have hsum : ∑ p, count p = D := by exact_mod_cast hsumQ
  have hpos : ∃ p, 0 < count p := by
    by_contra! h
    have hz : ∀ p, count p = 0 := fun p => Nat.eq_zero_of_le_zero (h p)
    simp [hz] at hsum
    omega
  have hstub : ∀ a b, GrayJohnson15.stubTotal base count need a b =
      GrayJohnson15.stubTotal base count need b a := by
    intro a b
    have h := (cast_stubTotal hcount a b).trans
      ((congrArg ((D : ℚ) * ·) (hx.2.2 a b)).trans (cast_stubTotal hcount b a).symm)
    exact_mod_cast h
  obtain ⟨G, label, hV, hreg, hn, hcard⟩ :=
    GrayJohnson15.integer_profile_realization base count need hstub
      (fun p => p.2.2.1) hpos
  let colour := profileColour label
  have hcolour (c : Bool) : ((∑ p ∈ univ.filter (fun p => (base p).1 = c), count p : ℕ) : ℚ) =
      (D : ℚ) * (1 / 2) := by
    rw [Nat.cast_sum]
    rw [Finset.sum_filter]
    calc
      _ = ∑ p, (D : ℚ) * (x p * (if p.1.1.1 = c then 1 else 0)) := by
        apply Finset.sum_congr rfl
        intro p _
        by_cases hp : (base p).1 = c <;> simp [hp, hcount]
      _ = _ := by rw [← Finset.mul_sum, ← colourMass, hx.2.1 c]
  have hbal : Balanced colour := by
    have heq : (∑ p ∈ univ.filter (fun p => (base p).1 = false), count p) =
        ∑ p ∈ univ.filter (fun p => (base p).1 = true), count p := by
      exact_mod_cast (hcolour false).trans (hcolour true).symm
    have hnorm (c : Bool) : (colourClass colour c).card =
        2 * d * ∑ p ∈ univ.filter (fun p => (base p).1 = c), count p := by
      have h := hcard (fun p => (base p).1 = c)
      rw [Fintype.card_subtype] at h
      refine h.trans (congrArg (fun n : ℕ => 2 * d * n) ?_)
      exact @sum_subtype_filter (Profile d t) ℕ _ _ (fun p => (base p).1 = c) _
        (@Subtype.fintype _ _ (fun _ => Classical.propDecidable _) _) count
    unfold Balanced
    rw [hnorm false, hnorm true, heq]
  have hsize : Fintype.card (GrayJohnson15.RealizationVertex count d) = 2 * d * D := by
    have h := hcard (fun _ => True)
    rw [Fintype.card_subtype_true, sum_subtype_filter] at h
    simpa [hsum] using h
  have hn' (v : GrayJohnson15.RealizationVertex count d) (b : LocalType d t) :
      neighborCount G (base ∘ label) v b = need (label v) b := by
    unfold neighborCount
    convert hn v b using 1
    congr 1
    ext w
    simp [SimpleGraph.mem_neighborFinset]
  have hprofile : ∀ v, vertexProfile G colour hreg t v = label v :=
    fun v => vertexProfile_eq_label G label hreg hn' v
  have hfreq : frequency G colour ℚ hreg t = x := by
    funext p
    unfold frequency
    have he : (univ.filter fun v => vertexProfile G colour hreg t v = p) =
        (univ.filter fun v => label v = p) := by
      ext v
      simp [hprofile]
    have hfiber := hcard (fun q => q = p)
    rw [Fintype.card_subtype] at hfiber
    have hnorm : (univ.filter fun v => label v = p).card =
        2 * d * ∑ q ∈ univ.filter (fun q => q = p), count q := by
      refine hfiber.trans (congrArg (fun n : ℕ => 2 * d * n) ?_)
      exact @sum_subtype_filter (Profile d t) ℕ _ _ (fun q => q = p) _
        (@Subtype.fintype _ _ (fun _ => Classical.propDecidable _) _) count
    rw [he, hnorm, hsize]
    simp only [Finset.filter_eq', Finset.mem_univ, ite_true, Finset.sum_singleton,
      Nat.cast_mul, Nat.cast_ofNat, hcount]
    have hdQ : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
    have hDQ : (D : ℚ) ≠ 0 := by exact_mod_cast hD.ne'
    field_simp
  let := hV
  refine ⟨_, inferInstance, hV, G, colour, hreg, hbal, ?_⟩
  rw [← hfreq]
  exact funext (probability_eq_readout G colour hreg hd hbal t)

end GrayJohnson
