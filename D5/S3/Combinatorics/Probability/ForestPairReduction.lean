/- GID: D5/S3/Combinatorics/Probability/ForestPairReduction
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Probability/ForestPairReduction
   mirror-E: none(waiver:sparse-categorical-forest-fibre)
   anchors: []
   utility: none
   digest: Leaf elimination identifies forest pair masses and reduces three categorical marginals to actual two-channel graph fibres. -/
import D5.S3.Combinatorics.Probability.MeetCompletionMarkov
import Mathlib.Tactic

set_option autoImplicit false
open scoped BigOperators

namespace D5.S3.Combinatorics.Probability.ForestPairReduction

variable {E A B C : Type*} [Fintype E] [Fintype C]
variable [DecidableEq A] [DecidableEq B]

/-- The literal oriented endpoint projections of a finite forest satisfy
this nonempty-subgraph leaf property. The condition also excludes parallel
edge-pairs; third labels still allow several cells over one pair. -/
def LeafPeel (left : E → A) (right : E → B) : Prop :=
  ∀ S : Finset E, S.Nonempty →
    ∃ e ∈ S, (∀ f ∈ S, left f = left e → f = e) ∨
      (∀ f ∈ S, right f = right e → f = e)

def marginal {V : Type*} [DecidableEq V] (p : E → V) (x : E → ℤ) (v : V) : ℤ :=
  ∑ e : E, if p e = v then x e else 0

private theorem leaf_single {V : Type*} [DecidableEq V] (p : E → V)
    (x : E → ℤ) (e : E) (h : ∀ f, x f ≠ 0 → p f = p e → f = e) :
    marginal p x (p e) = x e := by
  classical
  unfold marginal
  calc
    (∑ f : E, if p f = p e then x f else 0) =
        ∑ f : E, if f = e then x e else 0 := by
      apply Finset.sum_congr rfl
      intro f _
      by_cases hf : f = e
      · subst f; simp
      · by_cases hp : p f = p e
        · have hz : x f = 0 := by
            by_contra hn
            exact hf (h f hn hp)
          simp [hp,hf,hz]
        · simp [hp,hf]
    _ = x e := by simp

/-- Forest edge-pair totals have no nonzero integer vector of zero endpoint marginals. -/
theorem forest_endpoint_kernel_zero (left : E → A) (right : E → B)
    (hf : LeafPeel left right) (x : E → ℤ)
    (hl : ∀ a, marginal left x a = 0) (hr : ∀ b, marginal right x b = 0) :
    x = 0 := by
  classical
  funext e
  change x e = 0
  by_contra he
  let S : Finset E := Finset.univ.filter fun f => x f ≠ 0
  have hs : S.Nonempty := ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, he⟩⟩
  obtain ⟨k,hk,h | h⟩ := hf S hs
  · have hk' : x k ≠ 0 := (Finset.mem_filter.mp hk).2
    apply hk'
    rw [← leaf_single left x k (fun f hne hp =>
      h f (Finset.mem_filter.mpr ⟨Finset.mem_univ f,hne⟩) hp)]
    exact hl (left k)
  · have hk' : x k ≠ 0 := (Finset.mem_filter.mp hk).2
    apply hk'
    rw [← leaf_single right x k (fun f hne hp =>
      h f (Finset.mem_filter.mpr ⟨Finset.mem_univ f,hne⟩) hp)]
    exact hr (right k)

def pairTotal (x : E × C → ℕ) (e : E) : ℤ :=
  ∑ c : C, (x (e,c) : ℤ)

def thirdTotal (x : E × C → ℕ) (c : C) : ℤ :=
  ∑ e : E, (x (e,c) : ℤ)

theorem marginal_sub {V : Type*} [DecidableEq V] (p : E → V)
    (x y : E → ℤ) (v : V) :
    marginal p (fun e => x e - y e) v = marginal p x v - marginal p y v := by
  classical
  simp only [marginal,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : p e = v <;> simp [h]

/-- Exact three-to-two categorical marginal fibre reduction on a forest of endpoint pairs. -/
theorem forest_three_marginal_iff (left : E → A) (right : E → B)
    (hf : LeafPeel left right) (x y : E × C → ℕ) :
    ((∀ a, marginal left (pairTotal x) a = marginal left (pairTotal y) a) ∧
     (∀ b, marginal right (pairTotal x) b = marginal right (pairTotal y) b) ∧
     (∀ c, thirdTotal x c = thirdTotal y c)) ↔
    ((∀ e, pairTotal x e = pairTotal y e) ∧
     (∀ c, thirdTotal x c = thirdTotal y c)) := by
  constructor
  · rintro ⟨hl,hr,hc⟩
    have hd := forest_endpoint_kernel_zero left right hf
      (fun e => pairTotal x e - pairTotal y e)
      (fun a => by rw [marginal_sub,hl a,sub_self])
      (fun b => by rw [marginal_sub,hr b,sub_self])
    refine ⟨?_,hc⟩
    intro e
    have he := congrFun hd e
    exact sub_eq_zero.mp he
  · rintro ⟨he,hc⟩
    have hxy : pairTotal x = pairTotal y := funext he
    simp [hxy,hc]

open D5.S3.Combinatorics.Probability.MeetCompletionMarkov
open D5.S3.Combinatorics.Probability.ControlledMeetObservation

/-- The reduced table is an actual two-channel controlled-meet observation
(in the zero-bottom sector), rather than an abstract marginal surrogate. -/
theorem forest_actual_two_channel_iff [DecidableEq E] [DecidableEq C]
    (left : E → A) (right : E → B) (hf : LeafPeel left right)
    (x y : E × C → ℕ) (k : ℕ) (hk : 0 < k) :
    ((∀ a, marginal left (pairTotal x) a = marginal left (pairTotal y) a) ∧
     (∀ b, marginal right (pairTotal x) b = marginal right (pairTotal y) b) ∧
     (∀ c, thirdTotal x c = thirdTotal y c)) ↔
    (observation rowLabel (asReal (extend x)) k = observation rowLabel (asReal (extend y)) k ∧
     observation colLabel (asReal (extend x)) k = observation colLabel (asReal (extend y)) k) := by
  rw [forest_three_marginal_iff left right hf, row_observation_iff _ _ _ hk,
      col_observation_iff _ _ _ hk]
  constructor
  · rintro ⟨he,hc⟩
    constructor
    · intro u; cases u with
      | none => simp [row,extend]
      | some e =>
        rw [original_rows,original_rows]
        have h := he e
        unfold pairTotal at h
        exact_mod_cast h
    · intro v; cases v with
      | none => simp [col,extend]
      | some c =>
        rw [original_cols,original_cols]
        have h := hc c
        unfold thirdTotal at h
        exact_mod_cast h
  · rintro ⟨he,hc⟩
    constructor
    · intro e
      have h := he (some e)
      rw [original_rows,original_rows] at h
      unfold pairTotal
      exact_mod_cast h
    · intro c
      have h := hc (some c)
      rw [original_cols,original_cols] at h
      unfold thirdTotal
      exact_mod_cast h

end D5.S3.Combinatorics.Probability.ForestPairReduction
