/- GID: D5/S3/Combinatorics/FacialRandomEmbeddings/TotalThreeContainmentDeficiency
   generality: I
   mirror-B: D5/B/S3/Combinatorics/FacialRandomEmbeddings/TotalThreeContainmentDeficiency
   mirror-E: none(waiver:literal-total-three-containment-optima)
   anchors: []
   utility: none
   digest: Six exact steady cardinality comparisons of the literal total-excess-three schedule weights. -/
import D5.S3.Combinatorics.FacialRandomEmbeddings.EqualExcessBudgetDecision

open scoped BigOperators
namespace D5.S3.Combinatorics.FacialRandomEmbeddings.TotalThreeContainmentDeficiency
open ActualDiamondDecoder Polynomial
open MarkObservationCoefficient MarkObservationRank
noncomputable section
set_option autoImplicit false

inductive Schedule3 where
  | J | B | T
  deriving DecidableEq

inductive Comparison3 where
  | JB | JT | BJ | BT | TJ | TB
  deriving DecidableEq

structure Mass3 where
  a : ℝ
  b : ℝ
  c : ℝ

private def normalizedWeight (u d : ℕ) : ℝ :=
  (positiveCoeff u d:ℝ)*(7/4:ℝ)^d/(14:ℝ)^u

private theorem literal_normalized :
    normalizedWeight 1 1=1 ∧ normalizedWeight 1 2=7/2 ∧
    normalizedWeight 2 2=1 ∧ normalizedWeight 1 3=0 ∧
    normalizedWeight 2 3=7 ∧ normalizedWeight 3 3=1 := by
  norm_num [normalizedWeight,positiveCoeff,positivePoly,pow_succ,coeff_add,
    coeff_mul,Finset.Nat.antidiagonal_succ, ←Polynomial.C_eq_natCast,
    coeff_X,coeff_X_pow,coeff_C_mul,coeff_one]

/-- Per-labelled union weights: the split terms count the two singleton
orientations, two overlaps with the pair, or three disjoint choices;
triple-single terms count the six ordered surjections onto each
two- or three-label union. The raw coefficients are the actual
protected positive-inventory coefficients. -/
def weights (c : Schedule3) : Mass3 :=
  match c with
  | .J => ⟨normalizedWeight 1 3,normalizedWeight 2 3,normalizedWeight 3 3⟩
  | .B => ⟨normalizedWeight 1 1*normalizedWeight 1 2,
      2*normalizedWeight 1 1*normalizedWeight 1 2+2*normalizedWeight 1 1*normalizedWeight 2 2,
      3*normalizedWeight 1 1*normalizedWeight 2 2⟩
  | .T => ⟨(normalizedWeight 1 1)^3,6*(normalizedWeight 1 1)^3,6*(normalizedWeight 1 1)^3⟩

private def closedWeights (c : Schedule3) : Mass3 :=
  match c with
  | .J => ⟨0,7,1⟩
  | .B => ⟨7/2,9,3⟩
  | .T => ⟨1,6,6⟩

private theorem weights_closed (c : Schedule3) : weights c=closedWeights c := by
  obtain ⟨h11,h12,h22,h13,h23,h33⟩ := literal_normalized
  cases c <;> norm_num [weights,closedWeights,h11,h12,h22,h13,h23,h33]

def source (c : Comparison3) : Schedule3 :=
  match c with
  | .JB | .JT => .J
  | .BJ | .BT => .B
  | .TJ | .TB => .T

def target (c : Comparison3) : Schedule3 :=
  match c with
  | .BJ | .TJ => .J
  | .JB | .TB => .B
  | .JT | .BT => .T

def sizeMass (c : Schedule3) (s : ℝ) : Mass3 :=
  let w := weights c
  ⟨w.a*s,w.b*s*(s-1)/2,w.c*s*(s-1)*(s-2)/6⟩

def normalizer (p : Mass3) : ℝ := p.a+p.b+p.c

/-- Input index u represents actual sizes 1,2,3; output v represents
sizes 0,1,2,3, including empty output. No larger output is allowed
in the containment comparison. -/
def triangular (K : Fin 3→Fin 4→ℝ) : Prop :=
  (∀ u v,0≤K u v) ∧
  (∀ u,∑ v,K u v=1) ∧
  (∀ u v,u.val+1<v.val→K u v=0)

def outputMass (K : Fin 3→Fin 4→ℝ) (p : Mass3) (v : Fin 4) : ℝ :=
  p.a*K 0 v+p.b*K 1 v+p.c*K 2 v

def event (a b c : Bool) (p : Mass3) : ℝ :=
  (if a then p.a else 0)+(if b then p.b else 0)+(if c then p.c else 0)

def routeEvent (K : Fin 3→Fin 4→ℝ) (a b c : Bool) (p : Mass3) : ℝ :=
  (if a then outputMass K p 1 else 0)+
  (if b then outputMass K p 2 else 0)+
  (if c then outputMass K p 3 else 0)

/-- Exact event deficit with positive normalizers cleared. For the
containment size law, positive output sizes suffice to test all target
minus simulated event excess (empty target mass is zero). -/
def testPoly (c : Comparison3) (K : Fin 3→Fin 4→ℝ) (ε s : ℝ)
    (a b d : Bool) : ℝ :=
  let p := sizeMass (source c) s
  let q := sizeMass (target c) s
  ε*normalizer p*normalizer q+routeEvent K a b d p*normalizer q-
    event a b d q*normalizer p

def minSize (c : Comparison3) : ℕ :=
  match c with
  | .BT | .TB => 1
  | _ => 2

def feasible (c : Comparison3) (K : Fin 3→Fin 4→ℝ) (ε : ℝ) : Prop :=
  1-K 2 3≤ε ∧ ∀ s : ℕ,minSize c≤s→∀ a b d : Bool,0≤testPoly c K ε s a b d

def exactValue (c : Comparison3) : ℝ :=
  match c with
  | .JB => 197/999
  | .JT => 322/725
  | .BJ => 7/16
  | .BT => 180/637
  | .TJ => 561/2054
  | .TB => 5/28

private def keep (u : Fin 3) (v : Fin 4) : ℝ := if u.val+1=v.val then 1 else 0

def optimalRoute (c : Comparison3) (u : Fin 3) (v : Fin 4) : ℝ :=
  match c with
  | .JB => if u=1 then (if v=1 then 1/4 else if v=2 then 3/4 else 0) else keep u v
  | .JT => if u=1 then (if v=1 ∨ v=2 then 1/2 else 0) else keep u v
  | .BJ => if u=2 then (if v=2 then 7/16 else if v=3 then 9/16 else 0) else keep u v
  | .BT => keep u v
  | .TJ => if u=2 then (if v=2 then 561/2054 else if v=3 then 1493/2054 else 0) else keep u v
  | .TB => if u=1 then (if v=1 then 1/84 else if v=2 then 83/84 else 0)
    else if u=2 then (if v=2 then 5/28 else if v=3 then 23/28 else 0) else keep u v

private theorem normalizer_pos (c : Schedule3) (s : ℝ) (hs : 2≤s) :
    0<normalizer (sizeMass c s) := by
  have hs0 : 0<s := by linarith
  have hs1 : 0<s-1 := by linarith
  have hs2 : 0≤s-2 := by linarith
  cases c <;> simp [sizeMass,weights_closed,closedWeights,normalizer] <;> positivity

private theorem test_iff_pos (c : Comparison3) (K : Fin 3→Fin 4→ℝ)
    (ε s : ℝ) (a b d : Bool)
    (hp : 0<normalizer (sizeMass (source c) s))
    (hq : 0<normalizer (sizeMass (target c) s)) :
    0≤testPoly c K ε s a b d ↔
      event a b d (sizeMass (target c) s)/normalizer (sizeMass (target c) s)-
      routeEvent K a b d (sizeMass (source c) s)/normalizer (sizeMass (source c) s)≤ε := by
  have hmul := mul_pos hp hq
  have he :
      (event a b d (sizeMass (target c) s)/normalizer (sizeMass (target c) s)-
        routeEvent K a b d (sizeMass (source c) s)/normalizer (sizeMass (source c) s))*
        (normalizer (sizeMass (source c) s)*normalizer (sizeMass (target c) s)) =
      event a b d (sizeMass (target c) s)*normalizer (sizeMass (source c) s)-
        routeEvent K a b d (sizeMass (source c) s)*normalizer (sizeMass (target c) s) := by
    field_simp [hp.ne',hq.ne'] <;> ring
  unfold testPoly
  constructor
  · intro h
    apply le_of_mul_le_mul_right _ hmul
    rw [he]
    linarith
  · intro h
    have hh := mul_le_mul_of_nonneg_right h hmul.le
    rw [he] at hh
    linarith

private theorem test_iff (c : Comparison3) (K : Fin 3→Fin 4→ℝ)
    (ε : ℝ) (s : ℕ) (hs : minSize c≤s) (a b d : Bool) :
    0≤testPoly c K ε s a b d ↔
      event a b d (sizeMass (target c) s)/normalizer (sizeMass (target c) s)-
      routeEvent K a b d (sizeMass (source c) s)/normalizer (sizeMass (source c) s)≤ε := by
  apply test_iff_pos c K ε s a b d
  all_goals
    by_cases h2 : 2≤s
    · apply normalizer_pos
      exact_mod_cast h2
    · have h1 : s=1 := by cases c <;> simp [minSize] at hs <;> omega
      subst s
      cases c <;> norm_num [minSize] at hs <;>
        norm_num [source,target,sizeMass,weights_closed,closedWeights,normalizer]

private theorem optimal_triangular (c : Comparison3) : triangular (optimalRoute c) := by
  refine ⟨?_,?_,?_⟩
  · intro u v
    cases c <;> fin_cases u <;> fin_cases v <;> norm_num [optimalRoute,keep]
  · intro u
    rw [Fin.sum_univ_four]
    cases c <;> fin_cases u <;> norm_num [optimalRoute,keep]
  · intro u v h
    cases c <;> fin_cases u <;> fin_cases v <;> norm_num [optimalRoute,keep] at *

private theorem upper_JB (s : ℕ) (hs : 2≤s) (a b d : Bool) :
    0≤testPoly .JB (optimalRoute .JB) (exactValue .JB) s a b d := by
  cases a <;> cases b <;> cases d
  · by_cases hb : s<18
    · interval_cases s <;> norm_num [testPoly,sizeMass,weights_closed,closedWeights,
        source,target,normalizer,routeEvent,event,outputMass,optimalRoute,keep,exactValue]
    · have hz : 0≤(s:ℝ)-18 := sub_nonneg.mpr (by exact_mod_cast (Nat.le_of_not_gt hb))
      have he : testPoly .JB (optimalRoute .JB) (exactValue .JB) s false false false =
          (s:ℝ)^2*((13396/3:ℝ)+(1633327/1998:ℝ)*((s:ℝ)-18)^1+(655813/11988:ℝ)*((s:ℝ)-18)^2+(1576/999:ℝ)*((s:ℝ)-18)^3+(197/11988:ℝ)*((s:ℝ)-18)^4) := by
        norm_num [testPoly,sizeMass,weights_closed,closedWeights,source,target,
          normalizer,routeEvent,event,outputMass,optimalRoute,keep,exactValue] <;> ring
      rw [he]
      positivity
  · by_cases hb : s<18
    · interval_cases s <;> norm_num [testPoly,sizeMass,weights_closed,closedWeights,
        source,target,normalizer,routeEvent,event,outputMass,optimalRoute,keep,exactValue]
    · have hz : 0≤(s:ℝ)-18 := sub_nonneg.mpr (by exact_mod_cast (Nat.le_of_not_gt hb))
      have he : testPoly .JB (optimalRoute .JB) (exactValue .JB) s false false true =
          (s:ℝ)^2*((0:ℝ)+(14909/3996:ℝ)*((s:ℝ)-18)^1+(31703/5994:ℝ)*((s:ℝ)-18)^2+(577/999:ℝ)*((s:ℝ)-18)^3+(197/11988:ℝ)*((s:ℝ)-18)^4) := by
        norm_num [testPoly,sizeMass,weights_closed,closedWeights,source,target,
          normalizer,routeEvent,event,outputMass,optimalRoute,keep,exactValue] <;> ring
      rw [he]
      positivity
  · by_cases hb : s<18
    · interval_cases s <;> norm_num [testPoly,sizeMass,weights_closed,closedWeights,
        source,target,normalizer,routeEvent,event,outputMass,optimalRoute,keep,exactValue]
    · have hz : 0≤(s:ℝ)-18 := sub_nonneg.mpr (by exact_mod_cast (Nat.le_of_not_gt hb))
      have he : testPoly .JB (optimalRoute .JB) (exactValue .JB) s false true false =
          (s:ℝ)^2*((73015/12:ℝ)+(9281557/7992:ℝ)*((s:ℝ)-18)^1+(3783091/47952:ℝ)*((s:ℝ)-18)^2+(34207/15984:ℝ)*((s:ℝ)-18)^3+(197/11988:ℝ)*((s:ℝ)-18)^4) := by
        norm_num [testPoly,sizeMass,weights_closed,closedWeights,source,target,
          normalizer,routeEvent,event,outputMass,optimalRoute,keep,exactValue] <;> ring
      rw [he]
      positivity
  · by_cases hb : s<18
    · interval_cases s <;> norm_num [testPoly,sizeMass,weights_closed,closedWeights,
        source,target,normalizer,routeEvent,event,outputMass,optimalRoute,keep,exactValue]
    · have hz : 0≤(s:ℝ)-18 := sub_nonneg.mpr (by exact_mod_cast (Nat.le_of_not_gt hb))
      have he : testPoly .JB (optimalRoute .JB) (exactValue .JB) s false true true =
          (s:ℝ)^2*((6477/4:ℝ)+(2778067/7992:ℝ)*((s:ℝ)-18)^1+(1413463/47952:ℝ)*((s:ℝ)-18)^2+(18223/15984:ℝ)*((s:ℝ)-18)^3+(197/11988:ℝ)*((s:ℝ)-18)^4) := by
        norm_num [testPoly,sizeMass,weights_closed,closedWeights,source,target,
          normalizer,routeEvent,event,outputMass,optimalRoute,keep,exactValue] <;> ring
      rw [he]
      positivity
  · by_cases hb : s<18
    · interval_cases s <;> norm_num [testPoly,sizeMass,weights_closed,closedWeights,
        source,target,normalizer,routeEvent,event,outputMass,optimalRoute,keep,exactValue]
    · have hz : 0≤(s:ℝ)-18 := sub_nonneg.mpr (by exact_mod_cast (Nat.le_of_not_gt hb))
      have he : testPoly .JB (optimalRoute .JB) (exactValue .JB) s true false false =
          (s:ℝ)^2*((87737/12:ℝ)+(10288549/7992:ℝ)*((s:ℝ)-18)^1+(3833041/47952:ℝ)*((s:ℝ)-18)^2+(32209/15984:ℝ)*((s:ℝ)-18)^3+(197/11988:ℝ)*((s:ℝ)-18)^4) := by
        norm_num [testPoly,sizeMass,weights_closed,closedWeights,source,target,
          normalizer,routeEvent,event,outputMass,optimalRoute,keep,exactValue] <;> ring
      rw [he]
      positivity
  · by_cases hb : s<18
    · interval_cases s <;> norm_num [testPoly,sizeMass,weights_closed,closedWeights,
        source,target,normalizer,routeEvent,event,outputMass,optimalRoute,keep,exactValue]
    · have hz : 0≤(s:ℝ)-18 := sub_nonneg.mpr (by exact_mod_cast (Nat.le_of_not_gt hb))
      have he : testPoly .JB (optimalRoute .JB) (exactValue .JB) s true false true =
          (s:ℝ)^2*((34153/12:ℝ)+(3785059/7992:ℝ)*((s:ℝ)-18)^1+(1463413/47952:ℝ)*((s:ℝ)-18)^2+(16225/15984:ℝ)*((s:ℝ)-18)^3+(197/11988:ℝ)*((s:ℝ)-18)^4) := by
        norm_num [testPoly,sizeMass,weights_closed,closedWeights,source,target,
          normalizer,routeEvent,event,outputMass,optimalRoute,keep,exactValue] <;> ring
      rw [he]
      positivity
  · by_cases hb : s<18
    · interval_cases s <;> norm_num [testPoly,sizeMass,weights_closed,closedWeights,
        source,target,normalizer,routeEvent,event,outputMass,optimalRoute,keep,exactValue]
    · have hz : 0≤(s:ℝ)-18 := sub_nonneg.mpr (by exact_mod_cast (Nat.le_of_not_gt hb))
      have he : testPoly .JB (optimalRoute .JB) (exactValue .JB) s true true false =
          (s:ℝ)^2*((26792/3:ℝ)+(6518399/3996:ℝ)*((s:ℝ)-18)^1+(312055/2997:ℝ)*((s:ℝ)-18)^2+(2575/999:ℝ)*((s:ℝ)-18)^3+(197/11988:ℝ)*((s:ℝ)-18)^4) := by
        norm_num [testPoly,sizeMass,weights_closed,closedWeights,source,target,
          normalizer,routeEvent,event,outputMass,optimalRoute,keep,exactValue] <;> ring
      rw [he]
      positivity
  · by_cases hb : s<18
    · interval_cases s <;> norm_num [testPoly,sizeMass,weights_closed,closedWeights,
        source,target,normalizer,routeEvent,event,outputMass,optimalRoute,keep,exactValue]
    · have hz : 0≤(s:ℝ)-18 := sub_nonneg.mpr (by exact_mod_cast (Nat.le_of_not_gt hb))
      have he : testPoly .JB (optimalRoute .JB) (exactValue .JB) s true true true =
          (s:ℝ)^2*((13396/3:ℝ)+(1633327/1998:ℝ)*((s:ℝ)-18)^1+(655813/11988:ℝ)*((s:ℝ)-18)^2+(1576/999:ℝ)*((s:ℝ)-18)^3+(197/11988:ℝ)*((s:ℝ)-18)^4) := by
        norm_num [testPoly,sizeMass,weights_closed,closedWeights,source,target,
          normalizer,routeEvent,event,outputMass,optimalRoute,keep,exactValue] <;> ring
      rw [he]
      positivity

private theorem upper_JT (s : ℕ) (hs : 2≤s) (a b d : Bool) :
    0≤testPoly .JT (optimalRoute .JT) (exactValue .JT) s a b d := by
  cases a <;> cases b <;> cases d
  · by_cases hb : s<11
    · interval_cases s <;> norm_num [testPoly,sizeMass,weights_closed,closedWeights,
        source,target,normalizer,routeEvent,event,outputMass,optimalRoute,keep,exactValue]
    · have hz : 0≤(s:ℝ)-11 := sub_nonneg.mpr (by exact_mod_cast (Nat.le_of_not_gt hb))
      have he : testPoly .JT (optimalRoute .JT) (exactValue .JT) s false false false =
          (s:ℝ)^2*((77924/29:ℝ)+(368368/435:ℝ)*((s:ℝ)-11)^1+(209461/2175:ℝ)*((s:ℝ)-11)^2+(9982/2175:ℝ)*((s:ℝ)-11)^3+(161/2175:ℝ)*((s:ℝ)-11)^4) := by
        norm_num [testPoly,sizeMass,weights_closed,closedWeights,source,target,
          normalizer,routeEvent,event,outputMass,optimalRoute,keep,exactValue] <;> ring
      rw [he]
      positivity
  · by_cases hb : s<11
    · interval_cases s <;> norm_num [testPoly,sizeMass,weights_closed,closedWeights,
        source,target,normalizer,routeEvent,event,outputMass,optimalRoute,keep,exactValue]
    · have hz : 0≤(s:ℝ)-11 := sub_nonneg.mpr (by exact_mod_cast (Nat.le_of_not_gt hb))
      have he : testPoly .JT (optimalRoute .JT) (exactValue .JT) s false false true =
          (s:ℝ)^2*((59/29:ℝ)+(2897/290:ℝ)*((s:ℝ)-11)^1+(41197/4350:ℝ)*((s:ℝ)-11)^2+(3457/2175:ℝ)*((s:ℝ)-11)^3+(161/2175:ℝ)*((s:ℝ)-11)^4) := by
        norm_num [testPoly,sizeMass,weights_closed,closedWeights,source,target,
          normalizer,routeEvent,event,outputMass,optimalRoute,keep,exactValue] <;> ring
      rw [he]
      positivity
  · by_cases hb : s<11
    · interval_cases s <;> norm_num [testPoly,sizeMass,weights_closed,closedWeights,
        source,target,normalizer,routeEvent,event,outputMass,optimalRoute,keep,exactValue]
    · have hz : 0≤(s:ℝ)-11 := sub_nonneg.mpr (by exact_mod_cast (Nat.le_of_not_gt hb))
      have he : testPoly .JT (optimalRoute .JT) (exactValue .JT) s false true false =
          (s:ℝ)^2*((191663/58:ℝ)+(1902817/1740:ℝ)*((s:ℝ)-11)^1+(276886/2175:ℝ)*((s:ℝ)-11)^2+(50803/8700:ℝ)*((s:ℝ)-11)^3+(161/2175:ℝ)*((s:ℝ)-11)^4) := by
        norm_num [testPoly,sizeMass,weights_closed,closedWeights,source,target,
          normalizer,routeEvent,event,outputMass,optimalRoute,keep,exactValue] <;> ring
      rw [he]
      positivity
  · by_cases hb : s<11
    · interval_cases s <;> norm_num [testPoly,sizeMass,weights_closed,closedWeights,
        source,target,normalizer,routeEvent,event,outputMass,optimalRoute,keep,exactValue]
    · have hz : 0≤(s:ℝ)-11 := sub_nonneg.mpr (by exact_mod_cast (Nat.le_of_not_gt hb))
      have he : testPoly .JT (optimalRoute .JT) (exactValue .JT) s false true true =
          (s:ℝ)^2*((35933/58:ℝ)+(148909/580:ℝ)*((s:ℝ)-11)^1+(176047/4350:ℝ)*((s:ℝ)-11)^2+(24703/8700:ℝ)*((s:ℝ)-11)^3+(161/2175:ℝ)*((s:ℝ)-11)^4) := by
        norm_num [testPoly,sizeMass,weights_closed,closedWeights,source,target,
          normalizer,routeEvent,event,outputMass,optimalRoute,keep,exactValue] <;> ring
      rw [he]
      positivity
  · by_cases hb : s<11
    · interval_cases s <;> norm_num [testPoly,sizeMass,weights_closed,closedWeights,
        source,target,normalizer,routeEvent,event,outputMass,optimalRoute,keep,exactValue]
    · have hz : 0≤(s:ℝ)-11 := sub_nonneg.mpr (by exact_mod_cast (Nat.le_of_not_gt hb))
      have he : testPoly .JT (optimalRoute .JT) (exactValue .JT) s true false false =
          (s:ℝ)^2*((275763/58:ℝ)+(2500217/1740:ℝ)*((s:ℝ)-11)^1+(220599/1450:ℝ)*((s:ℝ)-11)^2+(55153/8700:ℝ)*((s:ℝ)-11)^3+(161/2175:ℝ)*((s:ℝ)-11)^4) := by
        norm_num [testPoly,sizeMass,weights_closed,closedWeights,source,target,
          normalizer,routeEvent,event,outputMass,optimalRoute,keep,exactValue] <;> ring
      rw [he]
      positivity
  · by_cases hb : s<11
    · interval_cases s <;> norm_num [testPoly,sizeMass,weights_closed,closedWeights,
        source,target,normalizer,routeEvent,event,outputMass,optimalRoute,keep,exactValue]
    · have hz : 0≤(s:ℝ)-11 := sub_nonneg.mpr (by exact_mod_cast (Nat.le_of_not_gt hb))
      have he : testPoly .JT (optimalRoute .JT) (exactValue .JT) s true false true =
          (s:ℝ)^2*((120033/58:ℝ)+(1044127/1740:ℝ)*((s:ℝ)-11)^1+(142036/2175:ℝ)*((s:ℝ)-11)^2+(29053/8700:ℝ)*((s:ℝ)-11)^3+(161/2175:ℝ)*((s:ℝ)-11)^4) := by
        norm_num [testPoly,sizeMass,weights_closed,closedWeights,source,target,
          normalizer,routeEvent,event,outputMass,optimalRoute,keep,exactValue] <;> ring
      rw [he]
      positivity
  · by_cases hb : s<11
    · interval_cases s <;> norm_num [testPoly,sizeMass,weights_closed,closedWeights,
        source,target,normalizer,routeEvent,event,outputMass,optimalRoute,keep,exactValue]
    · have hz : 0≤(s:ℝ)-11 := sub_nonneg.mpr (by exact_mod_cast (Nat.le_of_not_gt hb))
      have he : testPoly .JT (optimalRoute .JT) (exactValue .JT) s true true false =
          (s:ℝ)^2*((155789/29:ℝ)+(1464781/870:ℝ)*((s:ℝ)-11)^1+(265549/1450:ℝ)*((s:ℝ)-11)^2+(16507/2175:ℝ)*((s:ℝ)-11)^3+(161/2175:ℝ)*((s:ℝ)-11)^4) := by
        norm_num [testPoly,sizeMass,weights_closed,closedWeights,source,target,
          normalizer,routeEvent,event,outputMass,optimalRoute,keep,exactValue] <;> ring
      rw [he]
      positivity
  · by_cases hb : s<11
    · interval_cases s <;> norm_num [testPoly,sizeMass,weights_closed,closedWeights,
        source,target,normalizer,routeEvent,event,outputMass,optimalRoute,keep,exactValue]
    · have hz : 0≤(s:ℝ)-11 := sub_nonneg.mpr (by exact_mod_cast (Nat.le_of_not_gt hb))
      have he : testPoly .JT (optimalRoute .JT) (exactValue .JT) s true true true =
          (s:ℝ)^2*((77924/29:ℝ)+(368368/435:ℝ)*((s:ℝ)-11)^1+(209461/2175:ℝ)*((s:ℝ)-11)^2+(9982/2175:ℝ)*((s:ℝ)-11)^3+(161/2175:ℝ)*((s:ℝ)-11)^4) := by
        norm_num [testPoly,sizeMass,weights_closed,closedWeights,source,target,
          normalizer,routeEvent,event,outputMass,optimalRoute,keep,exactValue] <;> ring
      rw [he]
      positivity

private theorem upper_BJ (s : ℕ) (hs : 2≤s) (a b d : Bool) :
    0≤testPoly .BJ (optimalRoute .BJ) (exactValue .BJ) s a b d := by
  cases a <;> cases b <;> cases d
  · by_cases hb : s<2
    · omega
    · have hz : 0≤(s:ℝ)-2 := sub_nonneg.mpr (by exact_mod_cast (Nat.le_of_not_gt hb))
      have he : testPoly .BJ (optimalRoute .BJ) (exactValue .BJ) s false false false =
          (s:ℝ)^2*((49/4:ℝ)+(1967/96:ℝ)*((s:ℝ)-2)^1+(1799/192:ℝ)*((s:ℝ)-2)^2+(7/6:ℝ)*((s:ℝ)-2)^3+(7/192:ℝ)*((s:ℝ)-2)^4) := by
        norm_num [testPoly,sizeMass,weights_closed,closedWeights,source,target,
          normalizer,routeEvent,event,outputMass,optimalRoute,keep,exactValue] <;> ring
      rw [he]
      positivity
  · by_cases hb : s<2
    · omega
    · have hz : 0≤(s:ℝ)-2 := sub_nonneg.mpr (by exact_mod_cast (Nat.le_of_not_gt hb))
      have he : testPoly .BJ (optimalRoute .BJ) (exactValue .BJ) s false false true =
          (s:ℝ)^2*((49/4:ℝ)+(1289/64:ℝ)*((s:ℝ)-2)^1+(295/32:ℝ)*((s:ℝ)-2)^2+(85/64:ℝ)*((s:ℝ)-2)^3+(0:ℝ)*((s:ℝ)-2)^4) := by
        norm_num [testPoly,sizeMass,weights_closed,closedWeights,source,target,
          normalizer,routeEvent,event,outputMass,optimalRoute,keep,exactValue] <;> ring
      rw [he]
      positivity
  · by_cases hb : s<2
    · omega
    · have hz : 0≤(s:ℝ)-2 := sub_nonneg.mpr (by exact_mod_cast (Nat.le_of_not_gt hb))
      have he : testPoly .BJ (optimalRoute .BJ) (exactValue .BJ) s false true false =
          (s:ℝ)^2*((0:ℝ)+(1537/192:ℝ)*((s:ℝ)-2)^1+(143/16:ℝ)*((s:ℝ)-2)^2+(193/192:ℝ)*((s:ℝ)-2)^3+(7/96:ℝ)*((s:ℝ)-2)^4) := by
        norm_num [testPoly,sizeMass,weights_closed,closedWeights,source,target,
          normalizer,routeEvent,event,outputMass,optimalRoute,keep,exactValue] <;> ring
      rw [he]
      positivity
  · by_cases hb : s<2
    · omega
    · have hz : 0≤(s:ℝ)-2 := sub_nonneg.mpr (by exact_mod_cast (Nat.le_of_not_gt hb))
      have he : testPoly .BJ (optimalRoute .BJ) (exactValue .BJ) s false true true =
          (s:ℝ)^2*((0:ℝ)+(245/32:ℝ)*((s:ℝ)-2)^1+(1687/192:ℝ)*((s:ℝ)-2)^2+(7/6:ℝ)*((s:ℝ)-2)^3+(7/192:ℝ)*((s:ℝ)-2)^4) := by
        norm_num [testPoly,sizeMass,weights_closed,closedWeights,source,target,
          normalizer,routeEvent,event,outputMass,optimalRoute,keep,exactValue] <;> ring
      rw [he]
      positivity
  · by_cases hb : s<2
    · omega
    · have hz : 0≤(s:ℝ)-2 := sub_nonneg.mpr (by exact_mod_cast (Nat.le_of_not_gt hb))
      have he : testPoly .BJ (optimalRoute .BJ) (exactValue .BJ) s true false false =
          (s:ℝ)^2*((49/2:ℝ)+(3199/96:ℝ)*((s:ℝ)-2)^1+(637/64:ℝ)*((s:ℝ)-2)^2+(7/6:ℝ)*((s:ℝ)-2)^3+(7/192:ℝ)*((s:ℝ)-2)^4) := by
        norm_num [testPoly,sizeMass,weights_closed,closedWeights,source,target,
          normalizer,routeEvent,event,outputMass,optimalRoute,keep,exactValue] <;> ring
      rw [he]
      positivity
  · by_cases hb : s<2
    · omega
    · have hz : 0≤(s:ℝ)-2 := sub_nonneg.mpr (by exact_mod_cast (Nat.le_of_not_gt hb))
      have he : testPoly .BJ (optimalRoute .BJ) (exactValue .BJ) s true false true =
          (s:ℝ)^2*((49/2:ℝ)+(6331/192:ℝ)*((s:ℝ)-2)^1+(941/96:ℝ)*((s:ℝ)-2)^2+(85/64:ℝ)*((s:ℝ)-2)^3+(0:ℝ)*((s:ℝ)-2)^4) := by
        norm_num [testPoly,sizeMass,weights_closed,closedWeights,source,target,
          normalizer,routeEvent,event,outputMass,optimalRoute,keep,exactValue] <;> ring
      rw [he]
      positivity
  · by_cases hb : s<2
    · omega
    · have hz : 0≤(s:ℝ)-2 := sub_nonneg.mpr (by exact_mod_cast (Nat.le_of_not_gt hb))
      have he : testPoly .BJ (optimalRoute .BJ) (exactValue .BJ) s true true false =
          (s:ℝ)^2*((49/4:ℝ)+(4001/192:ℝ)*((s:ℝ)-2)^1+(457/48:ℝ)*((s:ℝ)-2)^2+(193/192:ℝ)*((s:ℝ)-2)^3+(7/96:ℝ)*((s:ℝ)-2)^4) := by
        norm_num [testPoly,sizeMass,weights_closed,closedWeights,source,target,
          normalizer,routeEvent,event,outputMass,optimalRoute,keep,exactValue] <;> ring
      rw [he]
      positivity
  · by_cases hb : s<2
    · omega
    · have hz : 0≤(s:ℝ)-2 := sub_nonneg.mpr (by exact_mod_cast (Nat.le_of_not_gt hb))
      have he : testPoly .BJ (optimalRoute .BJ) (exactValue .BJ) s true true true =
          (s:ℝ)^2*((49/4:ℝ)+(1967/96:ℝ)*((s:ℝ)-2)^1+(1799/192:ℝ)*((s:ℝ)-2)^2+(7/6:ℝ)*((s:ℝ)-2)^3+(7/192:ℝ)*((s:ℝ)-2)^4) := by
        norm_num [testPoly,sizeMass,weights_closed,closedWeights,source,target,
          normalizer,routeEvent,event,outputMass,optimalRoute,keep,exactValue] <;> ring
      rw [he]
      positivity

private theorem upper_BT (s : ℕ) (hs : 2≤s) (a b d : Bool) :
    0≤testPoly .BT (optimalRoute .BT) (exactValue .BT) s a b d := by
  cases a <;> cases b <;> cases d
  · by_cases hb : s<8
    · interval_cases s <;> norm_num [testPoly,sizeMass,weights_closed,closedWeights,
        source,target,normalizer,routeEvent,event,outputMass,optimalRoute,keep,exactValue]
    · have hz : 0≤(s:ℝ)-8 := sub_nonneg.mpr (by exact_mod_cast (Nat.le_of_not_gt hb))
      have he : testPoly .BT (optimalRoute .BT) (exactValue .BT) s false false false =
          (s:ℝ)^2*((92160/91:ℝ)+(288000/637:ℝ)*((s:ℝ)-8)^1+(47520/637:ℝ)*((s:ℝ)-8)^2+(3420/637:ℝ)*((s:ℝ)-8)^3+(90/637:ℝ)*((s:ℝ)-8)^4) := by
        norm_num [testPoly,sizeMass,weights_closed,closedWeights,source,target,
          normalizer,routeEvent,event,outputMass,optimalRoute,keep,exactValue] <;> ring
      rw [he]
      positivity
  · by_cases hb : s<8
    · interval_cases s <;> norm_num [testPoly,sizeMass,weights_closed,closedWeights,
        source,target,normalizer,routeEvent,event,outputMass,optimalRoute,keep,exactValue]
    · have hz : 0≤(s:ℝ)-8 := sub_nonneg.mpr (by exact_mod_cast (Nat.le_of_not_gt hb))
      have he : testPoly .BT (optimalRoute .BT) (exactValue .BT) s false false true =
          (s:ℝ)^2*((432/91:ℝ)+(8994/637:ℝ)*((s:ℝ)-8)^1+(7389/637:ℝ)*((s:ℝ)-8)^2+(1509/637:ℝ)*((s:ℝ)-8)^3+(90/637:ℝ)*((s:ℝ)-8)^4) := by
        norm_num [testPoly,sizeMass,weights_closed,closedWeights,source,target,
          normalizer,routeEvent,event,outputMass,optimalRoute,keep,exactValue] <;> ring
      rw [he]
      positivity
  · by_cases hb : s<8
    · interval_cases s <;> norm_num [testPoly,sizeMass,weights_closed,closedWeights,
        source,target,normalizer,routeEvent,event,outputMass,optimalRoute,keep,exactValue]
    · have hz : 0≤(s:ℝ)-8 := sub_nonneg.mpr (by exact_mod_cast (Nat.le_of_not_gt hb))
      have he : testPoly .BT (optimalRoute .BT) (exactValue .BT) s false true false =
          (s:ℝ)^2*((168600/91:ℝ)+(538341/637:ℝ)*((s:ℝ)-8)^1+(85740/637:ℝ)*((s:ℝ)-8)^2+(5331/637:ℝ)*((s:ℝ)-8)^3+(90/637:ℝ)*((s:ℝ)-8)^4) := by
        norm_num [testPoly,sizeMass,weights_closed,closedWeights,source,target,
          normalizer,routeEvent,event,outputMass,optimalRoute,keep,exactValue] <;> ring
      rw [he]
      positivity
  · by_cases hb : s<8
    · interval_cases s <;> norm_num [testPoly,sizeMass,weights_closed,closedWeights,
        source,target,normalizer,routeEvent,event,outputMass,optimalRoute,keep,exactValue]
    · have hz : 0≤(s:ℝ)-8 := sub_nonneg.mpr (by exact_mod_cast (Nat.le_of_not_gt hb))
      have he : testPoly .BT (optimalRoute .BT) (exactValue .BT) s false true true =
          (s:ℝ)^2*((76872/91:ℝ)+(259335/637:ℝ)*((s:ℝ)-8)^1+(45609/637:ℝ)*((s:ℝ)-8)^2+(3420/637:ℝ)*((s:ℝ)-8)^3+(90/637:ℝ)*((s:ℝ)-8)^4) := by
        norm_num [testPoly,sizeMass,weights_closed,closedWeights,source,target,
          normalizer,routeEvent,event,outputMass,optimalRoute,keep,exactValue] <;> ring
      rw [he]
      positivity
  · by_cases hb : s<8
    · interval_cases s <;> norm_num [testPoly,sizeMass,weights_closed,closedWeights,
        source,target,normalizer,routeEvent,event,outputMass,optimalRoute,keep,exactValue]
    · have hz : 0≤(s:ℝ)-8 := sub_nonneg.mpr (by exact_mod_cast (Nat.le_of_not_gt hb))
      have he : testPoly .BT (optimalRoute .BT) (exactValue .BT) s true false false =
          (s:ℝ)^2*((107448/91:ℝ)+(316665/637:ℝ)*((s:ℝ)-8)^1+(49431/637:ℝ)*((s:ℝ)-8)^2+(3420/637:ℝ)*((s:ℝ)-8)^3+(90/637:ℝ)*((s:ℝ)-8)^4) := by
        norm_num [testPoly,sizeMass,weights_closed,closedWeights,source,target,
          normalizer,routeEvent,event,outputMass,optimalRoute,keep,exactValue] <;> ring
      rw [he]
      positivity
  · by_cases hb : s<8
    · interval_cases s <;> norm_num [testPoly,sizeMass,weights_closed,closedWeights,
        source,target,normalizer,routeEvent,event,outputMass,optimalRoute,keep,exactValue]
    · have hz : 0≤(s:ℝ)-8 := sub_nonneg.mpr (by exact_mod_cast (Nat.le_of_not_gt hb))
      have he : testPoly .BT (optimalRoute .BT) (exactValue .BT) s true false true =
          (s:ℝ)^2*((15720/91:ℝ)+(37659/637:ℝ)*((s:ℝ)-8)^1+(9300/637:ℝ)*((s:ℝ)-8)^2+(1509/637:ℝ)*((s:ℝ)-8)^3+(90/637:ℝ)*((s:ℝ)-8)^4) := by
        norm_num [testPoly,sizeMass,weights_closed,closedWeights,source,target,
          normalizer,routeEvent,event,outputMass,optimalRoute,keep,exactValue] <;> ring
      rw [he]
      positivity
  · by_cases hb : s<8
    · interval_cases s <;> norm_num [testPoly,sizeMass,weights_closed,closedWeights,
        source,target,normalizer,routeEvent,event,outputMass,optimalRoute,keep,exactValue]
    · have hz : 0≤(s:ℝ)-8 := sub_nonneg.mpr (by exact_mod_cast (Nat.le_of_not_gt hb))
      have he : testPoly .BT (optimalRoute .BT) (exactValue .BT) s true true false =
          (s:ℝ)^2*((183888/91:ℝ)+(567006/637:ℝ)*((s:ℝ)-8)^1+(87651/637:ℝ)*((s:ℝ)-8)^2+(5331/637:ℝ)*((s:ℝ)-8)^3+(90/637:ℝ)*((s:ℝ)-8)^4) := by
        norm_num [testPoly,sizeMass,weights_closed,closedWeights,source,target,
          normalizer,routeEvent,event,outputMass,optimalRoute,keep,exactValue] <;> ring
      rw [he]
      positivity
  · by_cases hb : s<8
    · interval_cases s <;> norm_num [testPoly,sizeMass,weights_closed,closedWeights,
        source,target,normalizer,routeEvent,event,outputMass,optimalRoute,keep,exactValue]
    · have hz : 0≤(s:ℝ)-8 := sub_nonneg.mpr (by exact_mod_cast (Nat.le_of_not_gt hb))
      have he : testPoly .BT (optimalRoute .BT) (exactValue .BT) s true true true =
          (s:ℝ)^2*((92160/91:ℝ)+(288000/637:ℝ)*((s:ℝ)-8)^1+(47520/637:ℝ)*((s:ℝ)-8)^2+(3420/637:ℝ)*((s:ℝ)-8)^3+(90/637:ℝ)*((s:ℝ)-8)^4) := by
        norm_num [testPoly,sizeMass,weights_closed,closedWeights,source,target,
          normalizer,routeEvent,event,outputMass,optimalRoute,keep,exactValue] <;> ring
      rw [he]
      positivity

private theorem upper_TJ (s : ℕ) (hs : 2≤s) (a b d : Bool) :
    0≤testPoly .TJ (optimalRoute .TJ) (exactValue .TJ) s a b d := by
  cases a <;> cases b <;> cases d
  · by_cases hb : s<7
    · interval_cases s <;> norm_num [testPoly,sizeMass,weights_closed,closedWeights,
        source,target,normalizer,routeEvent,event,outputMass,optimalRoute,keep,exactValue]
    · have hz : 0≤(s:ℝ)-7 := sub_nonneg.mpr (by exact_mod_cast (Nat.le_of_not_gt hb))
      have he : testPoly .TJ (optimalRoute .TJ) (exactValue .TJ) s false false false =
          (s:ℝ)^2*((27489/79:ℝ)+(175406/1027:ℝ)*((s:ℝ)-7)^1+(122111/4108:ℝ)*((s:ℝ)-7)^2+(4301/2054:ℝ)*((s:ℝ)-7)^3+(187/4108:ℝ)*((s:ℝ)-7)^4) := by
        norm_num [testPoly,sizeMass,weights_closed,closedWeights,source,target,
          normalizer,routeEvent,event,outputMass,optimalRoute,keep,exactValue] <;> ring
      rw [he]
      positivity
  · by_cases hb : s<7
    · interval_cases s <;> norm_num [testPoly,sizeMass,weights_closed,closedWeights,
        source,target,normalizer,routeEvent,event,outputMass,optimalRoute,keep,exactValue]
    · have hz : 0≤(s:ℝ)-7 := sub_nonneg.mpr (by exact_mod_cast (Nat.le_of_not_gt hb))
      have he : testPoly .TJ (optimalRoute .TJ) (exactValue .TJ) s false false true =
          (s:ℝ)^2*((52924/79:ℝ)+(2065177/6162:ℝ)*((s:ℝ)-7)^1+(690985/12324:ℝ)*((s:ℝ)-7)^2+(12885/4108:ℝ)*((s:ℝ)-7)^3+(0:ℝ)*((s:ℝ)-7)^4) := by
        norm_num [testPoly,sizeMass,weights_closed,closedWeights,source,target,
          normalizer,routeEvent,event,outputMass,optimalRoute,keep,exactValue] <;> ring
      rw [he]
      positivity
  · by_cases hb : s<7
    · interval_cases s <;> norm_num [testPoly,sizeMass,weights_closed,closedWeights,
        source,target,normalizer,routeEvent,event,outputMass,optimalRoute,keep,exactValue]
    · have hz : 0≤(s:ℝ)-7 := sub_nonneg.mpr (by exact_mod_cast (Nat.le_of_not_gt hb))
      have he : testPoly .TJ (optimalRoute .TJ) (exactValue .TJ) s false true false =
          (s:ℝ)^2*((0:ℝ)+(2277/2054:ℝ)*((s:ℝ)-7)^1+(13209/4108:ℝ)*((s:ℝ)-7)^2+(4319/4108:ℝ)*((s:ℝ)-7)^3+(187/2054:ℝ)*((s:ℝ)-7)^4) := by
        norm_num [testPoly,sizeMass,weights_closed,closedWeights,source,target,
          normalizer,routeEvent,event,outputMass,optimalRoute,keep,exactValue] <;> ring
      rw [he]
      positivity
  · by_cases hb : s<7
    · interval_cases s <;> norm_num [testPoly,sizeMass,weights_closed,closedWeights,
        source,target,normalizer,routeEvent,event,outputMass,optimalRoute,keep,exactValue]
    · have hz : 0≤(s:ℝ)-7 := sub_nonneg.mpr (by exact_mod_cast (Nat.le_of_not_gt hb))
      have he : testPoly .TJ (optimalRoute .TJ) (exactValue .TJ) s false true true =
          (s:ℝ)^2*((25435/79:ℝ)+(509786/3081:ℝ)*((s:ℝ)-7)^1+(364279/12324:ℝ)*((s:ℝ)-7)^2+(4301/2054:ℝ)*((s:ℝ)-7)^3+(187/4108:ℝ)*((s:ℝ)-7)^4) := by
        norm_num [testPoly,sizeMass,weights_closed,closedWeights,source,target,
          normalizer,routeEvent,event,outputMass,optimalRoute,keep,exactValue] <;> ring
      rw [he]
      positivity
  · by_cases hb : s<7
    · interval_cases s <;> norm_num [testPoly,sizeMass,weights_closed,closedWeights,
        source,target,normalizer,routeEvent,event,outputMass,optimalRoute,keep,exactValue]
    · have hz : 0≤(s:ℝ)-7 := sub_nonneg.mpr (by exact_mod_cast (Nat.le_of_not_gt hb))
      have he : testPoly .TJ (optimalRoute .TJ) (exactValue .TJ) s true false false =
          (s:ℝ)^2*((29543/79:ℝ)+(542650/3081:ℝ)*((s:ℝ)-7)^1+(368387/12324:ℝ)*((s:ℝ)-7)^2+(4301/2054:ℝ)*((s:ℝ)-7)^3+(187/4108:ℝ)*((s:ℝ)-7)^4) := by
        norm_num [testPoly,sizeMass,weights_closed,closedWeights,source,target,
          normalizer,routeEvent,event,outputMass,optimalRoute,keep,exactValue] <;> ring
      rw [he]
      positivity
  · by_cases hb : s<7
    · interval_cases s <;> norm_num [testPoly,sizeMass,weights_closed,closedWeights,
        source,target,normalizer,routeEvent,event,outputMass,optimalRoute,keep,exactValue]
    · have hz : 0≤(s:ℝ)-7 := sub_nonneg.mpr (by exact_mod_cast (Nat.le_of_not_gt hb))
      have he : testPoly .TJ (optimalRoute .TJ) (exactValue .TJ) s true false true =
          (s:ℝ)^2*((54978/79:ℝ)+(699347/2054:ℝ)*((s:ℝ)-7)^1+(231013/4108:ℝ)*((s:ℝ)-7)^2+(12885/4108:ℝ)*((s:ℝ)-7)^3+(0:ℝ)*((s:ℝ)-7)^4) := by
        norm_num [testPoly,sizeMass,weights_closed,closedWeights,source,target,
          normalizer,routeEvent,event,outputMass,optimalRoute,keep,exactValue] <;> ring
      rw [he]
      positivity
  · by_cases hb : s<7
    · interval_cases s <;> norm_num [testPoly,sizeMass,weights_closed,closedWeights,
        source,target,normalizer,routeEvent,event,outputMass,optimalRoute,keep,exactValue]
    · have hz : 0≤(s:ℝ)-7 := sub_nonneg.mpr (by exact_mod_cast (Nat.le_of_not_gt hb))
      have he : testPoly .TJ (optimalRoute .TJ) (exactValue .TJ) s true true false =
          (s:ℝ)^2*((26:ℝ)+(39695/6162:ℝ)*((s:ℝ)-7)^1+(41681/12324:ℝ)*((s:ℝ)-7)^2+(4319/4108:ℝ)*((s:ℝ)-7)^3+(187/2054:ℝ)*((s:ℝ)-7)^4) := by
        norm_num [testPoly,sizeMass,weights_closed,closedWeights,source,target,
          normalizer,routeEvent,event,outputMass,optimalRoute,keep,exactValue] <;> ring
      rw [he]
      positivity
  · by_cases hb : s<7
    · interval_cases s <;> norm_num [testPoly,sizeMass,weights_closed,closedWeights,
        source,target,normalizer,routeEvent,event,outputMass,optimalRoute,keep,exactValue]
    · have hz : 0≤(s:ℝ)-7 := sub_nonneg.mpr (by exact_mod_cast (Nat.le_of_not_gt hb))
      have he : testPoly .TJ (optimalRoute .TJ) (exactValue .TJ) s true true true =
          (s:ℝ)^2*((27489/79:ℝ)+(175406/1027:ℝ)*((s:ℝ)-7)^1+(122111/4108:ℝ)*((s:ℝ)-7)^2+(4301/2054:ℝ)*((s:ℝ)-7)^3+(187/4108:ℝ)*((s:ℝ)-7)^4) := by
        norm_num [testPoly,sizeMass,weights_closed,closedWeights,source,target,
          normalizer,routeEvent,event,outputMass,optimalRoute,keep,exactValue] <;> ring
      rw [he]
      positivity

private theorem upper_TB (s : ℕ) (hs : 2≤s) (a b d : Bool) :
    0≤testPoly .TB (optimalRoute .TB) (exactValue .TB) s a b d := by
  cases a <;> cases b <;> cases d
  · by_cases hb : s<6
    · interval_cases s <;> norm_num [testPoly,sizeMass,weights_closed,closedWeights,
        source,target,normalizer,routeEvent,event,outputMass,optimalRoute,keep,exactValue]
    · have hz : 0≤(s:ℝ)-6 := sub_nonneg.mpr (by exact_mod_cast (Nat.le_of_not_gt hb))
      have he : testPoly .TB (optimalRoute .TB) (exactValue .TB) s false false false =
          (s:ℝ)^2*((1620/7:ℝ)+(135:ℝ)*((s:ℝ)-6)^1+(405/14:ℝ)*((s:ℝ)-6)^2+(75/28:ℝ)*((s:ℝ)-6)^3+(5/56:ℝ)*((s:ℝ)-6)^4) := by
        norm_num [testPoly,sizeMass,weights_closed,closedWeights,source,target,
          normalizer,routeEvent,event,outputMass,optimalRoute,keep,exactValue] <;> ring
      rw [he]
      positivity
  · by_cases hb : s<6
    · interval_cases s <;> norm_num [testPoly,sizeMass,weights_closed,closedWeights,
        source,target,normalizer,routeEvent,event,outputMass,optimalRoute,keep,exactValue]
    · have hz : 0≤(s:ℝ)-6 := sub_nonneg.mpr (by exact_mod_cast (Nat.le_of_not_gt hb))
      have he : testPoly .TB (optimalRoute .TB) (exactValue .TB) s false false true =
          (s:ℝ)^2*((3240/7:ℝ)+(267:ℝ)*((s:ℝ)-6)^1+(205/4:ℝ)*((s:ℝ)-6)^2+(183/56:ℝ)*((s:ℝ)-6)^3+(0:ℝ)*((s:ℝ)-6)^4) := by
        norm_num [testPoly,sizeMass,weights_closed,closedWeights,source,target,
          normalizer,routeEvent,event,outputMass,optimalRoute,keep,exactValue] <;> ring
      rw [he]
      positivity
  · by_cases hb : s<6
    · interval_cases s <;> norm_num [testPoly,sizeMass,weights_closed,closedWeights,
        source,target,normalizer,routeEvent,event,outputMass,optimalRoute,keep,exactValue]
    · have hz : 0≤(s:ℝ)-6 := sub_nonneg.mpr (by exact_mod_cast (Nat.le_of_not_gt hb))
      have he : testPoly .TB (optimalRoute .TB) (exactValue .TB) s false true false =
          (s:ℝ)^2*((585/7:ℝ)+(927/28:ℝ)*((s:ℝ)-6)^1+(515/56:ℝ)*((s:ℝ)-6)^2+(29/14:ℝ)*((s:ℝ)-6)^3+(5/28:ℝ)*((s:ℝ)-6)^4) := by
        norm_num [testPoly,sizeMass,weights_closed,closedWeights,source,target,
          normalizer,routeEvent,event,outputMass,optimalRoute,keep,exactValue] <;> ring
      rw [he]
      positivity
  · by_cases hb : s<6
    · interval_cases s <;> norm_num [testPoly,sizeMass,weights_closed,closedWeights,
        source,target,normalizer,routeEvent,event,outputMass,optimalRoute,keep,exactValue]
    · have hz : 0≤(s:ℝ)-6 := sub_nonneg.mpr (by exact_mod_cast (Nat.le_of_not_gt hb))
      have he : testPoly .TB (optimalRoute .TB) (exactValue .TB) s false true true =
          (s:ℝ)^2*((315:ℝ)+(4623/28:ℝ)*((s:ℝ)-6)^1+(1765/56:ℝ)*((s:ℝ)-6)^2+(149/56:ℝ)*((s:ℝ)-6)^3+(5/56:ℝ)*((s:ℝ)-6)^4) := by
        norm_num [testPoly,sizeMass,weights_closed,closedWeights,source,target,
          normalizer,routeEvent,event,outputMass,optimalRoute,keep,exactValue] <;> ring
      rw [he]
      positivity
  · by_cases hb : s<6
    · interval_cases s <;> norm_num [testPoly,sizeMass,weights_closed,closedWeights,
        source,target,normalizer,routeEvent,event,outputMass,optimalRoute,keep,exactValue]
    · have hz : 0≤(s:ℝ)-6 := sub_nonneg.mpr (by exact_mod_cast (Nat.le_of_not_gt hb))
      have he : testPoly .TB (optimalRoute .TB) (exactValue .TB) s true false false =
          (s:ℝ)^2*((1035/7:ℝ)+(2937/28:ℝ)*((s:ℝ)-6)^1+(1475/56:ℝ)*((s:ℝ)-6)^2+(151/56:ℝ)*((s:ℝ)-6)^3+(5/56:ℝ)*((s:ℝ)-6)^4) := by
        norm_num [testPoly,sizeMass,weights_closed,closedWeights,source,target,
          normalizer,routeEvent,event,outputMass,optimalRoute,keep,exactValue] <;> ring
      rw [he]
      positivity
  · by_cases hb : s<6
    · interval_cases s <;> norm_num [testPoly,sizeMass,weights_closed,closedWeights,
        source,target,normalizer,routeEvent,event,outputMass,optimalRoute,keep,exactValue]
    · have hz : 0≤(s:ℝ)-6 := sub_nonneg.mpr (by exact_mod_cast (Nat.le_of_not_gt hb))
      have he : testPoly .TB (optimalRoute .TB) (exactValue .TB) s true false true =
          (s:ℝ)^2*((2655/7:ℝ)+(6633/28:ℝ)*((s:ℝ)-6)^1+(2725/56:ℝ)*((s:ℝ)-6)^2+(23/7:ℝ)*((s:ℝ)-6)^3+(0:ℝ)*((s:ℝ)-6)^4) := by
        norm_num [testPoly,sizeMass,weights_closed,closedWeights,source,target,
          normalizer,routeEvent,event,outputMass,optimalRoute,keep,exactValue] <;> ring
      rw [he]
      positivity
  · by_cases hb : s<6
    · interval_cases s <;> norm_num [testPoly,sizeMass,weights_closed,closedWeights,
        source,target,normalizer,routeEvent,event,outputMass,optimalRoute,keep,exactValue]
    · have hz : 0≤(s:ℝ)-6 := sub_nonneg.mpr (by exact_mod_cast (Nat.le_of_not_gt hb))
      have he : testPoly .TB (optimalRoute .TB) (exactValue .TB) s true true false =
          (s:ℝ)^2*((0:ℝ)+(3:ℝ)*((s:ℝ)-6)^1+(185/28:ℝ)*((s:ℝ)-6)^2+(117/56:ℝ)*((s:ℝ)-6)^3+(5/28:ℝ)*((s:ℝ)-6)^4) := by
        norm_num [testPoly,sizeMass,weights_closed,closedWeights,source,target,
          normalizer,routeEvent,event,outputMass,optimalRoute,keep,exactValue] <;> ring
      rw [he]
      positivity
  · by_cases hb : s<6
    · interval_cases s <;> norm_num [testPoly,sizeMass,weights_closed,closedWeights,
        source,target,normalizer,routeEvent,event,outputMass,optimalRoute,keep,exactValue]
    · have hz : 0≤(s:ℝ)-6 := sub_nonneg.mpr (by exact_mod_cast (Nat.le_of_not_gt hb))
      have he : testPoly .TB (optimalRoute .TB) (exactValue .TB) s true true true =
          (s:ℝ)^2*((1620/7:ℝ)+(135:ℝ)*((s:ℝ)-6)^1+(405/14:ℝ)*((s:ℝ)-6)^2+(75/28:ℝ)*((s:ℝ)-6)^3+(5/56:ℝ)*((s:ℝ)-6)^4) := by
        norm_num [testPoly,sizeMass,weights_closed,closedWeights,source,target,
          normalizer,routeEvent,event,outputMass,optimalRoute,keep,exactValue] <;> ring
      rw [he]
      positivity

private theorem optimal_feasible (c : Comparison3) : feasible c (optimalRoute c) (exactValue c) := by
  refine ⟨?_,?_⟩
  · cases c <;> norm_num [optimalRoute,keep,exactValue]
  · intro s hs a b d
    cases c
    · exact upper_JB s (by simpa [minSize] using hs) a b d
    · exact upper_JT s (by simpa [minSize] using hs) a b d
    · exact upper_BJ s (by simpa [minSize] using hs) a b d
    · have hs1 : 1≤s := by simpa [minSize] using hs
      by_cases h : s=1
      · subst s
        cases a <;> cases b <;> cases d <;>
          norm_num [testPoly,sizeMass,weights_closed,closedWeights,source,target,
            normalizer,routeEvent,event,outputMass,optimalRoute,keep,exactValue]
      · exact upper_BT s (by omega) a b d
    · exact upper_TJ s (by simpa [minSize] using hs) a b d
    · have hs1 : 1≤s := by simpa [minSize] using hs
      by_cases h : s=1
      · subst s
        cases a <;> cases b <;> cases d <;>
          norm_num [testPoly,sizeMass,weights_closed,closedWeights,source,target,
            normalizer,routeEvent,event,outputMass,optimalRoute,keep,exactValue]
      · exact upper_TB s (by omega) a b d

private theorem unrestricted_triangular_lower (c : Comparison3)
    (K : Fin 3→Fin 4→ℝ) (hK : triangular K) (ε : ℝ)
    (H : feasible c K ε) : exactValue c≤ε := by
  have hr (u : Fin 3) : K u 0+K u 1+K u 2+K u 3=1 := by
    have hh := hK.2.1 u
    rw [Fin.sum_univ_four] at hh
    linarith only [hh]
  have h02 : K 0 2=0 := hK.2.2 0 2 (by decide)
  have h03 : K 0 3=0 := hK.2.2 0 3 (by decide)
  have h13 : K 1 3=0 := hK.2.2 1 3 (by decide)
  have h33 : K 2 3≤1 := by linarith [hr 2,hK.1 2 0,hK.1 2 1,hK.1 2 2]
  have h22 : K 1 2≤1 := by linarith [hr 1,hK.1 1 0,hK.1 1 1,hK.1 1 3]
  have h32 : K 2 2+K 2 3≤1 := by linarith [hr 2,hK.1 2 0,hK.1 2 1]
  have h11 : K 0 1+K 0 2≤1 := by linarith [hr 0,hK.1 0 0,hK.1 0 3]
  have h21 : K 1 1+K 1 2≤1 := by linarith [hr 1,hK.1 1 0,hK.1 1 3]
  have h31 : K 2 1+K 2 2+K 2 3≤1 := by linarith [hr 2,hK.1 2 0]
  have hsteady := H.1
  cases c
  · have hh := H.2 18 (by norm_num [minSize]) false false true
    norm_num [testPoly,sizeMass,weights_closed,closedWeights,source,target,
      normalizer,routeEvent,event,outputMass,exactValue] at hh ⊢
    linarith only [hh,h03,h13,h33]
  · have hh := H.2 10 (by norm_num [minSize]) false false true
    norm_num [testPoly,sizeMass,weights_closed,closedWeights,source,target,
      normalizer,routeEvent,event,outputMass,exactValue] at hh ⊢
    linarith only [hh,h03,h13,h33]
  · have hh := H.2 2 (by norm_num [minSize]) false true false
    norm_num [testPoly,sizeMass,weights_closed,closedWeights,source,target,
      normalizer,routeEvent,event,outputMass,exactValue] at hh ⊢
    linarith only [hh,h02,h22]
  · have hh := H.2 7 (by norm_num [minSize]) false false true
    norm_num [testPoly,sizeMass,weights_closed,closedWeights,source,target,
      normalizer,routeEvent,event,outputMass,exactValue] at hh ⊢
    linarith only [hh,h03,h13,h33]
  · have hh := H.2 7 (by norm_num [minSize]) false true false
    norm_num [testPoly,sizeMass,weights_closed,closedWeights,source,target,
      normalizer,routeEvent,event,outputMass,exactValue] at hh ⊢
    linarith only [hh,h02,h22,h32,hsteady]
  · have hh := H.2 6 (by norm_num [minSize]) true true false
    norm_num [testPoly,sizeMass,weights_closed,closedWeights,source,target,
      normalizer,routeEvent,event,outputMass,exactValue] at hh ⊢
    linarith only [hh,h11,h21,h31,hsteady]

/-- Actual count-resolved total-three cardinality comparison: all six
directed scalar containment problems have exact feasible routes and
matching unrestricted triangular-kernel lower bounds over every
integer common feasible size (including singleton for B↔T) and the limiting top-size return test.
The event tests are equivalent to the normalized physical mass
inequalities. Labelled finite-N approximation and its monotone limit
remain the separate written theorem. -/
theorem actual_total_three_containment_optima (c : Comparison3) :
    (∀ s : ℕ,minSize c≤s→∀ K : Fin 3→Fin 4→ℝ,∀ ε : ℝ,∀ a b d : Bool,
      0≤testPoly c K ε s a b d ↔
        event a b d (sizeMass (target c) s)/normalizer (sizeMass (target c) s)-
        routeEvent K a b d (sizeMass (source c) s)/normalizer (sizeMass (source c) s)≤ε) ∧
    triangular (optimalRoute c) ∧ feasible c (optimalRoute c) (exactValue c) ∧
    (∀ K : Fin 3→Fin 4→ℝ,triangular K→∀ ε : ℝ,feasible c K ε→exactValue c≤ε) :=
  ⟨fun s hs K ε a b d=>test_iff c K ε s hs a b d,
    optimal_triangular c,optimal_feasible c,
    fun K hK ε H=>unrestricted_triangular_lower c K hK ε H⟩

#print axioms actual_total_three_containment_optima
end
end D5.S3.Combinatorics.FacialRandomEmbeddings.TotalThreeContainmentDeficiency
