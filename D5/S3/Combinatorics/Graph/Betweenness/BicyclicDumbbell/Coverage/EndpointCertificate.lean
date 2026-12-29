/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/EndpointCertificate
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/ScoreTransfer
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/ScoreTransfer.strict_residual4_of_scores; instance=D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Coverage/Endpoints/Four/Endpoint4Part00.route4_0
   digest: Certify each endpoint pattern by a cut or a canonical endpoint family. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.EndpointTransfer

open SimpleGraph MostafaSubdivision

namespace MostafaLeaf

def validNext {k : ℕ} (degree : Fin k → ℕ) (floor : ℕ) (p : Endpoints k) : Bool :=
  decide (floor ≤ endpointKey p ∧ ∀ v, ports p v ≤ degree v)

def remainingDegree {k : ℕ} (degree : Fin k → ℕ) (p : Endpoints k) : Fin k → ℕ :=
  fun v => degree v - ports p v

def firstPrefixes (k : ℕ) : List (Endpoints k × Endpoints k) :=
  ((endpointChoices k).filter (validNext fixedDegree 0)).flatMap fun p =>
    ((endpointChoices k).filter (validNext (remainingDegree fixedDegree p) (endpointKey p))).map
      (p, ·)

def afterPrefix (k m : ℕ) (startPair : Endpoints k × Endpoints k) :
    List (Fin (m+2) → Endpoints k) :=
  (endpointArrays m (remainingDegree (remainingDegree fixedDegree startPair.1) startPair.2)
    (endpointKey startPair.2)).map fun tail => Fin.cons startPair.1 (Fin.cons startPair.2 tail)

theorem mem_endpoint_prefix {k m : ℕ} {a : Fin (m+2) → Endpoints k}
    (ha : a ∈ endpointArrays (m+2) fixedDegree 0) :
    ∃ startPair ∈ firstPrefixes k, a ∈ afterPrefix k m startPair := by
  change a ∈ ((endpointChoices k).filter (validNext fixedDegree 0)).flatMap
    (fun p => (endpointArrays (m+1) (remainingDegree fixedDegree p) (endpointKey p)).map
      (Fin.cons p)) at ha
  obtain ⟨p,hp,hm⟩ := List.mem_flatMap.mp ha
  obtain ⟨tail,ht,rfl⟩ := List.mem_map.mp hm
  change tail ∈ ((endpointChoices k).filter
    (validNext (remainingDegree fixedDegree p) (endpointKey p))).flatMap (fun q =>
      (endpointArrays m (remainingDegree (remainingDegree fixedDegree p) q) (endpointKey q)).map
        (Fin.cons q)) at ht
  obtain ⟨q,hq,hm⟩ := List.mem_flatMap.mp ht
  obtain ⟨rest,hr,rfl⟩ := List.mem_map.mp hm
  exact ⟨(p,q),List.mem_flatMap.mpr ⟨p,hp,List.mem_map.mpr ⟨q,hq,rfl⟩⟩,
    List.mem_map.mpr ⟨rest,hr,rfl⟩⟩

inductive EndpointRoute (k m : ℕ) where
  | cut (mask : ℕ)
  | move (family : ℕ) (q : Equiv.Perm (Fin k)) (p : Equiv.Perm (Fin m)) (flip : List Bool)

def cutWitness {k m : ℕ} (a : Fin m → Endpoints k) (mask : ℕ) : Bool :=
  let side (i : Fin k) := mask.testBit i.val
  (List.finRange k).any side &&
    (List.finRange k).any (fun i => !side i) &&
    (List.finRange m).all (fun i => side (a i).1 == side (a i).2)

instance {k m : ℕ} (a b : Fin m → Endpoints k) (q : Equiv.Perm (Fin k))
    (p : Equiv.Perm (Fin m)) (flip : Fin m → Bool) : Decidable (EndpointMove a b q p flip) :=
  decidable_of_iff ((∀ i, endpointTuple (recode (blockCode a (fun _ => 0)) q p flip) i = b i) ∧
    (∀ i, (b i).1 = (b i).2 ↔ (a (p i)).1 = (a (p i)).2) ∧
    (∀ i j, b i = b j ↔ a (p i) = a (p j)) ∧
    (∀ i j, i < j → b i = b j → p i < p j))
    ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩,
      fun h => ⟨h.endpoints,h.loop_iff,h.parallel_iff,h.order⟩⟩

def checkRoute {k m : ℕ} (families : List (Fin m → Endpoints k))
    (a : Fin m → Endpoints k) : EndpointRoute k m → Bool
  | .cut mask => (mask < 2^k) && cutWitness a mask
  | .move n q p flip => match families[n]? with
    | none => false
    | some b => decide (EndpointMove a b q p (fun i => flip.getD i.val false))

def EndpointClassified {k m : ℕ} (families : List (Fin m → Endpoints k))
    (a : Fin m → Endpoints k) : Prop :=
  hasCoreCut a = true ∨ ∃ b ∈ families, ∃ q p flip, EndpointMove a b q p flip

theorem checkRoute_sound {k m : ℕ} {families : List (Fin m → Endpoints k)}
    {a : Fin m → Endpoints k} {r : EndpointRoute k m}
    (h : checkRoute families a r = true) : EndpointClassified families a := by
  cases r with
  | cut mask =>
    simp only [checkRoute, Bool.and_eq_true, decide_eq_true_eq] at h
    exact Or.inl (List.any_eq_true.mpr ⟨mask,List.mem_range.mpr h.1,h.2⟩)
  | move n q p flip =>
    simp only [checkRoute] at h
    split at h
    · simp at h
    · rename_i b hb
      exact Or.inr ⟨b,List.mem_of_getElem? hb,q,p,_,of_decide_eq_true h⟩

theorem endpointRoutes_sound {k m : ℕ} {families : List (Fin m → Endpoints k)}
    {xs : List (Fin m → Endpoints k)} {rs : List (EndpointRoute k m)}
    (h : pairedCheck (checkRoute families) xs rs = true) :
    ∀ a ∈ xs, EndpointClassified families a := by
  intro a ha
  obtain ⟨r,_,hr⟩ := pairedCheck_sound h ha
  exact checkRoute_sound hr

theorem residual_covered_of_endpoints {k : ℕ}
    {families : List (Fin (k+1) → Endpoints k)} {keys : List (List ℕ)}
    (hclass : ∀ a ∈ coreEndpoints k, EndpointClassified families a)
    (hfamily : ∀ a ∈ families, ∀ c ∈ survivorBlock a, Covered keys c) :
    ∀ c ∈ residualCoreCover k, Covered keys c := by
  intro c hc
  obtain ⟨ha,hcut,hb⟩ := residual_mem_survivorBlock hc
  rcases hclass _ ha with h | ⟨b,hb',q,p,flip,hm⟩
  · simp [hcut] at h
  · exact hm.covered keys (hfamily b hb') hb

end MostafaLeaf
