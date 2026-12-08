/- GID: D5/S3/Geometry/AngularReadouts/BinaryDepthReader
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/BinaryDepthReader
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: At a binary depth the native ray walk is represented exactly by bounded quotient batches, one central suffix count, and the exact residual integer coordinates. -/
import D5.S3.Geometry.AngularReadouts.BinaryRayTrace

namespace D5.S3.Geometry.AngularReadouts.BinaryDepthReader
open BlueprintRayAddress CanonicalRayTerminal QuotientRayWalk BinaryRayTrace
set_option autoImplicit false

structure Observation where
  batches : List Batch
  zeros : ℕ
  ray : Ray
  deriving Repr

def Observation.view (o : Observation) : Word × Ray :=
  (o.batches.flatMap digits ++ List.replicate o.zeros 0,o.ray)

private def prepend (b : Batch) (o : Observation) := {o with batches := b::o.batches}

private def finish (n : ℕ) (p : Ray) : Option Observation :=
  if n=0 ∨ ProjectiveRayTerminal.balanced p then some ⟨[],n,p⟩ else none

private def seek : ℕ → ℕ → Ray → Option Observation
  | 0,n,p => finish n p
  | _+1,0,p => some ⟨[],0,p⟩
  | fuel+1,k+1,p =>
    match BinaryRayTrace.next p with
    | none => finish (k+1) p
    | some (b,r) =>
      if k≤b.2 then some ⟨[(b.1,k)],0,extend (b.2-k) r⟩
      else (seek fuel (k-b.2) r).map (prepend b)

/-- The depth and the trailing fixed-diagonal run are both counts. -/
def readAt (n : ℕ) (p : Ray) := seek (budget p) n p

private theorem inside (p r : Ray) (b : Batch) (k : ℕ) (step : BinaryRayTrace.next p=some (b,r))
    (bound : k≤b.2) : walk (k+1) p=some (b.1::List.replicate k 1,extend (b.2-k) r) := by
  unfold BinaryRayTrace.next at step
  split at step
  · contradiction
  cases e : peel p with
  | none => simp [e] at step
  | some v =>
    obtain ⟨d,q⟩ := v
    by_cases h : d=0
    · subst d
      simp [e] at step
      obtain ⟨rfl,rfl⟩ := step
      obtain rfl : k=0 := by simpa using bound
      simp [walk,e,extend]
    · simp [e,h] at step
      obtain ⟨rfl,rfl⟩ := step
      simp [walk,e,ones_prefix q (peel_positive p q d e) k bound]

private theorem diagonal_walk (k : ℕ) (p : Ray) (h : ProjectiveRayTerminal.balanced p) :
    walk k p=some (List.replicate k 0,p) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [walk,diagonal p h,ih,List.replicate_succ]

private theorem finish_spec (n : ℕ) (p : Ray)
    (h : ProjectiveRayTerminal.balanced p ∨ peel p=none) :
    (finish n p).map Observation.view=walk n p := by
  cases n with
  | zero => rfl
  | succ n =>
    by_cases bal : ProjectiveRayTerminal.balanced p
    · simp [finish,bal,Observation.view,diagonal_walk _ _ bal]
    · simp [finish,bal,walk,h.resolve_left bal]

private theorem join (a n : ℕ) (p q : Ray) (w : Word) (h : walk a p=some (w,q)) :
    walk (a+n) p=(walk n q).map (fun t => (w++t.1,t.2)) := by
  induction a generalizing p w with
  | zero => cases h; simp
  | succ a ih =>
    rw [walk] at h
    cases e : peel p with
    | none => simp [e] at h
    | some v =>
      obtain ⟨d,s⟩ := v
      cases f : walk a s with
      | none => simp [e,f] at h
      | some v =>
        obtain ⟨ds,r⟩ := v
        simp [e,f] at h
        obtain ⟨rfl,rfl⟩ := h
        rw [Nat.succ_add,walk,e]
        have eq := ih s ds f
        cases g : walk n r <;> simp [eq,g]

private theorem stop_cases (p : Ray) (h : BinaryRayTrace.next p=none) :
    ProjectiveRayTerminal.balanced p ∨ peel p=none := by
  by_cases pos : positive p
  · exact (stopped p pos).mp h
  · right
    obtain ⟨x,y,z⟩ := p
    change ¬(0<x ∧ 0<y ∧ 0<z) at pos
    simp [peel,show x=0 ∨ y=0 ∨ z=0 by omega]

private theorem seek_spec (fuel limit n : ℕ) (p : Ray)
    (cap : mass p≤limit) (enough : rank limit.size p≤fuel) :
    (seek fuel n p).map Observation.view=walk n p := by
  induction fuel generalizing p n with
  | zero =>
    apply finish_spec
    apply stop_cases
    cases e : BinaryRayTrace.next p with
    | none => rfl
    | some v => have := (next_spec limit p v.2 v.1 cap e).2.2.2; omega
  | succ fuel ih =>
    cases n with
    | zero => rfl
    | succ k =>
      cases e : BinaryRayTrace.next p with
      | none => simpa only [seek,e] using finish_spec (k+1) p (stop_cases p e)
      | some v =>
        obtain ⟨b,r⟩ := v
        by_cases h : k≤b.2
        · simpa [seek,e,h,Observation.view,digits] using (inside p r b k e h).symm
        · obtain ⟨w,_,massLe,rankLt⟩ := next_spec limit p r b cap e
          have eq := join (digits b).length (k-b.2) p r (digits b) w
          have count : (digits b).length+(k-b.2)=k+1 := by simp [digits]; omega
          rw [count] at eq
          have tail := ih (k-b.2) r (massLe.trans cap) (by omega)
          rw [eq,← tail]
          simp only [seek,e,ite_eq_right h]
          cases seek fuel (k-b.2) r <;> simp [prepend,Observation.view,List.append_assoc]

theorem exact_read (n : ℕ) (p : Ray) :
    (readAt n p).map Observation.view=walk n p :=
  seek_spec _ (mass p) _ _ (le_refl _) (rank_le_budget _)

def primitiveAt (n : ℕ) (p : Ray) : Option Observation := do
  if ProjectiveRayTerminal.content p≠1 then none else
    let o ← readAt n p
    if ProjectiveRayTerminal.balanced o.ray then some o else none

theorem primitive_exact (n : ℕ) (p : Ray) :
    (primitiveAt n p).map (fun o => o.view.1)=ProjectiveRayTerminal.primitiveRead n p := by
  unfold primitiveAt ProjectiveRayTerminal.primitiveRead ProjectiveRayTerminal.observe
  rw [← exact_read]
  by_cases unit : ProjectiveRayTerminal.content p=1
  · cases e : readAt n p with
    | none => simp [unit]
    | some o =>
      by_cases bal : ProjectiveRayTerminal.balanced o.ray <;> simp [unit,Observation.view,bal]
  · simp [unit]

theorem batch_bound (n : ℕ) (p : Ray) (o : Observation) (h : readAt n p=some o) :
    o.batches.length≤budget p := by
  suffices ∀ fuel k r (v : Observation), seek fuel k r=some v → v.batches.length≤fuel from this _ _ _ o h
  intro fuel
  induction fuel with
  | zero =>
    intro k r v h
    simp only [seek,finish] at h
    split at h <;> cases h
    rfl
  | succ fuel ih =>
    intro k r v h
    cases k with
    | zero => cases h; simp
    | succ k =>
      simp only [seek] at h
      split at h
      · unfold finish at h
        split at h <;> cases h
        simp
      · split at h
        · cases h; simp
        · obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp h
          exact Nat.succ_le_succ (ih _ _ v hv)

end D5.S3.Geometry.AngularReadouts.BinaryDepthReader
