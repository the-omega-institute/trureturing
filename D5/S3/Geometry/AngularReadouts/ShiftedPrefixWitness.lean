/- GID: D5/S3/Geometry/AngularReadouts/ShiftedPrefixWitness
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ShiftedPrefixWitness
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exactly nine normalized pointwise ternary maps preserve every allowed residue difference; their repeated-slot witnesses yield a single finite cover obstruction. -/
import D5.S3.Geometry.AngularReadouts.DiagonalGateBarrier

namespace D5.S3.Geometry.AngularReadouts.ShiftedPrefixWitness
open BlueprintRayAddress IntervalSlotReader IntervalTape IntervalRayColoring PrimitiveGateReduction
open FreeSlotPolynomial SlotCompletion BoundedSlotPermanent TernaryBoxPermanent SlotBoxIncidence
open SaturatedSlotMultiplicity SaturatedWindowObstruction RunCoefficientWitness TernaryWindowWitness MvPolynomial
set_option autoImplicit false
variable {v : ℕ}
attribute [local irreducible] kept records gatesFor

abbrev Phase := Fin 3 × Fin 3

def shifted (t : Phase) (u : Fin 9) : Fin 3 :=
  color u + (match (u-1).val%3 with | 0 => 0 | 1 => t.1 | _ => t.2)

def preserves (f : Fin 9 → Fin 3) : Prop :=
  f 1=0 ∧ ∀ u v k, 1+v-u=obs k → 1+obs (f v)-obs (f u)=obs k

theorem phases (t : Phase) : preserves (shifted t) := by
  have valid : ∀ h : Phase, (shifted h 1=0 ∧ ∀ (u v : Fin 9) (k : Fin 3),
      1+v-u=obs k → 1+obs (shifted h v)-obs (shifted h u)=obs k) := by decide
  exact valid t

/-- A compatible map is determined by its values at sentinels 2 and 3. -/
theorem exhaustive (f : Fin 9 → Fin 3) : preserves f ↔ f=shifted (f 2,f 3) := by
  refine ⟨fun h => ?_,fun eq => eq ▸ phases _⟩
  funext u
  let rep : Fin 9 := ⟨1+(u-1).val%3,by omega⟩
  have same : 1+u-rep=obs (color u) := by
    have table : ∀ v : Fin 9, 1+v-(⟨1+(v-1).val%3,by omega⟩ : Fin 9)=obs (color v) := by decide
    exact table u
  have reconstruct : ∀ (a b k : Fin 3), 1+obs b-obs a=obs k → b=k+a := by decide
  have output := reconstruct _ _ _ (h.2 rep u _ same)
  rw [output]
  unfold shifted
  apply congrArg (color u + ·)
  have known := h.1
  fin_cases u <;> first | exact known | rfl

theorem shifted_injective : Function.Injective shifted := by
  intro s t eq
  have recover : ∀ r : Phase, (shifted r 2,shifted r 3)=r := by decide
  exact (recover s).symm.trans ((congrArg (fun f : Fin 9 → Fin 3 => (f 2,f 3)) eq).trans (recover t))

def profile (t : Phase) (gs : List Gate) (j : Fin 6) := shifted t (prefixValue gs j.succ.val)

theorem passes (t : Phase) (a : Fin 6 → Gate) (ws : List Window) (h : tests (List.ofFn a) ws) :
    tests (List.ofFn (gatesFor (profile t (List.ofFn a)))) ws :=
  covers_map _ (phases t).1 (phases t).2 a ws h

def upper (t : Phase) (gs : List Gate) := cost 0 (List.ofFn (gatesFor (profile t gs)))

/-- A successful projection needs 120 distinct words passing this test for
    the specified native slot. The cap itself has been existentially relaxed. -/
def candidate (gs : List Gate) : Prop :=
  rare∈labels gs ∧ (labels gs).Nodup ∧ cost 0 gs≤274 ∧ ∀ t : Phase, cost 0 gs<upper t gs

theorem required_cover (pool : Finset (List Gate))
    (cover : ∀ a : WordIndex 5, candidate (gatesOf a) → gatesOf a∈pool)
    (cap N : ℕ) (c : Fin 3) (ws : List Window) (row : Slot → Entry v)
    (e : Fin v → Cell 6 →₀ ℕ) (q : Fin v → ℚ)
    (eq : aeval (fun j => monomial (e j) (q j)) (BoxCoefficientTickets.polynomial cap (3*(N+1)) c ws row)=
      Statement.perm ℚ 6) : 120≤pool.card := by
  have limit := DiagonalGateBarrier.cap_lt_275 cap N c ws row e q eq
  have depth := (cap_bound cap N c ws row e q eq).1
  obtain rfl : N=5 := by omega
  obtain ⟨_,_,clean⟩ := matching_records cap c ws row e q eq
  apply le_trans _ (Finset.card_image_le (s:=pool) (f:=address c))
  apply required_pool cap c ws row e q eq rare
  intro a ha hit
  apply Finset.mem_image.mpr
  refine ⟨gatesOf a,cover a ?_,rfl⟩
  have keptSpec := (kept_iff (cap:=cap) (N:=5) (c:=c) (ws:=ws) (a:=a)).mp (by with_reducible exact ha)
  have uniform (gs : List Gate) : cost c gs=cost 0 gs := GateOffsetRotation.max_eq gs c
  have lo : cost c (gatesOf a)≤cap := max_le_iff.mpr ⟨keptSpec.2.1,max_le_iff.mpr keptSpec.2.2⟩
  rw [uniform] at lo
  refine ⟨hit,clean _ (by with_reducible exact ha),lo.trans (Nat.le_of_lt_succ limit),fun t => ?_⟩
  let orig : Fin 6 → Gate := Fin.cons (α:=fun _ => Gate) a.1 a.2
  have gs : List.ofFn orig=gatesOf a := by simp [orig,gatesOf,List.ofFn_succ]
  have ok := passes t orig ws (gs ▸ keptSpec.1)
  rw [gs] at ok
  have out := certificate_outside cap c ws row e q eq (profile t (gatesOf a)) ok
  rw [uniform] at out
  exact lo.trans_lt out

def first : List Gate := [63,51,0,3,9,15]
def second : List Gate := [48,60,9,12,15,63]

/-- These two records survive the nine tests at exactly these cap intervals. -/
theorem examples (B : ℕ) :
    ((cost 0 first≤B ∧ ∀ t, B<upper t first) ↔ 66≤B ∧ B<78) ∧
    ((cost 0 second≤B ∧ ∀ t, B<upper t second) ↔ 103≤B ∧ B<114) := by
  have low₁ : cost 0 first=66 := by decide +kernel
  have low₂ : cost 0 second=103 := by decide +kernel
  have u₁ : (∀ t, 78≤upper t first) ∧ (∃ t, upper t first=78) := by decide +kernel
  have u₂ : (∀ t, 114≤upper t second) ∧ (∃ t, upper t second=114) := by decide +kernel
  obtain ⟨a,ha⟩ := u₁.2
  obtain ⟨b,hb⟩ := u₂.2
  simp only [low₁,low₂]
  exact ⟨and_congr_right fun _ => ⟨fun h => ha ▸ h a,fun h t => h.trans_le (u₁.1 t)⟩,
    and_congr_right fun _ => ⟨fun h => hb ▸ h b,fun h t => h.trans_le (u₂.1 t)⟩⟩

theorem examples_viable : candidate first ∧ candidate second := by
  have a := ((examples 66).1.mpr (by decide)).2
  have b := ((examples 103).2.mpr (by decide)).2
  exact ⟨⟨by decide,by decide,by decide,by simpa only [show cost 0 first=66 by decide] using a⟩,
    ⟨by decide,by decide,by decide,by simpa only [show cost 0 second=103 by decide] using b⟩⟩

theorem impossible_of_two (cover : ∀ a : WordIndex 5, candidate (gatesOf a) →
    gatesOf a=first ∨ gatesOf a=second)
    (cap N : ℕ) (c : Fin 3) (ws : List Window) (row : Slot → Entry v)
    (e : Fin v → Cell 6 →₀ ℕ) (q : Fin v → ℚ) :
    aeval (fun j => monomial (e j) (q j)) (BoxCoefficientTickets.polynomial cap (3*(N+1)) c ws row)≠
      Statement.perm ℚ 6 := by
  intro eq
  let pool : Finset (List Gate) := {first,second}
  have low := required_cover pool (fun a ha => by simpa [pool] using cover a ha) cap N c ws row e q eq
  have small : pool.card=2 := by decide
  omega

end D5.S3.Geometry.AngularReadouts.ShiftedPrefixWitness
