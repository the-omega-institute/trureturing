/- GID: D5/S3/Geometry/AngularReadouts/CanonicalRayTerminal
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/CanonicalRayTerminal
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Native peeling recognizes the unique canonical integer ray by a terminal diagonal equality, and fixed-length continuations of the same prefix give distinct projective directions. -/
import D5.S3.Geometry.AngularReadouts.BlueprintAxisInformation

namespace D5.S3.Geometry.AngularReadouts.CanonicalRayTerminal
open BlueprintRayAddress
set_option autoImplicit false

/-- Preserve the last local coordinates of the existing native reader. -/
def walk : ℕ → Ray → Option (Word × Ray)
  | 0,p => some ([],p)
  | n+1,p => do
    let (d,q) ← peel p
    let (ds,r) ← walk n q
    return (d::ds,r)

theorem reader (n : ℕ) (p : Ray) : (walk n p).map Prod.fst = read n p := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    simp only [walk,BlueprintRayAddress.read]
    cases hp : peel p with
    | none => rfl
    | some v =>
      obtain ⟨d,q⟩ := v
      cases eq : walk n q with
      | none => simp [eq,← ih q]
      | some t => obtain ⟨w,r⟩ := t; simp [eq,← ih q]

private def stepScale (d : Fin 4) : ℕ := if d=0 then 2 else 1
private theorem step_pos (d : Fin 4) : 0<stepScale d := by unfold stepScale; split <;> decide

private theorem back (p q : Ray) (d : Fin 4) (h : peel p=some (d,q)) :
    lift d q=scale (stepScale d) p := by
  obtain ⟨x,y,z⟩ := p
  simp only [peel] at h
  split_ifs at h
  all_goals cases h
  all_goals simp [lift,scale,stepScale,mass,Prod.ext_iff]
  all_goals omega

private theorem scale_injective (k : ℕ) (hk : 0<k) : Function.Injective (scale k) := by
  rintro ⟨x,y,z⟩ ⟨u,v,w⟩ h
  simpa [scale,Prod.ext_iff,Nat.ne_of_gt hk] using h

theorem determined (n : ℕ) {p q : Ray} {w : Word} {r : Ray}
    (hp : walk n p=some (w,r)) (hq : walk n q=some (w,r)) : p=q := by
  induction n generalizing p q w r with
  | zero => exact (congrArg Prod.snd (Option.some.inj hp)).trans (congrArg Prod.snd (Option.some.inj hq)).symm
  | succ n ih =>
    simp only [walk] at hp hq
    cases ep : peel p with
    | none => simp [ep] at hp
    | some u =>
      obtain ⟨d,v⟩ := u
      cases eq : peel q with
      | none => simp [eq] at hq
      | some u =>
        obtain ⟨e,s⟩ := u
        cases ev : walk n v with
        | none => simp [ep,ev] at hp
        | some u =>
          obtain ⟨a,b⟩ := u
          simp [ep,ev] at hp
          rcases hp with ⟨rfl,rfl⟩
          cases es : walk n s with
          | none => simp [eq,es] at hq
          | some u =>
            obtain ⟨a',b'⟩ := u
            simp [eq,es] at hq
            rcases hq with ⟨⟨rfl,rfl⟩,rfl⟩
            obtain rfl := ih ev es
            exact scale_injective _ (step_pos _) ((back _ _ _ ep).symm.trans (back _ _ _ eq))

def factor (w : Word) := 2^(w.count 0)

theorem terminal_scaled (w : Word) (k : ℕ) (hk : 0<k) :
    walk w.length (scale k (encode w)) = some (w,scale (k*factor w) (1,1,1)) := by
  induction w generalizing k with
  | nil => simp [walk,encode,factor]
  | cons d w ih =>
    have e := encode_positive w
    have pos : positive (scale k (encode w)) :=
      ⟨Nat.mul_pos hk e.1,Nat.mul_pos hk e.2.1,Nat.mul_pos hk e.2.2⟩
    have join : scale (stepScale d) (scale k (encode w))=scale (stepScale d*k) (encode w) := by
      simp [scale,Nat.mul_assoc]
    rw [List.length_cons,encode,← lift_scale,walk,peel_lift _ _ pos]
    have continuation := ih _ (Nat.mul_pos (step_pos d) hk)
    rw [← join] at continuation
    dsimp only [stepScale] at continuation
    simp only [continuation,Bind.bind,Option.bind]
    by_cases zero : d=0 <;> simp [factor,zero,pow_succ,Nat.mul_comm,Nat.mul_assoc]

/-- The terminal coordinates alone select the canonical scale among all
    integer inputs with this decoded address. -/
theorem terminal_iff (w : Word) (p : Ray) (k : ℕ) (hk : 0<k) :
    walk w.length p=some (w,scale (k*factor w) (1,1,1)) ↔ p=scale k (encode w) :=
  ⟨fun h => determined _ h (terminal_scaled w k hk),fun e => e ▸ terminal_scaled w k hk⟩

def canonicalRead (n : ℕ) (p : Ray) : Option Word := do
  let (w,r) ← walk n p
  if r=scale (factor w) (1,1,1) then some w else none

private theorem word_length (n : ℕ) (p : Ray) (w : Word) (h : read n p=some w) : w.length=n := by
  induction n generalizing p w with
  | zero => cases h; rfl
  | succ n ih =>
    rw [BlueprintRayAddress.read] at h
    cases ep : peel p with
    | none => simp [ep] at h
    | some dq =>
      obtain ⟨d,q⟩ := dq
      cases eq : read n q with
      | none => simp [ep,eq] at h
      | some ds => simp [ep,eq] at h; subst w; simp [ih q ds eq]

theorem canonical_iff (n : ℕ) (p : Ray) (w : Word) :
    canonicalRead n p=some w ↔ w.length=n ∧ p=encode w := by
  constructor
  · intro ok
    cases e : walk n p with
    | none => simp [canonicalRead,e] at ok
    | some u =>
      obtain ⟨v,r⟩ := u
      simp [canonicalRead,e] at ok
      obtain ⟨rfl,rfl⟩ := ok
      have len := word_length n p v (by rw [← reader,e]; rfl)
      refine ⟨len,?_⟩
      simpa [scale] using (terminal_iff v p 1 (by decide)).mp (by simpa [len] using e)
  · rintro ⟨rfl,rfl⟩
    have h := terminal_scaled w 1 (by decide)
    simp [canonicalRead,show walk w.length (encode w)=some (w,scale (factor w) (1,1,1)) by simpa [scale] using h]

/-- Prefix reading tolerates arbitrary positive-scale continuations. -/
theorem prefix_read (w suffix : Word) (k : ℕ) (hk : 0<k) :
    read w.length (scale k (encode (w++suffix))) = some w := by
  induction w generalizing k with
  | nil => rfl
  | cons d w ih =>
    have pos := encode_positive (w++suffix)
    have scaled : positive (scale k (encode (w++suffix))) :=
      ⟨Nat.mul_pos hk pos.1,Nat.mul_pos hk pos.2.1,Nat.mul_pos hk pos.2.2⟩
    simp only [List.cons_append,List.length_cons,encode,BlueprintRayAddress.read,← lift_scale,peel_lift _ _ scaled]
    have h := ih (stepScale d*k) (Nat.mul_pos (step_pos d) hk)
    have compose : scale (stepScale d) (scale k (encode (w++suffix))) =
        scale (stepScale d*k) (encode (w++suffix)) := by simp [scale,Nat.mul_assoc]
    dsimp only [stepScale] at compose h
    simp only [Bind.bind,Option.bind,compose,h]; rfl

/-- Even positive rescaling cannot identify two different depth-k
    continuations of a single prefix. There are 4^k such continuations. -/
theorem distinct_directions {k : ℕ} (w : Word) (a b : Fin k → Fin 4) (u v : ℕ)
    (hu : 0<u) (hv : 0<v)
    (eq : scale u (encode (w++List.ofFn a))=scale v (encode (w++List.ofFn b))) : a=b := by
  have l : read (w.length+k) (scale u (encode (w++List.ofFn a)))=some (w++List.ofFn a) := by
    simpa using read_scaled (w++List.ofFn a) u hu
  have r : read (w.length+k) (scale v (encode (w++List.ofFn b)))=some (w++List.ofFn b) := by
    simpa using read_scaled (w++List.ofFn b) v hv
  rw [eq,r] at l
  exact List.ofFn_injective (List.append_cancel_left (Option.some.inj l.symm))

/-- Every tested integer triple outside the canonical image contributes
    zero. The box may also include arbitrary additional integer triples. -/
theorem sum_coordinates {R : Type*} [AddCommMonoid R] (n : ℕ) (box : Finset Ray)
    (covers : ∀ a : Fin n → Fin 4, encode (List.ofFn a) ∈ box) (weight : Word → R) :
    ∑ p ∈ box, ((canonicalRead n p).map weight).getD 0 =
      ∑ a : Fin n → Fin 4, weight (List.ofFn a) := by
  classical
  let src := fun a : Fin n → Fin 4 => encode (List.ofFn a)
  have ok (a : Fin n → Fin 4) : canonicalRead n (src a)=some (List.ofFn a) :=
    (canonical_iff ..).mpr ⟨List.length_ofFn,rfl⟩
  have inside : Finset.univ.image src ⊆ box := by
    rintro _ mem
    obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp mem
    exact covers a
  have off (p : Ray) (_ : p ∈ box) (out : p ∉ Finset.univ.image src) : canonicalRead n p=none := by
    cases e : canonicalRead n p with
    | none => rfl
    | some w =>
      obtain ⟨len,rfl⟩ := (canonical_iff ..).mp e
      subst n
      exact False.elim (out (Finset.mem_image.mpr ⟨w.get,Finset.mem_univ _,by simp [src]⟩))
  rw [← Finset.sum_subset inside (fun p hp hn => by simp [off p hp hn])]
  have inj : Function.Injective src := by
    intro a b e
    have same := congrArg (canonicalRead n) e
    rw [ok,ok] at same
    exact List.ofFn_injective (Option.some.inj same)
  rw [Finset.sum_image inj.injOn]
  simp [ok]

theorem peel_mass (p q : Ray) (d : Fin 4) (ok : peel p=some (d,q)) : mass q ≤ mass p := by
  obtain ⟨x,y,z⟩ := p
  simp only [peel] at ok
  split_ifs at ok
  all_goals cases ok
  all_goals simp [mass]
  all_goals omega

/-- All residuals, including those of inputs later rejected by the terminal
    test, have at most the original coordinate mass. -/
theorem walk_mass (n : ℕ) (p : Ray) (w : Word) (r : Ray) (ok : walk n p=some (w,r)) :
    mass r ≤ mass p := by
  induction n generalizing p w r with
  | zero => cases ok; rfl
  | succ n ih =>
    cases e : peel p with
    | none => simp [walk,e] at ok
    | some dq =>
      obtain ⟨d,q⟩ := dq
      cases t : walk n q with
      | none => simp [walk,e,t] at ok
      | some v =>
        obtain ⟨v,s⟩ := v
        simp [walk,e,t] at ok
        obtain ⟨rfl,rfl⟩ := ok
        exact (ih _ _ _ t).trans (peel_mass p q d e)

theorem explicit_box {R : Type*} [AddCommMonoid R] (n : ℕ) (weight : Word → R) :
    let cap := 3*2^n
    ∑ p ∈ Finset.Iic ((cap,cap,cap) : Ray), ((canonicalRead n p).map weight).getD 0 =
      ∑ a : Fin n → Fin 4, weight (List.ofFn a) := by
  apply sum_coordinates
  intro a
  have bound := short_witness (List.ofFn a)
  rw [List.length_ofFn] at bound
  change encode (List.ofFn a) ∈ Finset.Iic _
  rw [Finset.mem_Iic]
  let p := encode (List.ofFn a)
  change p.1 ≤ 3*2^n ∧ p.2.1 ≤ 3*2^n ∧ p.2.2 ≤ 3*2^n
  change p.1+p.2.1+p.2.2 ≤ 3*2^n at bound
  exact ⟨by omega,by omega,by omega⟩

end D5.S3.Geometry.AngularReadouts.CanonicalRayTerminal
