/- GID: D5/S3/Geometry/AngularReadouts/ProjectiveRayTerminal
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ProjectiveRayTerminal
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A positive diagonal terminal characterizes exactly the rational projective direction of the encoded word, with a unique primitive integer representative. -/
import D5.S3.Geometry.AngularReadouts.CanonicalRayTerminal

namespace D5.S3.Geometry.AngularReadouts.ProjectiveRayTerminal
open BlueprintRayAddress CanonicalRayTerminal
set_option autoImplicit false

def content (p : Ray) := p.1.gcd (p.2.1.gcd p.2.2)
def primitive (p : Ray) : Ray := (p.1/content p,p.2.1/content p,p.2.2/content p)
def sameDirection (p q : Ray) : Prop := ∃ a b : ℕ, 0<a ∧ 0<b ∧ scale a p=scale b q

theorem content_scale (k : ℕ) (p : Ray) : content (scale k p)=k*content p := by
  simp [content,scale,Nat.gcd_mul_left]

theorem primitive_scale (k : ℕ) (hk : 0<k) (p : Ray) : primitive (scale k p)=primitive p := by
  simp only [primitive,content_scale]
  simp [scale,Nat.mul_div_mul_left _ _ hk]

theorem recover (p : Ray) : scale (content p) (primitive p)=p := by
  have x : content p ∣ p.1 := Nat.gcd_dvd_left ..
  have yz : content p ∣ p.2.1.gcd p.2.2 := Nat.gcd_dvd_right ..
  have y := dvd_trans yz (Nat.gcd_dvd_left ..)
  have z := dvd_trans yz (Nat.gcd_dvd_right ..)
  exact Prod.ext (Nat.mul_div_cancel' x) (Prod.ext (Nat.mul_div_cancel' y) (Nat.mul_div_cancel' z))

private theorem content_pos (p : Ray) (hp : positive p) : 0<content p :=
  Nat.gcd_pos_of_pos_left _ hp.1

theorem primitive_content (p : Ray) (hp : positive p) : content (primitive p)=1 := by
  have h := congrArg content (recover p)
  rw [content_scale] at h
  exact Nat.eq_of_mul_eq_mul_left (content_pos p hp) (by simpa using h : content p*content (primitive p)=content p*1)

theorem direction_iff (p q : Ray) (hp : positive p) (hq : positive q) :
    sameDirection p q ↔ primitive p=primitive q := by
  constructor
  · rintro ⟨a,b,ha,hb,e⟩
    exact (primitive_scale a ha p).symm.trans ((congrArg primitive e).trans (primitive_scale b hb q))
  · intro e
    refine ⟨content q,content p,content_pos q hq,content_pos p hp,?_⟩
    calc
      scale (content q) p = scale (content q) (scale (content p) (primitive p)) := congrArg _ (recover p).symm
      _ = scale (content p) (scale (content q) (primitive q)) := by simp [scale,e,Nat.mul_left_comm]
      _ = scale (content p) q := congrArg _ (recover q)

/-- Peeling commutes with every positive rescaling, including the rejection
    branches on walls of the cone. -/
theorem peel_scale (p : Ray) (k : ℕ) (hk : 0<k) :
    peel (scale k p)=(peel p).map (fun v => (v.1,scale k v.2)) := by
  obtain ⟨x,y,z⟩ := p
  simp [peel,scale,← Nat.mul_add,Nat.mul_lt_mul_left hk,hk.ne']
  split_ifs <;> simp [Nat.mul_sub,Nat.mul_add]

theorem walk_scale (n : ℕ) (p : Ray) (k : ℕ) (hk : 0<k) :
    walk n (scale k p)=(walk n p).map (fun v => (v.1,scale k v.2)) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    simp only [walk,peel_scale _ _ hk]
    cases e : peel p with
    | none => rfl
    | some v =>
      obtain ⟨d,q⟩ := v
      cases t : walk n q with
      | none => simp [ih q,t]
      | some u => obtain ⟨ds,r⟩ := u; simp [ih q,t]

def balanced (p : Ray) : Prop := 0<p.1 ∧ p.1=p.2.1 ∧ p.2.1=p.2.2
instance (p : Ray) : Decidable (balanced p) := inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def observe (n : ℕ) (p : Ray) : Option Word := do
  let (w,r) ← walk n p
  if balanced r then some w else none

theorem observe_scale (n : ℕ) (p : Ray) (k : ℕ) (hk : 0<k) :
    observe n (scale k p)=observe n p := by
  simp only [observe,walk_scale _ _ _ hk]
  cases walk n p with
  | none => rfl
  | some u =>
    obtain ⟨w,r⟩ := u
    have eq : balanced (scale k r) ↔ balanced r := by
      simp [balanced,scale,hk,hk.ne']
    by_cases h : balanced r
    · simp [h,eq.mpr h]
    · have bad : ¬balanced (scale k r) := fun b => h (eq.mp b)
      simp [h,bad]

private theorem observe_encode (w : Word) : observe w.length (encode w)=some w := by
  have h := terminal_scaled w 1 (by decide)
  have residual : walk w.length (encode w)=some (w,scale (factor w) (1,1,1)) := by simpa [scale] using h
  simp [observe,residual,balanced,scale,factor]

theorem observe_iff (n : ℕ) (p : Ray) (w : Word) :
    observe n p=some w ↔ w.length=n ∧ sameDirection p (encode w) := by
  constructor
  · intro seen
    cases e : walk n p with
    | none => simp [observe,e] at seen
    | some v =>
      obtain ⟨ds,⟨x,y,z⟩⟩ := v
      have hb : balanced (x,y,z) := by
        by_contra off
        simp [observe,e,off] at seen
      have eq : ds=w := by simpa [observe,e,hb] using seen
      obtain rfl := eq
      change 0<x ∧ x=y ∧ y=z at hb
      obtain ⟨hx,rfl,rfl⟩ := hb
      have len : ds.length=n := by
        apply CanonicalRayTerminal.word_length n p ds
        rw [← reader,e]; rfl
      subst n
      have pos : 0<factor ds := Nat.two_pow_pos _
      refine ⟨rfl,factor ds,x,pos,hx,?_⟩
      apply determined ds.length (w:=ds) (r:=scale (x*factor ds) (1,1,1)) _ (terminal_scaled _ _ hx)
      rw [walk_scale _ _ _ pos,e]
      simp [scale,Nat.mul_comm]
  · rintro ⟨rfl,a,b,ha,hb,e⟩
    rw [← observe_scale _ _ a ha,e,observe_scale _ _ b hb,observe_encode]

theorem primitive_positive (p : Ray) (hp : positive p) : positive (primitive p) := by
  have pos := hp
  rw [← recover p] at pos
  simpa [positive,scale,Nat.mul_pos_iff_of_pos_left (content_pos p hp)] using pos

private theorem primitive_fixed (p : Ray) (c : content p=1) : primitive p=p := by simp [primitive,c]

/-- Test the projective condition and count only the primitive integer
    representative. Zero and boundary triples also have a definite result. -/
def primitiveRead (n : ℕ) (p : Ray) : Option Word :=
  if content p=1 then observe n p else none

theorem primitive_iff (n : ℕ) (p : Ray) (w : Word) :
    primitiveRead n p=some w ↔ w.length=n ∧ p=primitive (encode w) := by
  constructor
  · intro ok
    by_cases h : content p=1
    · obtain ⟨len,a,b,ha,hb,e⟩ := (observe_iff ..).mp (by simpa [primitiveRead,h] using ok)
      have eq := congrArg primitive e
      rw [primitive_scale _ ha,primitive_scale _ hb,primitive_fixed p h] at eq
      exact ⟨len,eq⟩
    · simp [primitiveRead,h] at ok
  · rintro ⟨rfl,rfl⟩
    have pos := encode_positive w
    rw [primitiveRead,ite_eq_left (primitive_content _ pos),observe_iff]
    refine ⟨rfl,content (encode w),1,content_pos _ pos,by decide,?_⟩
    rw [recover]; simp [scale]

theorem primitive_bound (w : Word) :
    let cap := 3*2^w.length
    primitive (encode w) ≤ ((cap,cap,cap) : Ray) := by
  let p := encode w
  have h := short_witness w
  change p.1+p.2.1+p.2.2≤3*2^w.length at h
  dsimp [p] at h
  exact ⟨(Nat.div_le_self ..).trans (by dsimp; omega),(Nat.div_le_self ..).trans (by dsimp; omega),
    (Nat.div_le_self ..).trans (by dsimp; omega)⟩

/-- A smaller box keeps exactly the words whose unique primitive address fits. -/
theorem primitive_box_bounded {R : Type*} [AddCommMonoid R] (cap n : ℕ) (weight : Word → R) :
    ∑ p ∈ Finset.Iic ((cap,cap,cap) : Ray), ((primitiveRead n p).map weight).getD 0 =
      ∑ a : Fin n → Fin 4, if primitive (encode (List.ofFn a))≤((cap,cap,cap) : Ray)
        then weight (List.ofFn a) else 0 := by
  classical
  let box := Finset.Iic ((cap,cap,cap) : Ray)
  let src := fun a : Fin n → Fin 4 => primitive (encode (List.ofFn a))
  let kept := Finset.univ.filter (fun a => src a≤((cap,cap,cap) : Ray))
  have ok (a : Fin n → Fin 4) : primitiveRead n (src a)=some (List.ofFn a) :=
    (primitive_iff ..).mpr ⟨List.length_ofFn,rfl⟩
  have inside : kept.image src ⊆ box := by
    rintro _ h
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_Iic.mpr (Finset.mem_filter.mp ha).2
  have off (p : Ray) (hp : p∈box) (out : p ∉ kept.image src) : primitiveRead n p=none := by
    cases e : primitiveRead n p with
    | none => rfl
    | some w =>
      obtain ⟨len,rfl⟩ := (primitive_iff ..).mp e
      subst n
      have eq : src w.get=primitive (encode w) := by simp [src]
      exact False.elim (out (Finset.mem_image.mpr ⟨w.get,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,eq ▸ Finset.mem_Iic.mp hp⟩,eq⟩))
  have inj : Function.Injective src := by
    intro a b e
    have same := congrArg (primitiveRead n) e
    rw [ok,ok] at same
    exact List.ofFn_injective (Option.some.inj same)
  change ∑ p ∈ box, _ = _
  rw [← Finset.sum_subset inside (fun p hp hn => by simp [off p hp hn]),Finset.sum_image inj.injOn]
  simp only [ok,Option.map_some,Option.getD_some]
  exact Finset.sum_filter ..

theorem primitive_box {R : Type*} [AddCommMonoid R] (n : ℕ) (weight : Word → R) :
    let cap := 3*2^n
    ∑ p ∈ Finset.Iic ((cap,cap,cap) : Ray), ((primitiveRead n p).map weight).getD 0 =
      ∑ a : Fin n → Fin 4, weight (List.ofFn a) := by
  dsimp only
  rw [primitive_box_bounded]
  apply Finset.sum_congr rfl
  intro a _
  exact ite_eq_left (by simpa using primitive_bound (List.ofFn a))

end D5.S3.Geometry.AngularReadouts.ProjectiveRayTerminal
