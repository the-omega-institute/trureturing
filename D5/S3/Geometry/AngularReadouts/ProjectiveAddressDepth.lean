/- GID: D5/S3/Geometry/AngularReadouts/ProjectiveAddressDepth
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/ProjectiveAddressDepth
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Projective addresses of arbitrary finite depth collide exactly by trailing central digits, and one terminal corner restores injectivity for all lengths. -/
import D5.S3.Geometry.AngularReadouts.ProjectiveRayTerminal

namespace D5.S3.Geometry.AngularReadouts.ProjectiveAddressDepth
open BlueprintRayAddress ProjectiveRayTerminal
set_option autoImplicit false

theorem central_suffix (w : Word) (k : ℕ) :
    encode (w++List.replicate k 0)=scale (2^k) (encode w) := by
  induction w with
  | nil =>
    simp only [List.nil_append,encode]
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ,encode,ih,pow_succ]
      simp [lift,scale,Nat.mul_two]
  | cons d w ih =>
    rw [List.cons_append,encode,ih,lift_scale]; rfl

private theorem same_depth (u v : Word) (len : u.length=v.length)
    (same : primitive (encode u)=primitive (encode v)) : u=v := by
  have obs (w : Word) : primitiveRead w.length (primitive (encode w))=some w :=
    (primitive_iff ..).mpr ⟨rfl,rfl⟩
  have h := obs u
  rw [len,same,obs] at h
  exact (Option.some.inj h).symm

theorem ordered_depth (u v : Word) (le : u.length≤v.length) :
    sameDirection (encode u) (encode v) ↔ v=u++List.replicate (v.length-u.length) 0 := by
  rw [direction_iff _ _ (encode_positive _) (encode_positive _)]
  let z := v.length-u.length
  have rep : primitive (encode (u++List.replicate z 0))=primitive (encode u) := by
    rw [central_suffix,primitive_scale _ (Nat.two_pow_pos _)]
  constructor
  · intro eq
    exact same_depth _ _ (by simp; omega) (eq.symm.trans rep.symm)
  · intro eq
    exact rep.symm.trans (congrArg (fun w => primitive (encode w)) eq.symm)

theorem collisions (u v : Word) : sameDirection (encode u) (encode v) ↔
    (∃ k, v=u++List.replicate k 0) ∨ (∃ k, u=v++List.replicate k 0) := by
  constructor
  · intro h
    rcases le_total u.length v.length with le|le
    · exact Or.inl ⟨_,(ordered_depth u v le).mp h⟩
    · obtain ⟨a,b,ha,hb,eq⟩ := h
      exact Or.inr ⟨_,(ordered_depth v u le).mp ⟨b,a,hb,ha,eq.symm⟩⟩
  · rintro (⟨k,rfl⟩ | ⟨k,rfl⟩)
    all_goals rw [direction_iff _ _ (encode_positive _) (encode_positive _),central_suffix,
      primitive_scale _ (Nat.two_pow_pos _)]

/-- A single noncentral terminal digit preserves internal and trailing payload
    zeros, including the empty payload. -/
def mark (w : Word) := w++[1]
def representative (w : Word) := primitive (encode (mark w))

theorem mark_injective : Function.Injective representative := by
  intro u v h
  have dir := (direction_iff _ _ (encode_positive (mark u)) (encode_positive (mark v))).mpr h
  have trim (x y : Word) (k : ℕ) (eq : mark x=mark y++List.replicate k 0) : x=y := by
    cases k with
    | zero => simpa [mark] using eq
    | succ k =>
      rw [List.replicate_succ',← List.append_assoc] at eq
      have last := congrArg (fun l : Word => l.getLast?) eq
      have left (xs : Word) (i : Fin 4) : (xs++[i]).getLast?=some i := by simp
      rw [mark,left,left] at last
      contradiction
  rcases (collisions ..).mp dir with ⟨k,eq⟩|⟨k,eq⟩
  · exact (trim _ _ _ eq).symm
  · exact trim _ _ _ eq

private def scan : Word → Option Word
  | [] => none
  | d::ds => if d=0 then scan ds else if d=1 then some ds.reverse else none

private theorem scan_padded (u : Word) (k : ℕ) :
    scan (List.replicate k 0 ++ (1::u.reverse))=some u := by
  induction k with
  | zero => simp [scan]
  | succ k ih => simpa [List.replicate_succ,scan] using ih

private theorem scan_only (ds u : Word) (ok : scan ds=some u) :
    ∃ k, ds=List.replicate k 0 ++ (1::u.reverse) := by
  induction ds with
  | nil => contradiction
  | cons d ds ih =>
    by_cases z : d=0
    · obtain rfl := z
      obtain ⟨k,eq⟩ := ih (by simpa [scan] using ok)
      exact ⟨k+1,by rw [eq,List.replicate_succ,List.cons_append]⟩
    · by_cases c : d=1
      · obtain rfl := c
        obtain rfl : ds.reverse=u := by simpa [scan] using ok
        exact ⟨0,by simp⟩
      · simp [scan,z,c] at ok

/-- A fixed upper bound suffices for all payload lengths up to the bound.
    The last noncentral digit of the padded observation carries the marker. -/
def boundedRead (limit : ℕ) (p : Ray) := do
  let ds ← primitiveRead (limit+1) p
  scan ds.reverse

theorem bounded_iff (limit : ℕ) (p : Ray) (u : Word) :
    boundedRead limit p=some u ↔ u.length≤limit ∧ p=representative u := by
  constructor
  · intro ok
    cases e : primitiveRead (limit+1) p with
    | none => simp [boundedRead,e] at ok
    | some ds =>
      obtain ⟨k,eq⟩ := scan_only ds.reverse u (by simpa [boundedRead,e] using ok)
      have dsEq : ds=mark u++List.replicate k 0 := by
        simpa [mark,List.append_assoc] using congrArg List.reverse eq
      obtain ⟨len,scalar⟩ := (primitive_iff ..).mp e
      rw [dsEq] at len scalar
      simp only [mark,List.length_append,List.length_singleton,List.length_replicate] at len
      exact ⟨by omega,by simpa [representative,central_suffix,primitive_scale _ (Nat.two_pow_pos _)] using scalar⟩
  · rintro ⟨bound,rfl⟩
    let k := limit-u.length
    let ds := mark u++List.replicate k 0
    have len : ds.length=limit+1 := by simp [ds,k,mark]; omega
    have eq : representative u=primitive (encode ds) := by
      simp [representative,ds,central_suffix,primitive_scale _ (Nat.two_pow_pos _)]
    rw [boundedRead,(primitive_iff ..).mpr ⟨len,eq⟩]
    simpa [ds,mark,List.append_assoc] using scan_padded u k

/-- Repeating one corner produces an explicitly long payload at logarithmic
    coordinate length. A depth bound is part of the complexity accounting. -/
theorem unary_coordinates (k : ℕ) : representative (List.replicate k 1)=(2*k+3,1,1) := by
  have rep (m : ℕ) : encode (List.replicate m 1)=(2*m+1,1,1) := by
    induction m with
    | zero => rfl
    | succ m ih => rw [List.replicate_succ,encode,ih]; simp [lift,mass]; omega
  rw [representative,mark,← List.replicate_succ',rep]
  simp [primitive,content]; omega

/-- One finite domain contains words of different lengths; a word is a
    single witness even when the evaluation depth exceeds its marked length. -/
def wordsUpTo (limit : ℕ) : Finset Word :=
  (Finset.range (limit+1)).biUnion (fun k => Finset.univ.image (@List.ofFn (Fin 4) k))

theorem mem_words (limit : ℕ) (w : Word) : w ∈ wordsUpTo limit ↔ w.length≤limit := by
  simp only [wordsUpTo,Finset.mem_biUnion,Finset.mem_image,Finset.mem_range,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨k,bound,a,rfl⟩; simpa using Nat.le_of_lt_succ bound
  · intro bound
    exact ⟨w.length,Nat.lt_succ_of_le bound,w.get,List.ofFn_get w⟩

theorem weighted_box {R : Type*} [AddCommMonoid R] (limit : ℕ) (weight : Word → R) :
    let cap := 3*2^(limit+1)
    ∑ p ∈ Finset.Iic ((cap,cap,cap) : Ray), ((boundedRead limit p).map weight).getD 0 =
      ∑ w ∈ wordsUpTo limit, weight w := by
  classical
  let cap := 3*2^(limit+1)
  let box := Finset.Iic ((cap,cap,cap) : Ray)
  let words := wordsUpTo limit
  have inside : words.image representative ⊆ box := by
    rintro _ mem
    obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp mem
    have le := (mem_words limit w).mp hw
    have powBound : 2^(mark w).length ≤ (2:ℕ)^(limit+1) := by
      apply Nat.pow_le_pow_right (by decide); simpa [mark] using le
    let p := encode (mark w)
    have h : p.1+p.2.1+p.2.2 ≤ cap :=
      (BlueprintRayAddress.short_witness (mark w)).trans (Nat.mul_le_mul_left 3 powBound)
    change representative w ∈ Finset.Iic _
    rw [Finset.mem_Iic]
    change p.1/content p ≤ cap ∧ p.2.1/content p ≤ cap ∧ p.2.2/content p ≤ cap
    exact ⟨(Nat.div_le_self ..).trans (by omega),(Nat.div_le_self ..).trans (by omega),
      (Nat.div_le_self ..).trans (by omega)⟩
  have off (p : Ray) (out : p ∉ words.image representative) : boundedRead limit p=none := by
    cases e : boundedRead limit p with
    | none => rfl
    | some w =>
      obtain ⟨le,rfl⟩ := (bounded_iff ..).mp e
      exact False.elim (out (Finset.mem_image.mpr ⟨w,(mem_words ..).mpr le,rfl⟩))
  change ∑ p ∈ box, _ = _
  rw [← Finset.sum_subset inside (fun p _ hn => by simp [off p hn]),Finset.sum_image mark_injective.injOn]
  apply Finset.sum_congr rfl
  intro w hw
  rw [(bounded_iff ..).mpr ⟨(mem_words ..).mp hw,rfl⟩]
  rfl

end D5.S3.Geometry.AngularReadouts.ProjectiveAddressDepth
