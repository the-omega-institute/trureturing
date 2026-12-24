/- GID: D5/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/Spectrum
   generality: I
   mirror-B: D5/B/S3/Quantum/AURICOmega/Klein64OctantFixedFrames/Spectrum
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two weighted retention sectors have exactly twelve rational half-retention fixed pairs. -/

import Mathlib.Tactic

/-!
# Algebraic classification of half-retention sector pairs
-/

namespace D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.Spectrum

/-- On one uncoupled four-slot orbit, the two half-retention spectral sectors
have exactly the zero, flat, and constant-direction-dominant solutions. -/
private theorem diagonal_orbit {u v scale : ℝ}
    (uLaw : ((5*u+3*v)/8)^2 = scale*u)
    (vLaw : ((u+7*v)/8)^2 = scale*v) :
    (u = 0 ∧ v = 0) ∨ (u = scale ∧ v = scale) ∨
      (u = 9*scale/4 ∧ v = scale/4) := by
  by_cases same : u = v
  · subst v
    have factors : u * (u - scale) = 0 := by nlinarith only [uLaw]
    rcases mul_eq_zero.mp factors with zero | flat
    · exact Or.inl ⟨zero, zero⟩
    · have eq := sub_eq_zero.mp flat
      exact Or.inr (Or.inl ⟨eq, eq⟩)
  · have weight : (u-v) * ((3*u+5*v)/8 - scale) = 0 := by
      linear_combination uLaw - vLaw
    have scale_eq : (3*u+5*v)/8 = scale :=
      sub_eq_zero.mp ((mul_eq_zero.mp weight).resolve_left (sub_ne_zero.mpr same))
    have ratio : (u-v) * (u-9*v) = 0 := by
      linear_combination 64*uLaw - 64*u*scale_eq
    have u_eq : u = 9*v :=
      sub_eq_zero.mp ((mul_eq_zero.mp ratio).resolve_left (sub_ne_zero.mpr same))
    exact Or.inr (Or.inr ⟨by linarith only [scale_eq,u_eq], by linarith only [scale_eq,u_eq]⟩)

/-- A nonzero coupling at a fixed point requires equal starting occupations. -/
private theorem coupling_implies_equal_occupation {u0 u1 d0 d1 x scale : ℝ} (positive : 0 < scale)
    (coupled : x ≠ 0)
    (first : ((u0+d0)/2)^2 + (x/2)^2 = scale*u0)
    (second : ((u1+d1)/2)^2 + (x/2)^2 = scale*u1)
    (off : ((u0+d0)/2 + (u1+d1)/2) * (x/2) = scale*x) : d0 = d1 := by
  have prod : x * (((u0+d0)/2 + (u1+d1)/2)/2 - scale) = 0 := by
    linear_combination off
  have sum : ((u0+d0)/2 + (u1+d1)/2)/2 = scale :=
    sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_left coupled)
  have balance : scale * (d0-d1) = 0 := by
    linear_combination first - second - ((u0+d0)-(u1+d1))*sum
  exact sub_eq_zero.mp ((mul_eq_zero.mp balance).resolve_left positive.ne')

/-- Distinct scalar eigenvalues of one common diagonal branch have product
one sixty-fourth and rational values when their multiplicities are prescribed. -/
private theorem equal_occupation_spectrum {h l k scale : ℝ}
    (high : 1/8 < h) (different : h ≠ l) (kpos : 0 < k)
    (hiLaw : (h/2+1/16)^2 = scale*h)
    (loLaw : (l/2+1/16)^2 = scale*l)
    (mass : k*h + (8-k)*l = 1) :
    k < 4 ∧ h = (8-k)/(8*k) ∧ l = k/(8*(8-k)) := by
  have prod : (h-l) * (h*l-1/64) = 0 := by
    linear_combination 4*l*hiLaw - 4*h*loLaw
  have hl : h*l = 1/64 :=
    sub_eq_zero.mp ((mul_eq_zero.mp prod).resolve_left (sub_ne_zero.mpr different))
  have factor : (h-1/8) * (k*h-(8-k)/8) = 0 := by
    linear_combination h*mass - (8-k)*hl
  have kh : k*h = (8-k)/8 :=
    sub_eq_zero.mp ((mul_eq_zero.mp factor).resolve_left (sub_ne_zero.mpr (ne_of_gt high)))
  have rank : k < 4 := by nlinarith [mul_pos kpos (sub_pos.mpr high)]
  have one := (eq_div_iff (by positivity : 8*k ≠ 0)).2 (by nlinarith only [kh] : h*(8*k)=8-k)
  have two : l * (8*(8-k)) = k := by
    have e : (8-k)*l = 8*k*(h*l) := by linear_combination -8*l*kh
    rw [hl] at e
    nlinarith only [e]
  exact ⟨rank,one,(eq_div_iff (by linarith : 8*(8-k) ≠ 0)).2 two⟩

/-- A two-dimensional symmetric projection written by its two diagonal entries
and the common off-diagonal entry. -/
def ProjectionEntries (a b x : ℝ) : Prop :=
  a*a+x*x=a ∧ b*b+x*x=b ∧ (a+b)*x=x

private theorem zero_or_one {x : ℝ} (idempotent : x*x=x) : x=0 ∨ x=1 := by
  have factor : x*(x-1)=0 := by linear_combination idempotent
  exact (mul_eq_zero.mp factor).imp id sub_eq_zero.mp

private theorem projection_trace_cases {a b x : ℝ} (p : ProjectionEntries a b x) :
    (a=0 ∧ b=0 ∧ x=0) ∨ a+b=1 ∨ (a=1 ∧ b=1 ∧ x=0) := by
  rcases p with ⟨ha,hb,hx⟩
  by_cases x0 : x=0
  · subst x
    obtain (rfl | rfl) := zero_or_one (by simpa using ha)
    all_goals
      obtain (rfl | rfl) := zero_or_one (by simpa using hb)
      all_goals norm_num
  · have factor : (a+b-1)*x=0 := by linear_combination hx
    exact Or.inr (Or.inl (sub_eq_zero.mp ((mul_eq_zero.mp factor).resolve_right x0)))

private theorem balanced_rank_one {a b x : ℝ} (p : ProjectionEntries a b x)
    (trace : a+b=1) (balanced : a=b) :
    a=1/2 ∧ b=1/2 ∧ (x=1/2 ∨ x= -1/2) := by
  have a_half : a=1/2 := by linarith
  have b_half : b=1/2 := by linarith
  have xSq := p.1
  rw [a_half] at xSq
  have factor : (x-1/2)*(x+1/2)=0 := by linear_combination xSq
  exact ⟨a_half,b_half,(mul_eq_zero.mp factor).imp sub_eq_zero.mp (fun eq => by linarith only [eq])⟩

/-- The equal-occupation high eigenspace is one of the five authored
projection pairs. The tuple lists the two diagonal and one off-diagonal entry. -/
private theorem invariant_projection_pairs {a b x c d y : ℝ}
    (m : ProjectionEntries a b x) (n : ProjectionEntries c d y)
    (equal : a+3*c=b+3*d) (positive : 0 < (a+b)+3*(c+d))
    (lowRank : (a+b)+3*(c+d)<4) :
    ((a,b,x),(c,d,y)) = ((1/2,1/2,1/2),(0,0,0)) ∨
    ((a,b,x),(c,d,y)) = ((1/2,1/2,-1/2),(0,0,0)) ∨
    ((a,b,x),(c,d,y)) = ((1,1,0),(0,0,0)) ∨
    ((a,b,x),(c,d,y)) = ((0,0,0),(1/2,1/2,1/2)) ∨
    ((a,b,x),(c,d,y)) = ((0,0,0),(1/2,1/2,-1/2)) := by
  rcases projection_trace_cases m with ⟨rfl,rfl,rfl⟩ | mt | ⟨rfl,rfl,rfl⟩ <;>
    rcases projection_trace_cases n with ⟨rfl,rfl,rfl⟩ | nt | ⟨rfl,rfl,rfl⟩
  all_goals try linarith
  · obtain ⟨rfl,rfl,rfl | rfl⟩ := balanced_rank_one n nt (by linarith)
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
  · obtain ⟨rfl,rfl,rfl | rfl⟩ := balanced_rank_one m mt (by linarith)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))

/-- The quadratic matrix equation in the three symmetric sector entries. -/
def quadraticEntries (a b x sum product : ℝ) : Prop :=
  a*a+x*x=sum*a-product ∧ b*b+x*x=sum*b-product ∧ (a+b)*x=sum*x

/-- Subtracting the lower root and rescaling the spectral gap gives a
symmetric idempotent. -/
private theorem projection_of_quadratic {a b x hi lo : ℝ} (different : hi ≠ lo)
    (law : quadraticEntries a b x (hi+lo) (hi*lo)) :
    ProjectionEntries ((a-lo)/(hi-lo)) ((b-lo)/(hi-lo)) (x/(hi-lo)) := by
  have denom := sub_ne_zero.mpr different
  rcases law with ⟨first,second,off⟩
  unfold ProjectionEntries
  constructor
  · field_simp [denom]
    linear_combination first
  constructor
  · field_simp [denom]
    linear_combination second
  · field_simp [denom]
    linear_combination off

/-- A symmetric quadratic identity has a positive root discriminant if the
matrix has unequal diagonal entries or a nonzero off-diagonal entry. -/
private theorem positive_discriminant_of_nonscalar {a b x sum product : ℝ}
    (law : quadraticEntries a b x sum product) (nonScalar : a ≠ b ∨ x ≠ 0) :
    0 < sum^2-4*product := by
  rcases law with ⟨first,second,off⟩
  have trace : a+b=sum := by
    rcases nonScalar with ab | x0
    · have h : (a-b)*(a+b-sum)=0 := by linear_combination first-second
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr ab))
    · have h : (a+b-sum)*x=0 := by linear_combination off
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_right x0)
  have eq : sum^2-4*product=(a-b)^2+4*x^2 := by
    linear_combination -4*first - (sum+a+b-4*a)*trace
  rw [eq]
  rcases nonScalar with h | h
  · nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr h), sq_nonneg x]
  · nlinarith [sq_pos_of_ne_zero h, sq_nonneg (a-b)]

/-- Two different scalar solutions to the common quadratic force a positive
root discriminant, including the case of two scalar sectors. -/
private theorem positive_discriminant_of_distinct_scalars {a b sum product : ℝ} (different : a ≠ b)
    (first : a*a = sum*a-product) (second : b*b=sum*b-product) : 0 < sum^2-4*product := by
  apply positive_discriminant_of_nonscalar (a := a) (b := b) (x := 0) _ (Or.inl different)
  exact ⟨by simpa using first,by simpa using second,by simp⟩

private theorem projection_trace_range {a b x : ℝ} (p : ProjectionEntries a b x) :
    0 ≤ a+b ∧ a+b ≤ 2 := by
  rcases projection_trace_cases p with ⟨rfl,rfl,rfl⟩ | tr | ⟨rfl,rfl,rfl⟩ <;> norm_num [*]

private theorem projection_trace_zero {a b x : ℝ} (p : ProjectionEntries a b x) (tr : a+b=0) :
    a=0 ∧ b=0 ∧ x=0 := by
  rcases projection_trace_cases p with k | k | ⟨rfl,rfl,rfl⟩
  · exact k
  · linarith
  · norm_num at tr

private theorem projection_trace_two {a b x : ℝ} (p : ProjectionEntries a b x) (tr : a+b=2) :
    a=1 ∧ b=1 ∧ x=0 := by
  rcases projection_trace_cases p with ⟨rfl,rfl,rfl⟩ | k | k
  · norm_num at tr
  · linarith
  · exact k

private theorem real_roots {s p : ℝ} (positive : 0 < s^2-4*p) :
    ∃ hi lo : ℝ, lo < hi ∧ hi+lo=s ∧ hi*lo=p := by
  let delta := Real.sqrt (s^2-4*p)
  have pos : 0 < delta := Real.sqrt_pos.2 positive
  have square : delta^2 = s^2-4*p := Real.sq_sqrt positive.le
  refine ⟨(s+delta)/2,(s-delta)/2,by linarith,by ring,?_⟩
  nlinarith only [square]

/-- Any nonuniform equal-occupation solution has one of the five high
projection pairs, with the two exact spectral values determined by its rank. -/
private theorem equal_occupation_classification {a b x c d y s : ℝ}
    (m : quadraticEntries a b x s (1/64)) (n : quadraticEntries c d y s (1/64))
    (trace : (a+b)+3*(c+d)=1) (balanced : a+3*c=b+3*d) :
    ((a,b,x),(c,d,y)) = ((1/8,1/8,0),(1/8,1/8,0)) ∨
    ∃ hi lo k : ℝ, lo < hi ∧ 0 < k ∧ k < 4 ∧
      hi=(8-k)/(8*k) ∧ lo=k/(8*(8-k)) ∧
      let M := ((a-lo)/(hi-lo),(b-lo)/(hi-lo),x/(hi-lo))
      let N := ((c-lo)/(hi-lo),(d-lo)/(hi-lo),y/(hi-lo))
      k = M.1+M.2.1+3*(N.1+N.2.1) ∧
      ((M,N) = ((1/2,1/2,1/2),(0,0,0)) ∨ (M,N) = ((1/2,1/2,-1/2),(0,0,0)) ∨
       (M,N) = ((1,1,0),(0,0,0)) ∨ (M,N) = ((0,0,0),(1/2,1/2,1/2)) ∨
       (M,N) = ((0,0,0),(1/2,1/2,-1/2))) := by
  by_cases uniform : ((a,b,x),(c,d,y)) = ((1/8,1/8,0),(1/8,1/8,0))
  · exact Or.inl uniform
  have discr : 0 < s^2-4*(1/64) := by
    by_cases M : a≠b ∨ x≠0
    · exact positive_discriminant_of_nonscalar m M
    by_cases N : c≠d ∨ y≠0
    · exact positive_discriminant_of_nonscalar n N
    push Not at M N
    obtain ⟨rfl,rfl⟩ := M
    obtain ⟨rfl,rfl⟩ := N
    apply positive_discriminant_of_distinct_scalars (a := a) (b := c)
    · intro eq
      subst c
      have h : a=1/8 := by linarith
      exact uniform (by rw [h])
    · simpa using m.1
    · simpa using n.1
  obtain ⟨hi,lo, ordered, rootSum, rootProd⟩ := real_roots discr
  have gap : hi-lo ≠ 0 := sub_ne_zero.mpr (ne_of_gt ordered)
  have M := projection_of_quadratic (ne_of_gt ordered) (show quadraticEntries a b x (hi+lo) (hi*lo) by simpa [rootSum,rootProd] using m)
  have N := projection_of_quadratic (ne_of_gt ordered) (show quadraticEntries c d y (hi+lo) (hi*lo) by simpa [rootSum,rootProd] using n)
  let u := (a-lo)/(hi-lo)+(b-lo)/(hi-lo)
  let v := (c-lo)/(hi-lo)+(d-lo)/(hi-lo)
  let k := u+3*v
  obtain ⟨u0,u2⟩ := projection_trace_range M
  obtain ⟨v0,v2⟩ := projection_trace_range N
  change 0≤u at u0
  change u≤2 at u2
  change 0≤v at v0
  change v≤2 at v2
  have mass : k*hi+(8-k)*lo=1 := by
    change (u+3*v)*hi+(8-(u+3*v))*lo=1
    unfold u v
    field_simp [gap]
    linear_combination (hi-lo)*trace
  have nonzero : 0 < k := by
    by_contra! fail
    have uz : u=0 := by dsimp [k] at fail; linarith
    have vz : v=0 := by dsimp [k] at fail; linarith
    obtain ⟨e1,e2,e3⟩ := projection_trace_zero M uz
    obtain ⟨e4,e5,e6⟩ := projection_trace_zero N vz
    rw [div_eq_zero_iff] at e1 e2 e3 e4 e5 e6
    have aa := sub_eq_zero.mp (e1.resolve_right gap)
    have bb := sub_eq_zero.mp (e2.resolve_right gap)
    have cc := sub_eq_zero.mp (e4.resolve_right gap)
    have dd := sub_eq_zero.mp (e5.resolve_right gap)
    have l : lo=1/8 := by linarith
    exact uniform (by simp [aa,bb,cc,dd,l,e3.resolve_right gap,e6.resolve_right gap])
  have belowEight : k<8 := by
    by_contra! fail
    have uz : u=2 := by dsimp [k] at fail; linarith
    have vz : v=2 := by dsimp [k] at fail; linarith
    obtain ⟨e1,e2,e3⟩ := projection_trace_two M uz
    obtain ⟨e4,e5,e6⟩ := projection_trace_two N vz
    rw [div_eq_iff gap] at e1 e2 e4 e5
    rw [div_eq_zero_iff] at e3 e6
    have aa : a=hi := by linarith only [e1]
    have bb : b=hi := by linarith only [e2]
    have cc : c=hi := by linarith only [e4]
    have dd : d=hi := by linarith only [e5]
    have h : hi=1/8 := by linarith
    exact uniform (by simp [aa,bb,cc,dd,h,e3.resolve_right gap,e6.resolve_right gap])
  have high : 1/8 < hi := by
    nlinarith only [mass, mul_pos (sub_pos.mpr belowEight) (sub_pos.mpr ordered)]
  let q := (s+1/4)/4
  have hiLaw : (hi/2+1/16)^2=q*hi := by
    dsimp [q]
    linear_combination hi/4*rootSum - rootProd/4
  have loLaw : (lo/2+1/16)^2=q*lo := by
    dsimp [q]
    linear_combination lo/4*rootSum - rootProd/4
  obtain ⟨kt,he,le⟩ := equal_occupation_spectrum high (ne_of_gt ordered) nonzero hiLaw loLaw mass
  refine Or.inr ⟨hi,lo,k,ordered,nonzero,kt,he,le,rfl,?_⟩
  refine invariant_projection_pairs M N ?_ nonzero kt
  field_simp [gap]
  linear_combination balanced

abbrev Entries (R : Type) := (R × R × R) × (R × R × R)

def weight {K : Type} [CommSemiring K] (q : Entries K) : K :=
  q.1.1+q.1.2.1+3*(q.2.1+q.2.2.1)

def diagonal0 {K : Type} [Field K] (q : Entries K) : K := (q.1.1+3*q.2.1)/4
def diagonal1 {K : Type} [Field K] (q : Entries K) : K := (q.1.2.1+3*q.2.2.1)/4

def halfAndSquare {K : Type} [Field K] (d0 d1 : K) (e : K × K × K) : K × K × K :=
  let a := (e.1+d0)/2
  let b := (e.2.1+d1)/2
  let u := e.2.2/2
  (a*a+u*u,b*b+u*u,(a+b)*u)

def squareBeat {K : Type} [Field K] (q : Entries K) : Entries K :=
  (halfAndSquare (diagonal0 q) (diagonal1 q) q.1,
    halfAndSquare (diagonal0 q) (diagonal1 q) q.2)

def multiply {K : Type} [CommSemiring K] (c : K) (q : Entries K) : Entries K :=
  ((c*q.1.1,c*q.1.2.1,c*q.1.2.2),(c*q.2.1,c*q.2.2.1,c*q.2.2.2))

def rationalFrames : Fin 12 → Entries ℚ :=
  ![((0,1/4,0),(0,1/4,0)), ((1/4,0,0),(1/4,0,0)),
    ((0,3/4,0),(0,1/12,0)), ((3/4,0,0),(1/12,0,0)),
    ((1/7,9/28,0),(1/7,1/28,0)), ((9/28,1/7,0),(1/28,1/7,0)),
    ((1/8,1/8,0),(1/8,1/8,0)),
    ((25/56,25/56,3/7),(1/56,1/56,0)), ((25/56,25/56,-3/7),(1/56,1/56,0)),
    ((3/8,3/8,0),(1/24,1/24,0)),
    ((3/40,3/40,0),(17/120,17/120,1/15)), ((3/40,3/40,0),(17/120,17/120,-1/15))]

def castSector (e : ℚ × ℚ × ℚ) : ℝ × ℝ × ℝ :=
  (e.1, e.2.1, e.2.2)

def realFrames (i : Fin 12) : Entries ℝ :=
  (castSector (rationalFrames i).1, castSector (rationalFrames i).2)

private theorem equal_occupation_table {a b x c d y s : ℝ}
    (u : quadraticEntries a b x s (1/64)) (v : quadraticEntries c d y s (1/64))
    (trace : (a+b)+3*(c+d)=1) (same : a+3*c=b+3*d) :
    ∃ i, ((a,b,x),(c,d,y)) = realFrames i := by
  rcases equal_occupation_classification u v trace same with uniform | spectrum
  · exact ⟨6, by simpa [realFrames, rationalFrames, castSector] using uniform⟩
  obtain ⟨hi,lo,k,ordered,_,_,high,low,rank,projections⟩ := spectrum
  dsimp only at rank projections
  have gap : hi-lo ≠ 0 := sub_ne_zero.mpr (ne_of_gt ordered)
  have diagonal {z p : ℝ} (h : (z-lo)/(hi-lo)=p) : z = lo+p*(hi-lo) := by
    have := (div_eq_iff gap).mp h
    linarith
  have off {z p : ℝ} (h : z/(hi-lo)=p) : z = p*(hi-lo) :=
    (div_eq_iff gap).mp h
  rcases projections with projections | projections | projections | projections | projections
  all_goals
    simp only [Prod.mk.injEq] at projections
    obtain ⟨⟨ha,hb,hx⟩,⟨hc,hd,hy⟩⟩ := projections
    rw [ha,hb,hc,hd] at rank
    norm_num at rank
    rw [rank] at high low
    rw [diagonal ha, diagonal hb, off hx, diagonal hc, diagonal hd, off hy, high, low]
  · exact ⟨7, by norm_num [realFrames, rationalFrames, castSector]⟩
  · exact ⟨8, by norm_num [realFrames, rationalFrames, castSector]⟩
  · exact ⟨9, by norm_num [realFrames, rationalFrames, castSector]⟩
  · exact ⟨10, by norm_num [realFrames, rationalFrames, castSector]⟩
  · exact ⟨11, by norm_num [realFrames, rationalFrames, castSector]⟩

private theorem unequal_occupation_table {a b c d scale : ℝ}
    (ha : ((5*a+3*c)/8)^2 = scale*a) (hc : ((a+7*c)/8)^2 = scale*c)
    (hb : ((5*b+3*d)/8)^2 = scale*b) (hd : ((b+7*d)/8)^2 = scale*d)
    (trace : (a+b)+3*(c+d)=1) (different : a+3*c ≠ b+3*d) :
    ∃ i, ((a,b,0),(c,d,0)) = realFrames i := by
  obtain (⟨eu,ev⟩ | ⟨eu,ev⟩ | ⟨eu,ev⟩) := diagonal_orbit ha hc <;>
    obtain (⟨fu,fv⟩ | ⟨fu,fv⟩ | ⟨fu,fv⟩) := diagonal_orbit hb hd
  all_goals
    rw [eu,ev,fu,fv] at trace different ⊢
  all_goals try { exfalso; apply different; ring }
  · have norm : scale=1/4 := by linarith
    exact ⟨0, by norm_num [realFrames, rationalFrames, castSector, norm]⟩
  · have norm : scale=1/3 := by linarith
    exact ⟨2, by norm_num [realFrames, rationalFrames, castSector, norm]⟩
  · have norm : scale=1/4 := by linarith
    exact ⟨1, by norm_num [realFrames, rationalFrames, castSector, norm]⟩
  · have norm : scale=1/7 := by linarith
    exact ⟨4, by norm_num [realFrames, rationalFrames, castSector, norm]⟩
  · have norm : scale=1/3 := by linarith
    exact ⟨3, by norm_num [realFrames, rationalFrames, castSector, norm]⟩
  · have norm : scale=1/7 := by linarith
    exact ⟨5, by norm_num [realFrames, rationalFrames, castSector, norm]⟩

private theorem exists_fixed_pair_in_table (q : Entries ℝ) (scale : ℝ)
    (trace : weight q=1)
    (fixed : squareBeat q=multiply scale q) :
    ∃ i, q=realFrames i := by
  obtain ⟨⟨a,b,x⟩,⟨c,d,y⟩⟩ := q
  let d₀ := (a+3*c)/4
  let d₁ := (b+3*d)/4
  change (a+b)+3*(c+d)=1 at trace
  have sq₀ := congrArg (fun q : Entries ℝ => q.1.1) fixed
  have sq₁ := congrArg (fun q : Entries ℝ => q.1.2.1) fixed
  have crossU := congrArg (fun q : Entries ℝ => q.1.2.2) fixed
  have sq₂ := congrArg (fun q : Entries ℝ => q.2.1) fixed
  have sq₃ := congrArg (fun q : Entries ℝ => q.2.2.1) fixed
  have crossV := congrArg (fun q : Entries ℝ => q.2.2.2) fixed
  change ((a+d₀)/2)*((a+d₀)/2)+(x/2)*(x/2)=scale*a at sq₀
  change ((b+d₁)/2)*((b+d₁)/2)+(x/2)*(x/2)=scale*b at sq₁
  change ((a+d₀)/2+(b+d₁)/2)*(x/2)=scale*x at crossU
  change ((c+d₀)/2)*((c+d₀)/2)+(y/2)*(y/2)=scale*c at sq₂
  change ((d+d₁)/2)*((d+d₁)/2)+(y/2)*(y/2)=scale*d at sq₃
  change ((c+d₀)/2+(d+d₁)/2)*(y/2)=scale*y at crossV
  have positive : 0 < scale := by
    let u₀ := (a+d₀)/2
    let u₁ := (b+d₁)/2
    let v₀ := (c+d₀)/2
    let v₁ := (d+d₁)/2
    change u₀*u₀+(x/2)*(x/2)=scale*a at sq₀
    change u₁*u₁+(x/2)*(x/2)=scale*b at sq₁
    change v₀*v₀+(y/2)*(y/2)=scale*c at sq₂
    change v₁*v₁+(y/2)*(y/2)=scale*d at sq₃
    have retainedTrace : u₀+u₁+3*(v₀+v₁)=1 := by
      dsimp [u₀,u₁,v₀,v₁,d₀,d₁]
      linarith only [trace]
    have scaleSquares : u₀^2+u₁^2+3*(v₀^2+v₁^2)+2*(x/2)^2+6*(y/2)^2=scale := by
      linear_combination sq₀+sq₁+3*sq₂+3*sq₃+scale*trace
    by_contra! nonpositive
    have vanish (z : ℝ) (bound : z^2 ≤ 0) : z = 0 := by
      by_contra hn
      exact (not_lt_of_ge bound) (sq_pos_of_ne_zero hn)
    have zu₀ := vanish u₀ (by
      nlinarith only [scaleSquares, nonpositive, sq_nonneg u₁, sq_nonneg v₀,
        sq_nonneg v₁, sq_nonneg (x/2), sq_nonneg (y/2)])
    have zu₁ := vanish u₁ (by
      nlinarith only [scaleSquares, nonpositive, sq_nonneg u₀, sq_nonneg v₀,
        sq_nonneg v₁, sq_nonneg (x/2), sq_nonneg (y/2)])
    have zv₀ := vanish v₀ (by
      nlinarith only [scaleSquares, nonpositive, sq_nonneg u₀, sq_nonneg u₁,
        sq_nonneg v₁, sq_nonneg (x/2), sq_nonneg (y/2)])
    have zv₁ := vanish v₁ (by
      nlinarith only [scaleSquares, nonpositive, sq_nonneg u₀, sq_nonneg u₁,
        sq_nonneg v₀, sq_nonneg (x/2), sq_nonneg (y/2)])
    linarith only [retainedTrace,zu₀,zu₁,zv₀,zv₁]
  by_cases same : a+3*c=b+3*d
  · have eight₀ : d₀=1/8 := by dsimp [d₀]; linarith
    have eight₁ : d₁=1/8 := by dsimp [d₁]; linarith
    rw [eight₀] at sq₀ sq₂
    rw [eight₁] at sq₁ sq₃
    rw [eight₀,eight₁] at crossU crossV
    exact equal_occupation_table (s := 4*scale-1/4)
      ⟨by linear_combination 4*sq₀, by linear_combination 4*sq₁, by linear_combination 4*crossU⟩
      ⟨by linear_combination 4*sq₂, by linear_combination 4*sq₃, by linear_combination 4*crossV⟩
      trace same
  · have different : d₀≠d₁ := by
      intro eq
      apply same
      dsimp [d₀,d₁] at eq
      linarith
    have x₀ : x=0 := by
      by_contra nx
      exact different (coupling_implies_equal_occupation positive nx
        (by simpa only [pow_two] using sq₀) (by simpa only [pow_two] using sq₁) crossU)
    have y₀ : y=0 := by
      by_contra ny
      exact different (coupling_implies_equal_occupation positive ny
        (by simpa only [pow_two] using sq₂) (by simpa only [pow_two] using sq₃) crossV)
    subst x
    subst y
    dsimp [d₀,d₁] at sq₀ sq₁ sq₂ sq₃
    refine unequal_occupation_table (scale := scale) ?_ ?_ ?_ ?_ trace same
    · linear_combination sq₀
    · linear_combination sq₂
    · linear_combination sq₁
    · linear_combination sq₃


private def Valid (q : Entries ℝ) : Prop :=
  (0 ≤ q.1.1 ∧ 0 ≤ q.1.2.1 ∧ 0 ≤ q.1.1*q.1.2.1-q.1.2.2^2) ∧
  (0 ≤ q.2.1 ∧ 0 ≤ q.2.2.1 ∧ 0 ≤ q.2.1*q.2.2.1-q.2.2.2^2) ∧
  weight q = 1 ∧ 0 < weight (squareBeat q) ∧
  squareBeat q = multiply (weight (squareBeat q)) q

private theorem weight_multiply (q : Entries ℝ) (s : ℝ) :
    weight (multiply s q) = s * weight q := by
  simp only [weight, multiply]
  ring

private theorem normalized_fixed (q : Entries ℝ) (s : ℝ)
    (p : 0 ≤ q.1.1 ∧ 0 ≤ q.1.2.1 ∧ 0 ≤ q.1.1*q.1.2.1-q.1.2.2^2)
    (r : 0 ≤ q.2.1 ∧ 0 ≤ q.2.2.1 ∧ 0 ≤ q.2.1*q.2.2.1-q.2.2.2^2)
    (trace : weight q = 1) (scale : 0 < s) (law : squareBeat q = multiply s q) : Valid q := by
  have total : weight (squareBeat q) = s := by
    rw [law, weight_multiply, trace, mul_one]
  exact ⟨p,r,trace,total.symm ▸ scale, total.symm ▸ law⟩

private noncomputable def occupationColumn (s : ℝ) : Option Bool → ℝ × ℝ
  | none => (0,0)
  | some false => (s,s)
  | some true => (9*s/4,s/4)

private theorem diagonal_column_fixed (s : ℝ) (kind : Option Bool) :
    let (u,v) := occupationColumn s kind
    ((5*u+3*v)/8)^2 = s*u ∧ ((u+7*v)/8)^2 = s*v := by
  cases kind with
  | none => simp [occupationColumn]
  | some mode => cases mode <;> simp [occupationColumn] <;> constructor <;> ring

private theorem diagonal_column_nonneg {s : ℝ} (h : 0 ≤ s) (kind : Option Bool) :
    0 ≤ (occupationColumn s kind).1 ∧ 0 ≤ (occupationColumn s kind).2 := by
  cases kind with
  | none => simp [occupationColumn]
  | some mode => cases mode <;> simp [occupationColumn, h]; constructor <;> linarith

private noncomputable def diagonalPair (s : ℝ) (a b : Option Bool) : Entries ℝ :=
  let x := occupationColumn s a
  let y := occupationColumn s b
  ((x.1,y.1,0),(x.2,y.2,0))

/-- Diagonal sector pairs are fixed for any two occupied-column patterns with total mass one. -/
private theorem diagonal_pair_valid (s : ℝ) (a b : Option Bool) (scale : 0 < s)
    (trace : weight (diagonalPair s a b) = 1) : Valid (diagonalPair s a b) := by
  obtain ⟨au,av⟩ := diagonal_column_nonneg scale.le a
  obtain ⟨bu,bv⟩ := diagonal_column_nonneg scale.le b
  obtain ⟨au',av'⟩ := diagonal_column_fixed s a
  obtain ⟨bu',bv'⟩ := diagonal_column_fixed s b
  apply normalized_fixed _ s
  · exact ⟨au,bu,by simpa [diagonalPair] using mul_nonneg au bu⟩
  · exact ⟨av,bv,by simpa [diagonalPair] using mul_nonneg av bv⟩
  · exact trace
  · exact scale
  · change ((5*(occupationColumn s a).1+3*(occupationColumn s a).2)/8)^2 =
        s*(occupationColumn s a).1 at au'
    change ((5*(occupationColumn s b).1+3*(occupationColumn s b).2)/8)^2 =
        s*(occupationColumn s b).1 at bu'
    change (((occupationColumn s a).1+7*(occupationColumn s a).2)/8)^2 =
        s*(occupationColumn s a).2 at av'
    change (((occupationColumn s b).1+7*(occupationColumn s b).2)/8)^2 =
        s*(occupationColumn s b).2 at bv'
    simp only [diagonalPair, squareBeat, multiply, diagonal0, diagonal1, halfAndSquare,
      zero_div, mul_zero, add_zero, Prod.mk.injEq]
    refine ⟨⟨?_,?_,True.intro⟩,⟨?_,?_,True.intro⟩⟩
    · linear_combination au'
    · linear_combination bu'
    · linear_combination av'
    · linear_combination bv'

private noncomputable def symmetricSector (lo hi : ℝ) (mixture : Option Bool) : ℝ × ℝ × ℝ :=
  match mixture with
  | none => (lo,lo,0)
  | some positive => ((hi+lo)/2,(hi+lo)/2, if positive then (hi-lo)/2 else (lo-hi)/2)

private theorem spectral_sector_psd {lo hi : ℝ} (lo_nonneg : 0 ≤ lo) (hi_nonneg : 0 ≤ hi)
    (kind : Option Bool) :
    let e := symmetricSector lo hi kind
    0 ≤ e.1 ∧ 0 ≤ e.2.1 ∧ 0 ≤ e.1*e.2.1-e.2.2^2 := by
  cases kind with
  | none =>
    refine ⟨lo_nonneg,lo_nonneg,?_⟩
    simp only [symmetricSector, zero_pow (by decide : 2 ≠ 0), sub_zero]
    exact mul_nonneg lo_nonneg lo_nonneg
  | some mode =>
    cases mode <;> simp only [symmetricSector, ite_true, Bool.false_eq_true, ite_false] <;>
      constructor <;> first | linarith | constructor <;>
      first | linarith | nlinarith only [mul_nonneg hi_nonneg lo_nonneg]

private theorem spectral_sector_fixed {lo hi : ℝ} (relation : hi*lo = 1/64) (kind : Option Bool) :
    let e := symmetricSector lo hi kind
    let s := (hi+lo+1/4)/4
    halfAndSquare (1/8) (1/8) e = (s*e.1,s*e.2.1,s*e.2.2) := by
  cases kind with
  | none =>
    simp only [symmetricSector, halfAndSquare, zero_div, mul_zero, add_zero, Prod.mk.injEq, and_true]
    constructor <;> linear_combination -relation/4
  | some mode =>
    cases mode <;> simp only [symmetricSector, ite_true, Bool.false_eq_true, ite_false,
      halfAndSquare, Prod.mk.injEq] <;> refine ⟨?_,?_,?_⟩ <;>
      first | (linear_combination -relation/4) | ring

private noncomputable def symmetricPair (lo hi : ℝ) (a b : Option Bool) : Entries ℝ :=
  (symmetricSector lo hi a, symmetricSector lo hi b)

/-- Equal occupation is preserved by the quadratic action on each pair of sector eigenvalues. -/
private theorem symmetric_pair_valid {lo hi : ℝ} (lo_nonneg : 0 ≤ lo) (hi_nonneg : 0 ≤ hi)
    (relation : hi*lo = 1/64) (a b : Option Bool) (trace : weight (symmetricPair lo hi a b) = 1) :
    Valid (symmetricPair lo hi a b) := by
  apply normalized_fixed _ ((hi+lo+1/4)/4)
  · exact spectral_sector_psd lo_nonneg hi_nonneg a
  · exact spectral_sector_psd lo_nonneg hi_nonneg b
  · exact trace
  · linarith
  · have d0 : diagonal0 (symmetricPair lo hi a b) = 1/8 := by
      cases a <;> cases b <;> simp [symmetricPair, symmetricSector, diagonal0, weight] at trace ⊢ <;> linarith
    have d1 : diagonal1 (symmetricPair lo hi a b) = 1/8 := by
      cases a <;> cases b <;> simp [symmetricPair, symmetricSector, diagonal1, weight] at trace ⊢ <;> linarith
    unfold squareBeat
    rw [d0,d1]
    exact Prod.ext (spectral_sector_fixed relation a) (spectral_sector_fixed relation b)


private theorem table_valid_via_families (i : Fin 12) : Valid (realFrames i) := by
  fin_cases i
  · have valid := diagonal_pair_valid (1/4) (none) (some false) (by norm_num)
      (by norm_num [weight,diagonalPair,occupationColumn])
    convert valid using 1
    norm_num [realFrames,rationalFrames,castSector,diagonalPair,occupationColumn]
  · have valid := diagonal_pair_valid (1/4) (some false) (none) (by norm_num)
      (by norm_num [weight,diagonalPair,occupationColumn])
    convert valid using 1
    norm_num [realFrames,rationalFrames,castSector,diagonalPair,occupationColumn]
  · have valid := diagonal_pair_valid (1/3) (none) (some true) (by norm_num)
      (by norm_num [weight,diagonalPair,occupationColumn])
    convert valid using 1
    norm_num [realFrames,rationalFrames,castSector,diagonalPair,occupationColumn]
  · have valid := diagonal_pair_valid (1/3) (some true) (none) (by norm_num)
      (by norm_num [weight,diagonalPair,occupationColumn])
    convert valid using 1
    norm_num [realFrames,rationalFrames,castSector,diagonalPair,occupationColumn]
  · have valid := diagonal_pair_valid (1/7) (some false) (some true) (by norm_num)
      (by norm_num [weight,diagonalPair,occupationColumn])
    convert valid using 1
    norm_num [realFrames,rationalFrames,castSector,diagonalPair,occupationColumn]
  · have valid := diagonal_pair_valid (1/7) (some true) (some false) (by norm_num)
      (by norm_num [weight,diagonalPair,occupationColumn])
    convert valid using 1
    norm_num [realFrames,rationalFrames,castSector,diagonalPair,occupationColumn]
  · have valid := diagonal_pair_valid (1/8) (some false) (some false) (by norm_num)
      (by norm_num [weight,diagonalPair,occupationColumn])
    convert valid using 1
    norm_num [realFrames,rationalFrames,castSector,diagonalPair,occupationColumn]
  · have valid := symmetric_pair_valid (lo := 1/56) (hi := 7/8) (by norm_num) (by norm_num)
      (by norm_num) (some true) (none) (by norm_num [weight,symmetricPair,symmetricSector])
    convert valid using 1
    norm_num [realFrames,rationalFrames,castSector,symmetricPair,symmetricSector]
  · have valid := symmetric_pair_valid (lo := 1/56) (hi := 7/8) (by norm_num) (by norm_num)
      (by norm_num) (some false) (none) (by norm_num [weight,symmetricPair,symmetricSector])
    convert valid using 1
    norm_num [realFrames,rationalFrames,castSector,symmetricPair,symmetricSector]
  · have valid := diagonal_pair_valid (1/6) (some true) (some true) (by norm_num)
      (by norm_num [weight,diagonalPair,occupationColumn])
    convert valid using 1
    norm_num [realFrames,rationalFrames,castSector,diagonalPair,occupationColumn]
  · have valid := symmetric_pair_valid (lo := 3/40) (hi := 5/24) (by norm_num) (by norm_num)
      (by norm_num) (none) (some true) (by norm_num [weight,symmetricPair,symmetricSector])
    convert valid using 1
    norm_num [realFrames,rationalFrames,castSector,symmetricPair,symmetricSector]
  · have valid := symmetric_pair_valid (lo := 3/40) (hi := 5/24) (by norm_num) (by norm_num)
      (by norm_num) (none) (some false) (by norm_num [weight,symmetricPair,symmetricSector])
    convert valid using 1
    norm_num [realFrames,rationalFrames,castSector,symmetricPair,symmetricSector]


private inductive FrameFamily where
  | diagonal (first second : Option Bool)
  | coupled (orthogonal positive : Bool)

private noncomputable def columnFamily (a c : ℝ) : Option Bool :=
  if a = 0 then none else if a = c then some false else some true

/-- The signs of the off-diagonal entries and the diagonal occupations determine the family. -/
private noncomputable def frameFamily (q : Entries ℝ) : FrameFamily :=
  if 0 < q.1.2.2 then .coupled false true
  else if q.1.2.2 < 0 then .coupled false false
  else if 0 < q.2.2.2 then .coupled true true
  else if q.2.2.2 < 0 then .coupled true false
  else .diagonal (columnFamily q.1.1 q.2.1) (columnFamily q.1.2.1 q.2.2.1)

private theorem diagonal_column_family {s : ℝ} (hs : 0 < s) (kind : Option Bool) :
    columnFamily (occupationColumn s kind).1 (occupationColumn s kind).2 = kind := by
  cases kind with
  | none => simp [columnFamily, occupationColumn]
  | some mode =>
    cases mode with
    | false => simp [columnFamily, occupationColumn, ne_of_gt hs]
    | true =>
      have nonzero : 9*s/4 ≠ 0 := ne_of_gt (by linarith only [hs])
      have distinct : 9*s/4 ≠ s/4 := by linarith only [hs]
      simp [columnFamily, occupationColumn, nonzero, distinct]

private theorem diagonal_family {s : ℝ} (hs : 0 < s) (a b : Option Bool) :
    frameFamily (diagonalPair s a b) = .diagonal a b := by
  simp only [frameFamily, diagonalPair, lt_self_iff_false, ite_false,
    diagonal_column_family hs]

private theorem constant_sector_family {lo hi : ℝ} (gap : lo < hi) (positive : Bool) :
    frameFamily (symmetricPair lo hi (some positive) none) = .coupled false positive := by
  cases positive with
  | false =>
    have hneg : (lo-hi)/2 < 0 := by linarith
    simp [symmetricPair, symmetricSector, frameFamily, hneg, not_lt_of_gt hneg]
  | true =>
    have hpos : 0 < (hi-lo)/2 := by linarith
    simp [symmetricPair, symmetricSector, frameFamily, hpos]

private theorem orthogonal_sector_family {lo hi : ℝ} (gap : lo < hi) (positive : Bool) :
    frameFamily (symmetricPair lo hi none (some positive)) = .coupled true positive := by
  cases positive with
  | false =>
    have hneg : (lo-hi)/2 < 0 := by linarith
    simp [symmetricPair, symmetricSector, frameFamily, hneg, not_lt_of_gt hneg]
  | true =>
    have hpos : 0 < (hi-lo)/2 := by linarith
    simp [symmetricPair, symmetricSector, frameFamily, hpos]

private def familyOfLabel (i : Fin 12) : FrameFamily :=
  ![.diagonal none (some false), .diagonal (some false) none,
    .diagonal none (some true), .diagonal (some true) none,
    .diagonal (some false) (some true), .diagonal (some true) (some false),
    .diagonal (some false) (some false), .coupled false true, .coupled false false,
    .diagonal (some true) (some true), .coupled true true, .coupled true false] i

private def labelOfFamily : FrameFamily → Fin 12
  | .diagonal none (some false) => 0
  | .diagonal (some false) none => 1
  | .diagonal none (some true) => 2
  | .diagonal (some true) none => 3
  | .diagonal (some false) (some true) => 4
  | .diagonal (some true) (some false) => 5
  | .diagonal (some false) (some false) => 6
  | .coupled false true => 7
  | .coupled false false => 8
  | .diagonal (some true) (some true) => 9
  | .coupled true true => 10
  | .coupled true false => 11
  | .diagonal none none => 0

private theorem table_family (i : Fin 12) : frameFamily (realFrames i) = familyOfLabel i := by
  fin_cases i
  · have form := diagonal_family (s := 1/4) (by norm_num) (none) (some false)
    convert form using 1
    all_goals first | rfl | norm_num [realFrames, rationalFrames, castSector, diagonalPair, occupationColumn]
  · have form := diagonal_family (s := 1/4) (by norm_num) (some false) (none)
    convert form using 1
    all_goals first | rfl | norm_num [realFrames, rationalFrames, castSector, diagonalPair, occupationColumn]
  · have form := diagonal_family (s := 1/3) (by norm_num) (none) (some true)
    convert form using 1
    all_goals first | rfl | norm_num [realFrames, rationalFrames, castSector, diagonalPair, occupationColumn]
  · have form := diagonal_family (s := 1/3) (by norm_num) (some true) (none)
    convert form using 1
    all_goals first | rfl | norm_num [realFrames, rationalFrames, castSector, diagonalPair, occupationColumn]
  · have form := diagonal_family (s := 1/7) (by norm_num) (some false) (some true)
    convert form using 1
    all_goals first | rfl | norm_num [realFrames, rationalFrames, castSector, diagonalPair, occupationColumn]
  · have form := diagonal_family (s := 1/7) (by norm_num) (some true) (some false)
    convert form using 1
    all_goals first | rfl | norm_num [realFrames, rationalFrames, castSector, diagonalPair, occupationColumn]
  · have form := diagonal_family (s := 1/8) (by norm_num) (some false) (some false)
    convert form using 1
    all_goals first | rfl | norm_num [realFrames, rationalFrames, castSector, diagonalPair, occupationColumn]
  · have form := constant_sector_family (lo := 1/56) (hi := 7/8) (by norm_num) true
    convert form using 1
    all_goals first | rfl | norm_num [realFrames, rationalFrames, castSector, symmetricPair, symmetricSector]
  · have form := constant_sector_family (lo := 1/56) (hi := 7/8) (by norm_num) false
    convert form using 1
    all_goals first | rfl | norm_num [realFrames, rationalFrames, castSector, symmetricPair, symmetricSector]
  · have form := diagonal_family (s := 1/6) (by norm_num) (some true) (some true)
    convert form using 1
    all_goals first | rfl | norm_num [realFrames, rationalFrames, castSector, diagonalPair, occupationColumn]
  · have form := orthogonal_sector_family (lo := 3/40) (hi := 5/24) (by norm_num) true
    convert form using 1
    all_goals first | rfl | norm_num [realFrames, rationalFrames, castSector, symmetricPair, symmetricSector]
  · have form := orthogonal_sector_family (lo := 3/40) (hi := 5/24) (by norm_num) false
    convert form using 1
    all_goals first | rfl | norm_num [realFrames, rationalFrames, castSector, symmetricPair, symmetricSector]

/-- The symbolic sector families distinguish every labeled fixed pair. -/
theorem realFrames_injective : Function.Injective realFrames := by
  refine Function.LeftInverse.injective (g := labelOfFamily ∘ frameFamily) ?_
  intro i
  change labelOfFamily (frameFamily (realFrames i)) = i
  rw [table_family]
  fin_cases i <;> rfl

/-- The symbolic families yield positive semidefinite fixed pairs with unit mass. -/
theorem realFrames_valid (i : Fin 12) :
    let q := realFrames i
    (0≤q.1.1 ∧ 0≤q.1.2.1 ∧ 0≤q.1.1*q.1.2.1-q.1.2.2^2) ∧
    (0≤q.2.1 ∧ 0≤q.2.2.1 ∧ 0≤q.2.1*q.2.2.1-q.2.2.2^2) ∧
    weight q=1 ∧ 0<weight (squareBeat q) ∧
      squareBeat q=multiply (weight (squareBeat q)) q :=
  table_valid_via_families i

/-- The weighted trace-one fixed pairs are exactly the uniquely labeled table entries. -/
theorem fixed_pair_in_table (q : Entries ℝ) :
    (weight q = 1 ∧ ∃ scale, squareBeat q = multiply scale q) ↔ ∃! i, q = realFrames i := by
  constructor
  · rintro ⟨trace, scale, fixed⟩
    obtain ⟨i, hi⟩ := exists_fixed_pair_in_table q scale trace fixed
    exact ⟨i, hi, fun j hj => realFrames_injective (hj.symm.trans hi)⟩
  · rintro ⟨i, rfl, _⟩
    obtain ⟨_, _, trace, _, fixed⟩ := realFrames_valid i
    exact ⟨trace, _, fixed⟩

end D5.S3.Quantum.AURICOmega.Klein64OctantFixedFrames.Spectrum
