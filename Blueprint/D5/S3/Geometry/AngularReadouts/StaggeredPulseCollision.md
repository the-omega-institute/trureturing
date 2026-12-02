# When two unlabeled pulse histories agree

## Abstract

Can two different three-segment pulse histories produce the same two squared readings when the preset labels are erased?

**Theorem 1.1 (Collision at a common middle projection).**

$$C(h,v)=0,\quad tQ(h)=0$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/AngularReadouts/StaggeredPulseCollision.pulse_collision` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Write x for the single-lap phase and v for the common middle projection. The two histories have lap counts proportional to (1,1,3) and (2,1,2). Each gives the pair (m+kv)², (m−kv)². Their coefficients are m₁=cos²(x)cos(3x), k₁=sin(x)sin(3x), m₂=cos(x)cos²(2x), and k₂=sin²(2x). Equality of the unlabeled readings allows either matching of the two entries, including repeated values.

Set c=cos x, h=c², t=vch(h−1), and Q(h)=32h²−32h+7. The difference of pair means is C(h,v)=h(h−1)(8h²−7h+1)+(1−h)²(1−8h)v². The two equations displayed above are jointly necessary and sufficient. The proof holds for every real v and therefore applies to the physical range 0≤v≤1.

In the original preset order the coordinate differences are C+2t and C−2t. In the reverse order they are C−2tQ and C+2tQ. Equality in either order therefore gives C=0 and tQ=0. Conversely these two equations make both reverse-order differences zero.

Eliminating v gives the necessary phase condition h(h−1)(8h²−7h+1)Q(h)=0. At v=0 the difference of means directly yields the first three factors. At nonzero v the second equation forces c, h, h−1, or Q(h) to vanish, and c=0 implies h=0. For a specified middle projection the full two-equation test determines whether a candidate phase gives a collision.

The two preset histories and their trigonometric coefficients come from the book experiment at https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7332300003.

## References

- Truth anchor: `D5/S3/Geometry/AngularReadouts/StaggeredPulseCollision.pulse_collision`
