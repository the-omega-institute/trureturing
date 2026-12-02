# The separation permitted by two different pulse means

## Abstract

When each candidate pulse history can start at its own unknown phase, how far apart can a weighted average keep their readings?

**Theorem 1.1 (When a normalized clock window attains maximal uniform separation).**

$$\begin{aligned}&\sum_{i} w_{i}=1,\quad F(p)=\sum_{i}w_{i}f_{113}(p+d_{i}),\\&G(p)=\sum_{i}w_{i}f_{212}(p+d_{i}),\\&\exists u,v,\quad F(u)=\frac{5}{16},\quad G(v)=\frac{3}{8},\\&(\forall u,v, \lvert G(v)-F(u)\rvert\geq\frac{1}{16})\Leftrightarrow\\&\quad \forall p,\quad (F(p),G(p))=(\frac{5}{16},\frac{3}{8})\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/AngularReadouts/ClockWindowPulseMeans.window_separation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At one phase (x,y), each of the two histories gives the two squared readings (m±k cos y)². Their arithmetic mean is m²+k²cos²y, giving the respective functions f₁₁₃ and f₂₁₂ in the display. For counts proportional to (1,1,3) use m=cos²x cos(3x) and k=sin x sin(3x). For (2,1,2) use m=cos x cos²(2x) and k=sin²(2x). A finite window with real weights of total mass one combines these means into the respective response functions F and G. Each offset may be any pair of phase shifts, which includes clock offsets n(α,τ) and nonnegative physical weights.

There exist independent starting phases u,v with absolute difference |G(v)−F(u)|=1/16. The selected phases satisfy F(u)=5/16 and G(v)=3/8. If every pair of starts has absolute difference at least 1/16, then F is identically 5/16 and G is identically 3/8. Conversely these two constant responses give difference exactly 1/16 at every pair of starts. Thus any such clock window has worst-case separation at most 1/16.

Average over the 16 translates formed by all subset sums of (π/2,0), (π/4,0), (π/8,0) and (0,π/2). The final shift replaces the cos²y factor by its average 1/2. In x the surviving nonconstant harmonics have angular frequencies 2, 4, 6, 8 and 10. Each changes sign under one of the first three shifts. This leaves the constants 5/16 and 3/8. Linearity and translation invariance of the calculation preserve them in every normalized window. The finite averaging identity holds at every starting phase, so integration with uniform phase measure gives the same torus means.

Each continuous response takes its own mean somewhere. If all independent starts are separated by at least 1/16, continuity preserves the ordering of the two responses throughout the connected phase space. Evaluating against a start where the other response attains its mean bounds F above by 5/16 and G below by 3/8. The finite average includes the starting phase with positive weight. A strict inequality there would make the corresponding average strict, which proves constancy.

The book gives a specific clock progression and an exact certificate for its window length at https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7332768342.

## References

- Truth anchor: `D5/S3/Geometry/AngularReadouts/ClockWindowPulseMeans.window_separation`
