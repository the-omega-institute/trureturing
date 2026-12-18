import Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc.TwoDisc
import Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc.OneDisc
import Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc.Mechanism
import Reg.D5.S3.Quantum.AURICOmega.Subdivision.MirrorConjugateDisc.FixedPoint

/-! Source-realized audits of the mirror conjugate disc module. Each registration reads one quantity
that a hypothesis or the conclusion constrains: the image `σ t₀` of the start under the embedding,
the two-disc union as a function of the radius `r`, the norm of a point of that union, the bound
that a rational start must exceed, the multiplier `ρ * exp (-φ * I)` of the explicit two-disc
condition, the fixed point `2 / (1 - τ)` of the identity for the iterates of `h`, the real start
`q` as it enters the mirror-line orbit, the reading `mirrorStep lam`
itself, the one-disc union as a function of `τ`, the real conjugate `-a`, the real part of the
conjugate `σ lam`, and the norm of `τ` in the explicit one-disc condition. -/
