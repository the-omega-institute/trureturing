using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega;

internal sealed class FiniteGroupContrastBoundaryDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Which rational signed contrasts attain the boundary on a finite group?",
        H("The rational contrast boundary on finite groups"),
        Blocks(
            Describe.Lean(DescribeId.Create("finite-group-contrast-realizable"),
                DeclarationHandle.Create("D5/S3/Quantum/AURICOmega/FiniteGroupContrastBoundary.Realizable"),
                H("Realizability on a finite group"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A pair (t,d) is realizable if a finite group admits a positive "
                    + "semidefinite, bi-invariant kernel with unit diagonal and rational nonnegative "
                    + "entries that separates points and attains zero, with t = K(1,g) and "
                    + "d = K(1,h) − K(g,h) for some g and h."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("finite-group-contrast-boundary"),
                DeclarationHandle.Create(
                    "D5/S3/Quantum/AURICOmega/FiniteGroupContrastBoundary.finite_group_contrast_boundary_iff"),
                H("The five attainable signed boundary pairs"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Fix rational numbers t and d. A finite group admits a symmetric "
                        + "real positive semidefinite kernel K with rational nonnegative entries, "
                        + "unit diagonal, and invariance under simultaneous left and right translation, "
                        + "such that K(1,g) = t and K(1,h) − K(g,h) = d for some g and h. Require "
                        + "K(a,b) < 1 for distinct a and b and require K to attain zero. This "
                        + "realizability together with d² = 1 − t is equivalent to membership in "
                        + "the five pairs (0,−1), (0,1), (3/4,−1/2), (3/4,1/2), and (1,0). "
                        + "The compared points may coincide. For arbitrary reference point x, "
                        + "left translation by its inverse gives g and h from y and z.")),
                    Paragraph(Text("The same five pairs exhaust the boundary when K has arbitrary "
                        + "real nonnegative entries, unit diagonal, both translation invariances "
                        + "and positive semidefiniteness. Here d is rational, and t may start "
                        + "as a real number: the equality t = 1 − d² forces it to be rational. "
                        + "For necessity, entrywise nonnegativity supplies the reflected sign in "
                        + "the signed boundary theorem. For sufficiency, take the six-cycle "
                        + "witnesses given below and retain their real nonnegative Gram kernels.")),
                    Paragraph(Text("Put w = h⁻¹g. Reflection swaps the mixed readings and reverses "
                        + "the sign of d while preserving the reflected overlap K(h,w). "
                        + "For normalized Gram vectors vₐ, the squared norm of "
                        + "(v₁ − v_g) − d(v_h − v_w) on the boundary equals −2d² K(h,w). "
                        + "For d ≠ 0, nonnegativity of this single overlap forces it and the "
                        + "squared norm to vanish. Right translation extends the resulting "
                        + "identity to the whole row span. The finite-group necessity theorem "
                        + "allows real kernel entries and requires rational d. The realization "
                        + "class above supplies the reflected sign from entrywise nonnegativity.")),
                    Paragraph(Text("In this realization class, d = 0 and d = ±1 give t = 1 and "
                        + "t = 0, respectively, directly from the boundary equation. For the "
                        + "remaining cases, unit Gram vectors give t ≥ −1 and |d| ≤ √2. "
                        + "Reflect if needed to take 0 < d < 2 with d ≠ 1. In this range "
                        + "the h-translation V has no eigenvalue d, so the row identity makes "
                        + "the g-translation U act by a scalar on each V-eigenspace. Finite "
                        + "order gives roots of unity u and v on a component where u ≠ 1. "
                        + "Writing d = p/q in lowest terms yields q(1 − u) = p(v − u/v). "
                        + "Coprimality makes (v − u/v)/q a nonzero algebraic integer. At a "
                        + "conjugate of modulus at least one, the two differences of roots of "
                        + "unity bound p and q by two. The given range leaves d = 1/2.")),
                    Paragraph(Text("The reflected sign is essential. On the six-cycle the signed "
                        + "kernel K(a,b) = f(b − a) with f = (25,16,1,−8,1,16)/25 is "
                        + "normalized, bi-invariant and positive semidefinite. Its Gram form "
                        + "is the sum of the constant, cosine and parity kernels with weights "
                        + "17/50, 32/50 and 1/50, where the cosine kernel has entries "
                        + "cos(π(b − a)/3) and the parity kernel has entries (−1)^(b − a). "
                        + "The pair (g,h) = (1,5) gives (t,d) = (16/25,3/5) on the boundary "
                        + "with reflected overlap −8/25.")),
                    Paragraph(Text("One kernel on the cyclic group of order six realizes all five "
                        + "pairs. It depends on b − a through the values (4,3,1,0,1,3)/4 "
                        + "and is (1 + Re χ(b − a))/2 for the unit-modulus character χ "
                        + "of angle π/3. The constant, real and imaginary coordinates of the "
                        + "character give three rank-one Gram terms, each with weight 1/2. "
                        + "With origin 0, the pairs (g,h) = (3,3), (3,0), (1,2), (1,5), "
                        + "and (0,3) realize (0,−1), (0,1), (3/4,−1/2), (3/4,1/2), "
                        + "and (1,0), respectively. Separation and nonnegativity force h = g "
                        + "at d = −1 and h = 1 at d = 1. At t = 1, separation forces g = 1."))),
                DescribeRole.Theorem)),
        []));
}
