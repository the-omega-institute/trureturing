using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Recurrence.DingDualIndicator;

internal sealed class DingAThreeMahlerOrderDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Recurrence/DingDualIndicator/AThreeMahlerOrder.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/RegularSequences/ding2026reduction");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Ding’s original modulus-three indicator series has least homogeneous 2-Mahler order eight.",
        H("The Mahler order of Ding’s original modulus-three indicator series"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("ding-original-modulus-three-recurrence"),
                DeclarationHandle.Create(Prefix + "aThree"),
                H("The original indicator recurrence"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The initial values are a₃(0) = 0 and a₃(1) = 1. "
                    + "For n ≥ 1 the even term a₃(2n) equals a₃(n) and the odd term is "
                    + "a₃(n) + a₃(n + 1) when three does not divide a₃(n), and 2a₃(n) "
                    + "when three divides a₃(n). This is equation (10.1). "
                    + "https://arxiv.org/html/2612.17056v2#S10.E1"))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("ding-original-modulus-three-series"),
                DeclarationHandle.Create(Prefix + "aThreeSeries"),
                H("The ordinary generating series"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The coefficient of xⁿ in A is a₃(n) cast into "
                    + "the rationals. Theorem 7 gives the digit representation, with "
                    + "one initial coordinate, a frozen coordinate, and three blocks "
                    + "for active pairs in the residue classes [1:0], [1:1], [1:2]. "
                    + "https://arxiv.org/html/2612.17056v2#Thmtheorem7"))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("ding-original-modulus-three-cofactor-operator"),
                DeclarationHandle.Create(Prefix + "aThreeOperator"),
                H("The signed-minor operator"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Write T(x) = D₀ + xD₁ for the transition and c "
                        + "for the output row. At level s the observation row i is "
                        + "c multiplied by T(x^(2^i)) through T(x^(2^(s−1))) in order. "
                        + "The last row is c. At level eight, deleting row i and "
                        + "taking the determinant with sign (−1)^i gives pᵢ. The "
                        + "cofactors give the homogeneous equation among A(x^(2^i)) "
                        + "for 0 ≤ i ≤ 8.")),
                    Paragraph(Text("The last coefficient is the level-seven observation "
                        + "determinant times (1 + 2x^128)(1 + x^128 + x^256). "
                        + "The observation determinant is 234 at x = 1, giving p₈(1) = 2106."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("ding-original-modulus-three-exact-mahler-order"),
                DeclarationHandle.Create(Prefix + "ding_q5_a_three"),
                H("The least order is eight"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The set of homogeneous 2-Mahler orders contains eight, "
                        + "and every member is at least eight. The order uses rational "
                        + "polynomial coefficients and requires the coefficient of the "
                        + "last dilation to be nonzero. This settles the a₃ minimal-equation "
                        + "clause of Section 13, Question 5. "
                        + "https://arxiv.org/html/2612.17056v2#S13.I1.i5.p1.1")),
                    Paragraph(Text("The degree-one test of the eight digit coordinates "
                        + "has determinant −118098. The degree-one transition has "
                        + "determinant (1 + 2x)(1 + x + x²). Multiplying a coordinate "
                        + "relation by T and taking parity sections reduces its degree "
                        + "bound D ≥ 2 to floor((D + 1)/2). Sections modulo 128 "
                        + "transfer independence to W(x^128). The level-seven observation "
                        + "matrix H₇ has determinant 234 at x = 1, so its determinant "
                        + "is nonzero in ℚ[x]. At x = 0 all eight rows equal c, so the "
                        + "determinant is a nonunit in ℚ[x]. Right multiplication by H₇ "
                        + "is injective on polynomial row vectors, and H₇ is invertible "
                        + "over ℚ(x). Injectivity gives independence of the first eight "
                        + "dilations over rational polynomials of arbitrary degree."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("ding-2026-original-indicator-mahler-order-modulus-three"),
                    ResolutionKind.Proved)))));
}
