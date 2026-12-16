using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Recurrence.DingOriginalIndicator;

internal sealed class DingANineMahlerOrderDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Recurrence/DingOriginalIndicator/ANineMahlerOrder.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/RegularSequences/ding2026reduction");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Ding’s original modulus-nine series has least homogeneous 2-Mahler order twenty-two.",
        H("The Mahler order of Ding’s modulus-nine indicator series"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("modulus-nine-series"),
                DeclarationHandle.Create(Prefix + "aNineSeries"),
                H("Original modulus-nine series"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The coefficients follow Equation (10.1) at modulus nine "
                    + "with initial values a₉(0) = 0 and a₉(1) = 1. "
                    + "https://arxiv.org/html/2612.17056v2#S10.E1"))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("modulus-nine-operator"),
                DeclarationHandle.Create(Prefix + "aNineOperator"),
                H("Signed-minor operator"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("At common dilation 2ˢ, row i of the observation matrix "
                    + "starts with the output row at x^(2^i) and multiplies on the right by "
                    + "the transitions at x^(2^j) for j = i, …, s − 1 in increasing order. "
                    + "At s = 22, delete row i and multiply its maximal minor by (−1)^i "
                    + "to obtain the coefficient cᵢ(x), for i = 0, …, 22."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("modulus-nine-order"),
                DeclarationHandle.Create(Prefix + "ding_q5_a_nine"),
                H("Least homogeneous order twenty-two"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Let A₉ be the ordinary generating series of the original "
                        + "modulus-nine sequence. For every k ≥ 0 and p₀, …, pₖ in ℚ[x] "
                        + "with pₖ ≠ 0, the following identity in ℚ[[x]] forces k ≥ 22.")),
                    Paragraph(Math(F.Disp(MahlerEquation("p", F.Id("k"))))),
                    Paragraph(Text("The operator aNineOperator has c₂₂ ≠ 0 and satisfies")),
                    Paragraph(Math(F.Disp(MahlerEquation("c", F.D(2, 2))))),
                    Paragraph(Text("in ℚ[[x]]. These coefficients also give order twenty-two "
                        + "in ℚ((x)). Multiplication by a common nonzero denominator "
                        + "preserves the order of any equation over ℚ(x).")),
                    Paragraph(Text("The normalized residue pairs include (1,j) for "
                        + "0 ≤ j ≤ 8 and the classes (3,1) and (6,1). In the raw ordering "
                        + "with the seed at index zero, the two exceptional first-value "
                        + "coordinates satisfy R₁₉ = x R₁₄ and R₂₁ = x R₈. Deleting these "
                        + "coordinates gives a system V(x) = N(x)V(x²) of dimension 22.")),
                    Paragraph(Text("The polynomial degree allowance is two at reduced "
                        + "indices 8 and 14 and one elsewhere. The 46-column coefficient "
                        + "minor excludes relations within this allowance. For a relation "
                        + "whose degrees exceed the allowance by at most D > 0, multiplication "
                        + "by N(x) followed by either binary section reduces the excess "
                        + "to at most ⌊D/2⌋. The determinant of N(x) is a nonzero polynomial, "
                        + "so right multiplication by N(x) is injective on polynomial rows. "
                        + "The two sections reconstruct the multiplied row, which gives "
                        + "polynomial independence of the coordinates. Since det N(1) = 0, "
                        + "N(x) has no inverse over ℚ[x].")),
                    Paragraph(Text("Sections modulo 2²¹ transfer this independence to the common "
                        + "dilation. At level twenty-one the observation determinant is nonzero, "
                        + "giving independence of the first twenty-two scalar dilations. "
                        + "At level twenty-two the signed minors annihilate the columns. "
                        + "The last coefficient is the product of the level-twenty-one "
                        + "observation determinant and the final transition determinant. "
                        + "At x = 2 their product is 15 · 51 = 58 modulo 101.")),
                    Paragraph(Text("This settles the homogeneous scalar minimal-equation subcase "
                        + "for the original a₉ in Question 5. "
                        + "https://arxiv.org/html/2612.17056v2#S13.I1.i5.p1.1"))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("ding-2026-original-indicator-mahler-order-modulus-nine"),
                    ResolutionKind.Proved)))));

    private static Formula MahlerEquation(string coefficient, Formula last)
    {
        var i = F.Id("i");
        var x = F.Id("x");
        return F.Seq(F.Sum, F.Underscore, F.Grp(i, F.Eq, F.D(0)), F.Caret, F.Grp(last), F.Thin,
            F.Id(coefficient), F.Underscore, F.Grp(i), F.Open, x, F.Close, F.Thin,
            F.Id("A"), F.Underscore, F.D(9), F.Open,
            new Formula.Power(x, new Formula.Power(F.D(2), i)), F.Close, F.Sp, F.Eq, F.Sp, F.D(0));
    }
}
