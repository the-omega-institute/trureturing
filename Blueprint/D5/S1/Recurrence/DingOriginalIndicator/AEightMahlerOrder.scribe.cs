using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Recurrence.DingOriginalIndicator;

internal sealed class DingAEightMahlerOrderDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Recurrence/DingOriginalIndicator/AEightMahlerOrder.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/RegularSequences/ding2026reduction");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Ding’s original modulus-eight series has least homogeneous 2-Mahler order twenty-one.",
        H("The Mahler order of Ding’s modulus-eight indicator series"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("modulus-eight-series"),
                DeclarationHandle.Create(Prefix + "aEightSeries"),
                H("Original modulus-eight series"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The coefficients follow Equation (10.1) at modulus eight "
                    + "with initial values a₈(0) = 0 and a₈(1) = 1. "
                    + "https://arxiv.org/html/2612.17056v2#S10.E1"))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("modulus-eight-operator"),
                DeclarationHandle.Create(Prefix + "aEightOperator"),
                H("Signed-minor operator"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("At common dilation 2ˢ, row i of the observation matrix "
                    + "starts with the output row at x^(2^i) and multiplies on the right by "
                    + "the transitions at x^(2^j) for j = i, …, s − 1 in increasing order. "
                    + "At s = 21, delete row i and multiply its maximal minor by (−1)^i "
                    + "to obtain the coefficient cᵢ(x), for i = 0, …, 21."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("modulus-eight-order"),
                DeclarationHandle.Create(Prefix + "ding_q5_a_eight"),
                H("Least homogeneous order twenty-one"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Let A₈ be the ordinary generating series of the original "
                        + "modulus-eight sequence. For every k ≥ 0 and p₀, …, pₖ in ℚ[x] "
                        + "with pₖ ≠ 0, the following identity in ℚ[[x]] forces k ≥ 21.")),
                    Paragraph(Math(F.Disp(MahlerEquation("p", F.Id("k"))))),
                    Paragraph(Text("The operator aEightOperator has c₂₁ ≠ 0 and satisfies")),
                    Paragraph(Math(F.Disp(MahlerEquation("c", F.D(2, 1))))),
                    Paragraph(Text("in ℚ[[x]]. These coefficients also give order twenty-one "
                        + "in ℚ((x)). Multiplication by a common nonzero denominator "
                        + "preserves the order of any equation over ℚ(x).")),
                    Paragraph(Text("Three of the 24 digit series are x times retained series. "
                        + "The resulting 21 coordinates have a transition N(x) of degree at most "
                        + "three. An 84-column coefficient test excludes relations of degree "
                        + "at most three. For greater degree D, multiplication by N(x) and "
                        + "taking even and odd sections reduces the degree to ⌊(D + 3)/2⌋. "
                        + "The nonzero determinant of N(x) then gives polynomial independence "
                        + "of the coordinates.")),
                    Paragraph(Text("Sections modulo 2²⁰ transfer this independence to the common "
                        + "dilation. The invertible level-twenty observation over ℚ(x) then "
                        + "gives independence of the first twenty-one scalar dilations. "
                        + "At level twenty-one the signed minors annihilate the rows by the "
                        + "adjugate identity for the observation matrix padded with a zero "
                        + "first column. The last minor is the product of the level-twenty "
                        + "observation determinant and the final transition determinant, "
                        + "with sign (−1)²¹.")),
                    Paragraph(Text("This settles the homogeneous scalar minimal-equation subcase "
                        + "for the original a₈ in Question 5. "
                        + "https://arxiv.org/html/2612.17056v2#S13.I1.i5.p1.1"))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("ding-2026-original-indicator-mahler-order-modulus-eight"),
                    ResolutionKind.Proved)))));

    private static Formula MahlerEquation(string coefficient, Formula last)
    {
        var i = F.Id("i");
        var x = F.Id("x");
        return F.Seq(F.Sum, F.Underscore, F.Grp(i, F.Eq, F.D(0)), F.Caret, F.Grp(last), F.Thin,
            F.Id(coefficient), F.Underscore, F.Grp(i), F.Open, x, F.Close, F.Thin,
            F.Id("A"), F.Underscore, F.D(8), F.Open,
            new Formula.Power(x, new Formula.Power(F.D(2), i)), F.Close, F.Sp, F.Eq, F.Sp, F.D(0));
    }
}
