using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Recurrence.DingThueMorse;

internal sealed class DingThueMorseMahlerOrderDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Recurrence/DingThueMorse/MahlerOrder.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/RegularSequences/ding2026reduction");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Ding’s Thue–Morse-coupled Stern series has least homogeneous 2-Mahler order four.",
        H("The Mahler order of Ding’s Thue–Morse-coupled Stern series"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("ding-thue-morse-stern-recurrence"),
                DeclarationHandle.Create(Prefix + "stern"),
                H("The self-referential recurrence"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("Write s for Ding’s s_TM. The initial values are s(0) = 0 "
                    + "and s(1) = 1. For n ≥ 1, "
                    + "s(2n) = s(n) and s(2n+1) = s(n) + 2s(n + (s(n) mod 2)) + 1. "
                    + "This is equation (11.3) in Section 11 of arXiv:2612.17056v2. "
                    + "https://arxiv.org/html/2612.17056v2#S11.E3"))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("ding-thue-morse-stern-series"),
                DeclarationHandle.Create(Prefix + "thueMorseSeries"),
                H("The ordinary generating series"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The coefficient of x to the power n in F is s(n) "
                    + "cast into the rationals."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("ding-thue-morse-cofactor-operator"),
                DeclarationHandle.Create(Prefix + "thueMorseOperator"),
                H("The order-four operator"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Write V for the series of the five digit coordinates "
                        + "s(n), s(2n+1), s(4n+1), s(4n+3), and s(8n+5). Proposition 13 in "
                        + "Section 11.3 gives the digit matrices A₀ and A₁, so V(x) = T(x)V(x²) "
                        + "with T(x) = A₀ + xA₁. https://arxiv.org/html/2612.17056v2#Thmproposition13")),
                    Paragraph(Text("At level four, five rows express "
                        + "F(x), F(x²), F(x⁴), F(x⁸), and F(x¹⁶) in terms of V(x¹⁶). "
                        + "Append the row r(x¹⁶), where r(x) = (4−3x, −3x, 5x, −4x, x).")),
                    Paragraph(Text("For i from 0 to 4, delete row i from this six-row matrix "
                        + "and multiply the determinant by (−1)^i. These five coefficients "
                        + "give a homogeneous equation for F. The coefficient of F(x¹⁶) "
                        + "evaluates to 256 at x = 1."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("ding-thue-morse-exact-mahler-order"),
                DeclarationHandle.Create(Prefix + "ding_q5_thue_morse"),
                H("The least order is four"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Four belongs to the set of homogeneous 2-Mahler orders "
                        + "of F, and every member is at least four. The order uses rational "
                        + "polynomial coefficients and requires a nonzero coefficient at the "
                        + "highest dilation. This settles the s_TM minimal-equation clause in "
                        + "Section 13, Question 5 of arXiv:2612.17056v2. "
                        + "https://arxiv.org/html/2612.17056v2#S13.I1.i5.p1.1")),
                    Paragraph(Text("Thue–Morse parity gives two affine tables that verify "
                        + "the digit matrices. The row r satisfies r(x)T(x) = r(x²). "
                        + "Since r(x)V(x) has zero constant term, its invariance under "
                        + "x ↦ x² forces it to vanish.")),
                    Paragraph(Text("The nine-by-ten degree-one coefficient test has a minor "
                        + "of determinant 75396096. The kernel of the test consists of the rational "
                        + "multiples of the coefficient vector of r. For higher degrees, "
                        + "multiplication by T and the two Cartier sections lower the bound "
                        + "from D to floor((D + 1)/2). Recombining the sections and using "
                        + "injectivity of row multiplication by T proves that all polynomial "
                        + "row relations are polynomial multiples of r.")),
                    Paragraph(Text("Taking coefficient sections modulo eight transfers this "
                        + "description to V(x⁸). Appending r(x⁸) to the first four observation "
                        + "rows gives a determinant evaluating to 16 at x = 1. A relation among "
                        + "the four dilations would give an observation row combination equal "
                        + "to a polynomial multiple of r(x⁸). The nonzero determinant forces "
                        + "all coefficients of that combination to vanish.")),
                    Paragraph(Text("Thus F(x), F(x²), F(x⁴), and F(x⁸) are linearly independent "
                        + "over ℚ[x]. If p₀F(x) + p₁F(x²) + p₂F(x⁴) + p₃F(x⁸) = 0 in ℚ[[x]] "
                        + "with p₀, p₁, p₂, p₃ in ℚ[x], then p₀ = p₁ = p₂ = p₃ = 0. "
                        + "This excludes homogeneous orders zero through three."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("ding-2026-thue-morse-mahler-order"),
                    ResolutionKind.Proved)))));
}
