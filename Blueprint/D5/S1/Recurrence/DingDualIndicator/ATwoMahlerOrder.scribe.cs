using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Recurrence.DingDualIndicator;

internal sealed class DingATwoMahlerOrderDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Recurrence/DingDualIndicator/ATwoMahlerOrder.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/RegularSequences/ding2026reduction");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Ding’s original modulus-two indicator series has least homogeneous 2-Mahler order six.",
        H("The Mahler order of Ding’s original modulus-two indicator series"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("ding-original-modulus-two-recurrence"),
                DeclarationHandle.Create(Prefix + "aTwo"),
                H("The original indicator recurrence"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("The initial values are a₂(0) = 0 and a₂(1) = 1. "
                    + "For n ≥ 1 the even term a₂(2n) equals a₂(n), and the odd term is "
                    + "a₂(n) + a₂(n + (a₂(n) mod 2)). The parity indicator is one "
                    + "exactly when two does not divide a₂(n). This is (10.1) of "
                    + "arXiv:2612.17056v2. https://arxiv.org/html/2612.17056v2#S10.E1"))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("ding-original-modulus-two-series"),
                DeclarationHandle.Create(Prefix + "aTwoSeries"),
                H("The ordinary generating series"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The coefficient of xⁿ in A is the natural number "
                    + "a₂(n) cast into the rationals."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("ding-original-modulus-two-cofactor-operator"),
                DeclarationHandle.Create(Prefix + "aTwoOperator"),
                H("The signed-minor operator"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("At level s the observation row i is the output row "
                        + "multiplied successively by T(x^(2^i)) through T(x^(2^(s−1))). "
                        + "The last row is the output row. At level six, deleting row i "
                        + "and taking the resulting determinant with sign (−1)^i gives pᵢ. "
                        + "These cofactors annihilate the observation matrix and give "
                        + "the whole-series relation among A(x^(2^i)) for 0 ≤ i ≤ 6.")),
                    Paragraph(Text("The last minor factors as the level-five observation "
                        + "determinant times det T(x^32). Their evaluations at 1 are 2 "
                        + "and 3, so p₆(1) = 6."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("ding-original-modulus-two-exact-mahler-order"),
                DeclarationHandle.Create(Prefix + "ding_q5_a_two"),
                H("The least order is six"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The set of homogeneous 2-Mahler orders contains six "
                        + "and every member is at least six. The order uses polynomial "
                        + "coefficients over the rationals and requires the coefficient "
                        + "of the last dilation to be nonzero. This settles the "
                        + "a₂ minimal-equation clause of Section 13, Question 5. "
                        + "https://arxiv.org/html/2612.17056v2#S13.I1.i5.p1.1")),
                    Paragraph(Text("The six digit coordinates record the initial state, "
                        + "the even first entry, the odd–even pair and the odd–odd pair. "
                        + "The digit laws give W(x) = T(x) W(x²), with T of degree one "
                        + "and determinant 1 + 2x. The sum of the three first-entry "
                        + "coordinates gives A.")),
                    Paragraph(Text("Multiplication by T and splitting into even and "
                        + "odd coefficient sections lowers an annihilator row’s "
                        + "degree bound D to floor((D + 1)/2). The degree-one test "
                        + "has determinant 512. Coefficient sections modulo 32 "
                        + "transfer independence to W(x^32). The level-five observation "
                        + "determinant is 2 at x = 1, giving independence of the first "
                        + "six dilations and excluding every smaller order."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("ding-2026-original-indicator-mahler-order-modulus-two"),
                    ResolutionKind.Proved)))));
}
