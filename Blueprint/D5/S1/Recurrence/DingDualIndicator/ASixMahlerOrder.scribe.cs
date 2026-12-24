using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Recurrence.DingDualIndicator;

internal sealed class DingASixMahlerOrderDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Recurrence/DingDualIndicator/ASixMahlerOrder.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/RegularSequences/ding2026reduction");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Ding’s original modulus-six indicator series has least homogeneous 2-Mahler order twenty-one.",
        H("The Mahler order of Ding’s modulus-six indicator series"),
        Blocks(
            Describe.Lean(DescribeId.Create("rational-mahler-order"),
                DeclarationHandle.Create(Prefix + "HasRationalMahlerOrder"), H("Order over rational functions"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For every series A in ℚ[[x]] and every k ≥ 0, order k means that some tuple of rational functions p₀, …, pₖ with pₖ ≠ 0 gives ∑ᵢ pᵢ(x)A(x^(2ⁱ)) = 0 in ℚ((x)). Rational functions act by expansion at zero."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("asixoperator"),
                DeclarationHandle.Create(Prefix + "aSixOperator"), H("Attaining cofactor equation"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("In the common level-21 matrix, the three selector rows precede the 22 observation rows. Coefficient i is the minor formed by deleting row 3 + i, with sign (−1) to the power 3 + i."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("ding-q5-a-six"),
                DeclarationHandle.Create(Prefix + "ding_q5_a_six"), H("Least homogeneous order twenty-one"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Let A₆(x) = ∑ₙ≥₀ a₆(n)xⁿ be the ordinary generating series of the original recurrence. For any k ≥ 0 and polynomials p₀, …, pₖ in ℚ[x] with pₖ ≠ 0, the identity ∑ᵢ pᵢ(x)A₆(x^(2ⁱ)) = 0 in ℚ[[x]] implies k ≥ 21.")),
                    Paragraph(Text("At the common dilation 2²⁰, the three selector rows and 21 scalar observation rows form a square matrix of determinant 58 at x = 2 modulo 101. The polynomial relation theorem for the dilated coordinates makes this determinant a certificate of scalar independence through order 20.")),
                    Paragraph(Text("The signed maximal minors at common level 21 annihilate the stacked matrix. The selector rows vanish on the digit series, so the observation cofactors give the claimed homogeneous equation. Its last coefficient has residue 28 at x = 2 modulo 101.")),
                    Paragraph(Text("For any k ≥ 0 and any tuple p₀, …, pₖ in ℚ(x) with pₖ ≠ 0, the corresponding zero identity in ℚ((x)) at zero implies k ≥ 21. Clearing a common nonzero denominator preserves the order, and the inclusion of power series into Laurent series preserves the equation.")),
                    Paragraph(Text("This resolves the original modulus-six minimal-equation clause of Question 5. https://arxiv.org/html/2612.17056v2#S13.I1.i5.p1.1"))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(ProblemSlugRef.Create("ding-2026-original-indicator-mahler-order-modulus-six"), ResolutionKind.Proved)))));
}
