using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Recurrence.DingDualIndicator;

internal sealed class DingAFourMahlerOrderDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Recurrence/DingDualIndicator/AFourMahlerOrder.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/RegularSequences/ding2026reduction");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Ding’s original modulus-four indicator series has least homogeneous 2-Mahler order eleven.",
        H("The Mahler order of Ding’s modulus-four indicator series"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("original-modulus-four-series"),
                DeclarationHandle.Create(Prefix + "aFourSeries"),
                H("Ordinary generating series"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Each coefficient is the rational cast of the corresponding "
                    + "term of Ding’s original modulus-four indicator recurrence."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("original-modulus-four-operator"),
                DeclarationHandle.Create(Prefix + "aFourOperator"),
                H("Signed-minor operator"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The coefficient at index i is the determinant of the "
                    + "level-eleven observation matrix with row i deleted, multiplied by (−1)^i. "
                    + "Cofactor expansion gives the polynomial row relation."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("original-modulus-four-order"),
                DeclarationHandle.Create(Prefix + "ding_q5_a_four"),
                H("Least homogeneous order eleven"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The digit series satisfy V₉ = xV₆ with zero-based indices. "
                        + "Deleting coordinate nine gives an eleven-coordinate system. Its "
                        + "transition matrix B has degree at most three and determinant one at zero.")),
                    Paragraph(Text("The forty-four coefficient tests have determinant 84 modulo 101. "
                        + "Multiplication by B followed by even and odd sections sends a relation of "
                        + "degree at most D to relations of degree at most floor((D + 3)/2). "
                        + "The base test and invertibility give independence at every degree.")),
                    Paragraph(Text("Sections modulo 1024 preserve independence at the common "
                        + "dilation. The level-ten observation determinant is 83 at x = 2 modulo 101. "
                        + "This excludes all orders through ten. The top cofactor is the negative "
                        + "product of that determinant and the determinant of B at the last substitution. "
                        + "Its modular evaluation is 5. The theorem also certifies the named "
                        + "operator’s whole-series identity and nonzero top coefficient.")),
                    Paragraph(Text("The result addresses the modulus-four minimal-equation clause "
                        + "of Question 5. https://arxiv.org/html/2612.17056v2#S13.I1.i5.p1.1"))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("ding-2026-original-indicator-mahler-order-modulus-four"),
                    ResolutionKind.Proved)))));
}
