using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra.Matrix;

internal sealed class SmallCutSignDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/LinearAlgebra/Matrix/SmallCutSign.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The signs of the off-diagonal entries of a matrix with zero row sums can be classified by testing singleton and two-point cuts.",
        H("Strict Response Signs on Finite Cuts"),
        Blocks(
            Describe.Lean(DescribeId.Create("small-cut-sign-vector"),
                DeclarationHandle.Create(Owner + "cutVector"), H("Cut vector"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A cut gives input +1 on its chosen side and −1 on the complement."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("small-cut-adjusted-response"),
                DeclarationHandle.Create(Owner + "adjusted"), H("Adjusted response"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Multiply the matrix response at each row by the sign at that row."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("small-cut-test"),
                DeclarationHandle.Create(Owner + "passes"), H("Strict cut test"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every two adjusted responses at distinct indices must have strictly positive product. A zero response precludes success when there is another index."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("small-cut-common-sign"),
                DeclarationHandle.Create(Owner + "commonStrictSign"), H("Common strict sign"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The entries off the diagonal are either all strictly negative or all strictly positive."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("small-cut-characterization"),
                DeclarationHandle.Create(Owner + "cut_sign_iff"), H("Singleton and two-point characterization"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For a square matrix over a linearly ordered commutative ring with zero row sums, all proper nonempty cuts pass exactly when the entries off the diagonal have a common strict sign. It suffices to test the proper nonempty cuts with at most two points on the positive side.")),
                    Paragraph(Text("A singleton test makes the off-diagonal entries in its column nonzero and opposite in sign to its diagonal. If two diagonal entries had opposite signs, the cut consisting of those indices would give one strictly positive and one strictly negative adjusted response. When that pair is the whole carrier, its two row sums already rule out the proposed opposite signs.")),
                    Paragraph(Text("In the converse direction each adjusted response is minus twice the sum of entries in its row across the cut. The sum has at least one term for each row because the cut is proper and nonempty. Both empty and singleton carriers satisfy the criterion vacuously, and a two-point carrier needs only singleton tests."))),
                DescribeRole.Theorem))));
}
