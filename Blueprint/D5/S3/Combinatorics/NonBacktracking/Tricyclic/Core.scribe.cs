using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.NonBacktracking.Tricyclic;

internal sealed class CoreDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/NonBacktracking/Tricyclic/Core.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/lisunyang2026extremal");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The fifteen rows encode a connected multigraph core with loops and individually indexed parallel edges. The coefficients have exact rational certificates.",
        H("Tricyclic core table and inverse certificates"),
        Blocks(
            Describe.Lean(DescribeId.Create("parallel-swap-coefficient"),
                DeclarationHandle.Create(Prefix + "parallel_swap_coefficient"), H("Parallel edge swaps preserve the coefficients"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The row check supplies the coefficient invariance used to preserve the length quadratic when normalizing parallel slots."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("endpoints"),
                DeclarationHandle.Create(Prefix + "endpoints"), H("The core rows"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Each array consists of unordered endpoint pairs of the individual edges, in a fixed row order."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("dart-equiv"),
                DeclarationHandle.Create(Prefix + "dartEquiv"), H("Two darts per core edge"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The doubled index gives a bijection of edges with orientations and the dart index."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("base"),
                DeclarationHandle.Create(Prefix + "base"), H("Normalized minimum lengths"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Loops have minimum three, first edges of nonloop parallel classes have minimum one, and later parallel edges have minimum two."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("w"),
                DeclarationHandle.Create(Prefix + "W"), H("Homogeneous numerator"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The diagonal and off-diagonal tables define a quadratic in unoriented lengths."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("fundamental-mul-inverse-witness"),
                DeclarationHandle.Create(Prefix + "fundamental_mul_inverseWitness"), H("Certified rational inverse"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The Gauss–Jordan candidate is checked by an exact matrix product equal to identity for every core row."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("diagonal-resistance"),
                DeclarationHandle.Create(Prefix + "diagonal_resistance"), H("Square coefficients"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Each diagonal weight equals one plus the interaction of the two darts of its edge."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("off-diagonal-resistance"),
                DeclarationHandle.Create(Prefix + "offDiagonal_resistance"), H("Cross coefficients"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For distinct edges, the cross coefficient equals the sum of the four interactions between their orientations."))), DescribeRole.Theorem))));
}
