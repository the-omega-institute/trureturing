using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Matrix.Orthostochastic;
internal sealed class ChenDeyNaiveEquationsFourAnchorDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Matrix/Orthostochastic/ChenDeyNaiveEquationsFourAnchor.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/QuantumBounds/chendey2023orthostochastic");
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "ChenDeyNaiveEquationsFourAnchor", H("Actual anchor identities and near-clean orthostochasticity"), Blocks(
            Paragraph(Text("This is a native component of the positive order-four Chen–Dey proof: it consumes the existing actual naive and orthostochastic predicates, formalizes normalized witness systems and the weighted signed anchor identity, and gives a true near-clean lift. It does not itself settle every positive matrix.")),
            Describe.Lean(DescribeId.Create("normalized-column-witness"), DeclarationHandle.Create(Prefix + "normalizedColumnWitness"),
                H("Normalize an actual column witness"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("An actual ColumnNaive witness for columns zero and j admits global sign normalization to positive sign at row zero."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("normalized-row-witness"), DeclarationHandle.Create(Prefix + "normalizedRowWitness"),
                H("Normalize an actual row witness"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("An actual RowNaive witness for rows zero and i admits global sign normalization to positive sign at column zero."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("column-anchor-signs"), DeclarationHandle.Create(Prefix + "ColumnAnchorSigns"),
                H("Actual normalized column anchor signs"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Each nonzero column index has a true signed radical balance against column zero; column zero and reference row zero signs are positive."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("row-anchor-signs"), DeclarationHandle.Create(Prefix + "RowAnchorSigns"),
                H("Actual normalized row anchor signs"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Each nonzero row index has a true signed radical balance against row zero, normalized at column zero."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("exists-anchor-signs"), DeclarationHandle.Create(Prefix + "existsAnchorSigns"),
                H("All naive equations supply anchor witnesses"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The actual owner SatisfiesNaive supplies independent normalized row and column anchor witness systems without global compatibility."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("anchor-gauge"), DeclarationHandle.Create(Prefix + "anchorGauge"),
                H("Column-gauged signed magnitude matrix"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Entry i,j is the normalized column witness sign c(j,i) times the square root of B(i,j)."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("near-clean-gram"), DeclarationHandle.Create(Prefix + "nearCleanGram"),
                H("Near-clean Gram completion"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For a signed magnitude matrix with the original squares, strictly positive first column orthogonal to all other columns, and at most one possibly nonzero off-diagonal entry in the first row of its Gram matrix, the actual original matrix is orthostochastic."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("near-clean-anchor"), DeclarationHandle.Create(Prefix + "nearCleanAnchor"),
                H("Near-clean actual anchor"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Actual normalized witnesses agree in every anchored row pair except at most one. The positive first-column condition and signed Gram argument yield a real orthogonal lift."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("clean-anchor"), DeclarationHandle.Create(Prefix + "cleanAnchor"),
                H("Clean actual anchor"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Actual normalized witnesses agree in every anchored row pair. This is the zero-exception specialization of near-clean anchor completion."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("anchor-defect"), DeclarationHandle.Create(Prefix + "anchorDefect"),
                H("Signed weighted anchor defect"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("At rectangle (0,k;0,j), the signed defect is twice the column-minus-row parity, times the product of the four actual square-root magnitudes."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("anchor-signed-defect-sum"), DeclarationHandle.Create(Prefix + "anchorSignedDefectSum"),
                H("All nine true signed defects sum to zero"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For actual normalized row and column witnesses on any doubly stochastic order-four matrix, the exact sum of signed defects at anchor (0,0), over k,j distinct from zero, vanishes. No uniqueness or strict positivity is required."))), DescribeRole.Theorem)
        )));
}
