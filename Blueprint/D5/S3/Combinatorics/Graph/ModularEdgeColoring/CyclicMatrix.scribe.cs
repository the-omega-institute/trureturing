using F = StrataLint.Scribe.FormulaDsl;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.ModularEdgeColoring;

internal sealed class CyclicMatrixDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/ModularEdgeColoring/CyclicMatrix.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Cyclic color multiplicities",
        H("Cyclic color multiplicities"),
        Blocks(
            Describe.Lean(DescribeId.Create("cyclicmatrix-1-witness"),
                DeclarationHandle.Create(Owner + "witness"), H("Cyclic multiplicity matrix"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Write n = 2k − t, r = floor(kt/n), and s = t − r. The t high rows use r cyclic distinguished colors and all k − r ordinary colors. A high row adds k copies of its own distinguished color. The low rows use cyclic intervals starting at consecutive multiples of r. For t = 1 the high row uses its distinguished color k + 1 times and k − 1 ordinary colors once each. The low rows use all k ordinary colors. The cyclic construction is due to GPT Pro."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("cyclicmatrix-2-sparam-ceiling"),
                DeclarationHandle.Create(Owner + "sParam_ceiling"), H("Ceiling of the palette increment"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The increment t − r equals the ceiling of the rational number t(k − t)/(2k − t)."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cyclicmatrix-3-row-card"),
                DeclarationHandle.Create(Owner + "row_card"), H("Number of rows"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("There are t high rows and twice k − t low rows, giving 2k − t rows."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cyclicmatrix-4-col-card"),
                DeclarationHandle.Create(Owner + "col_card"), H("Number of colors"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The t distinguished and k − r ordinary columns give k + s colors."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cyclicmatrix-5-row-card-ge"),
                DeclarationHandle.Create(Owner + "row_card_ge"), H("Row count for regular padding"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The rows contain at least k distinct indices."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cyclicmatrix-6-col-card-ge"),
                DeclarationHandle.Create(Owner + "col_card_ge"), H("Column count for regular padding"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The columns contain at least k distinct indices."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cyclicmatrix-7-intmatrix-nonneg"),
                DeclarationHandle.Create(Owner + "intMatrix_nonneg"), H("Nonnegative multiplicities"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The entries of the integer matrix are natural multiplicities."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cyclicmatrix-8-intmatrix-row"),
                DeclarationHandle.Create(Owner + "intMatrix_row"), H("Row capacity"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The high and low row sums are respectively 2k and k."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cyclicmatrix-9-intmatrix-col"),
                DeclarationHandle.Create(Owner + "intMatrix_col"), H("Column capacity"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("A distinguished column gets one heavy contribution of k, exactly r high-row incidences and at most the ceiling of the average low-row load. An ordinary column has at most one occurrence per row."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cyclicmatrix-10-intmatrix-total"),
                DeclarationHandle.Create(Owner + "intMatrix_total"), H("Total multiplicity"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Adding t high row sums and 2(k − t) low row sums gives 2k²."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cyclicmatrix-11-entry-mod"),
                DeclarationHandle.Create(Owner + "entry_mod"), H("Modular multiplicities"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Every positive entry is 1 or k + 1."))),
                DescribeRole.Theorem)
        ),
        [
        ]));
}
