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
                    Paragraph(Text("For 0 < t < k, write n = 2k − t, r = floor(kt/n), and s = t − r. When t ≥ 2, the t high rows use r cyclic distinguished colors and all k − r ordinary colors. A high row adds k copies of its own distinguished color. The low rows use cyclic intervals of r distinguished colors starting at consecutive multiples of r, as well as all k − r ordinary colors. When t = 1, r = 0 and the high row uses its distinguished color k + 1 times and k − 1 ordinary colors once each. The low rows use all k ordinary colors. The cyclic construction is due to GPT Pro."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("cyclicmatrix-2-sparam-ceiling"),
                DeclarationHandle.Create(Owner + "sParam_ceiling"), H("Ceiling of the palette increment"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For 0 ≤ t ≤ k, the increment t − r equals the ceiling of the rational quotient t(k − t)/(2k − t). At t = 0 and t = k the increment is zero, including k = t = 0 under Lean’s division-by-zero convention."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cyclicmatrix-3-row-card"),
                DeclarationHandle.Create(Owner + "row_card"), H("Number of rows"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For all natural k and t there are t high rows and 2(k − t) low rows, with subtraction truncated at zero. The total is t + 2(k − t), which equals 2k − t when t ≤ k."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cyclicmatrix-4-col-card"),
                DeclarationHandle.Create(Owner + "col_card"), H("Number of colors"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For t ≤ k, the t distinguished and k − r ordinary columns give k + s colors. At t = 0 and t = k the count is k. For k = 2 and t = 3 there are three columns while k + s is two."))),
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
                    Paragraph(Text("Every column of a witness has total multiplicity at most 2k. In the cyclic construction for 2 ≤ t < k, a distinguished column gets one heavy contribution of k, exactly r high-row incidences and at most the ceiling of the average low-row load. In the construction for t = 1, the distinguished column gets k + 1 from the single high row and zero from the low rows. An ordinary column has at most one occurrence per row."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cyclicmatrix-10-intmatrix-total"),
                DeclarationHandle.Create(Owner + "intMatrix_total"), H("Total multiplicity"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The t high rows contribute 2k each and the 2(k − t) low rows contribute k each. With natural subtraction the total is 2k(t + (k − t)) for every k and t. It equals 2k² when t ≤ k."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cyclicmatrix-11-entry-mod"),
                DeclarationHandle.Create(Owner + "entry_mod"), H("Modular multiplicities"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Every positive entry is 1 or k + 1 and satisfies entry % k = 1 % k for every natural modulus k."))),
                DescribeRole.Theorem)
        ),
        [
        ]));
}
