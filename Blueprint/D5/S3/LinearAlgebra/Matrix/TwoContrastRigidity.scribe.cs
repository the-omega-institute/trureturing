using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra.Matrix;

internal sealed class TwoContrastRigidityDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/LinearAlgebra/Matrix/TwoContrastRigidity.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Uniform success of a signed two-contrast test on five distinct indices forces the second matrix to be constant off the diagonal in each column and the first matrix to have equal positive paired gaps.",
        H("Matrix Rigidity from Two Signed Contrasts"),
        Blocks(
            Describe.Lean(DescribeId.Create("two-contrast-good"),
                DeclarationHandle.Create(Owner + "Good"), H("Successful sign test"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Select the contrast of larger absolute value, choosing the first when the magnitudes agree. The selected contrast must be strictly positive. Equivalently the sum is positive, or the sum is zero and the first contrast is positive."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("two-contrast-uniform"),
                DeclarationHandle.Create(Owner + "Uniform"), H("Uniform success"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For any five distinct indices x, y, w, t, z, form the first contrast from the difference between rows x and y of column x in the first table and the difference between rows y and w of column t in the second table. The second contrast uses the same row differences in columns y and z, respectively. Both contrasts enter one signed test."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("two-contrast-six-orderings"),
                DeclarationHandle.Create(Owner + "six_orderings"), H("Six-ordering obstruction"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Keep t and z fixed and order x, y and w in six ways. The six sums of the two contrasts total zero. If all six orderings succeed, the sum at each ordering must vanish and its first contrast must be strictly positive. Conversely, if each sum vanishes and each first contrast is strictly positive, all six succeed. If even one ordering has unequal magnitudes, at most five can succeed."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("two-contrast-rigidity-one-order"),
                DeclarationHandle.Create(Owner + "uniform_iff"), H("Classification in one table order"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The carrier has at least five elements, and the coefficients lie in a linearly ordered commutative ring. The second matrix must be constant off the diagonal in each column. For every distinct pair x, y, the diagonal gain over row y in column x of the first matrix equals the diagonal gain over row x in column y. The common gain for that pair is strictly positive.")),
                    Paragraph(Text("Under uniform success the six-ordering cancellation makes every contrast pair have zero sum and positive first contrast. Swap the first two indices of each ordering to cancel the first table. Changing the third index shows that the sum of any two columns of the second table agrees across rows outside those columns. For any two distinct rows, three other columns suffice to recover each column separately from these pair sums.")),
                    Paragraph(Text("With the column background of the second table canceled, the contrast sum and the first contrast give exactly the paired gap conditions. They also imply uniform success. A carrier with fewer than five elements has no admissible five-tuple. For example the two zero tables on four labels satisfy the universal tests, although neither has positive diagonal gaps or a positive diagonal increment."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("two-contrast-rigidity-both-orders"),
                DeclarationHandle.Create(Owner + "both_orders_iff"), H("Classification in both table orders"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Each matrix now has columnwise constant off-diagonal entries and equal positive paired gains. In each table, subtract the off-diagonal background in every column. All diagonal increments then agree and are positive. The two tables can have different increments. Such matrices satisfy the tests in both orders."))),
                DescribeRole.Theorem))));
}
