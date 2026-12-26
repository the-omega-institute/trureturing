using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Algebra.AffineWalsh;

internal sealed class FiniteAffineChartsDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Quantum/Algebra/AffineWalsh/FiniteAffineCharts";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The six-bit focus charts are translations in the same encoded affine monoid.",
        H("Focus-centered charts as encoded translations"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("xor-chart-as-affine"),
                DeclarationHandle.Create(Gid + ".xor_chart_as_affine"),
                H("XOR focus centering is the prescribed affine operation"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Pack the cell digits in the original little-endian order. Multiplication "
                    + "by the unit digit leaves each digit unchanged and the field addition "
                    + "is digitwise XOR. The all-ones scale has code 21, so the affine word "
                    + "has code 1344 plus the XOR of the focus with 42. Evaluating it on "
                    + "any word applies exactly that XOR shift."))),
                DescribeRole.Theorem))));
}
