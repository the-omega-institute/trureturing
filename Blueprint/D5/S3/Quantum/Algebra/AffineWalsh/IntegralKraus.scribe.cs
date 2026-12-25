using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Algebra.AffineWalsh;

internal sealed class IntegralKrausDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Quantum/Algebra/AffineWalsh/IntegralKraus";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Trace preservation is rigid for integral matrices with constant column sums.",
        H("Rigid integral families of channel operators"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("integral-family-permutation"),
                DeclarationHandle.Create(Gid + ".integral_kraus_permutation"),
                H("One signed permutation exhausts the family"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Trace preservation says the squared entries, taken across the whole "
                        + "family in any fixed input column, sum to one. Integrality leaves exactly "
                        + "one nonzero entry of magnitude one in each input column.")),
                    Paragraph(Text(
                        "Each operator has the same column sum on every input. The operator "
                        + "carrying the nonzero entry of one column must therefore carry that entry "
                        + "in every column with the same sign. The other operators vanish. "
                        + "Orthogonality of distinct input columns makes the occupied output "
                        + "rows distinct, giving a permutation."))),
                DescribeRole.Theorem))));
}
