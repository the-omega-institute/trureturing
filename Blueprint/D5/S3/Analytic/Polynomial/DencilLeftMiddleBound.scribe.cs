using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Polynomial;

internal sealed class DencilLeftMiddleBoundDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Dencil's strict endpoint comparison through x = 3/4.",
        H("Dencil's left and middle interval comparison"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("dencil-left-middle-odd-degree-ge-117"),
                DeclarationHandle.Create("D5/S3/Analytic/Polynomial/DencilLeftMiddleBound."
                    + "endpoint_minimum_left_middle_of_odd_degree_ge_117"),
                H("Strict comparison from degree 117"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "For 0 < t < 1 and odd k ≥ 115, Q(1+t,k+2)(x) is at least "
                    + "Q(1+t,k+2)(−1) on [−1,3/4], with strict inequality for x > −1."))),
                DescribeRole.Theorem),
            Paragraph(Text(
                "The smooth gain after subtracting its removable endpoint value is "
                + "at least (1−t)(x+1)/5000. The two short-arc bounds and the middle-arc "
                + "bound give a positive oscillatory gain everywhere in the interior. "
                + "The positive beta normalizers preserve the comparison.")))));
}
