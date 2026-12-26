using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.FourierCircuit;
internal sealed class MatchedParityCompletionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Complementary signed matching of a third null axis",
        H("Complementary signed matching of a third null axis"), Blocks(
            Describe.Lean(DescribeId.Create("mub-third-axis-parity"), DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/MatchedParityCompletion.third_axis_automatic"),
                H("Original exact two-dimensional orthogonal-axis complement"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The preserved six-real statement proves that a vector orthogonal to two nonzero orthogonal plane axes is zero. The actual common signed matching theorem directly consumes this original statement."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("common-signed-match-third-axis"), DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/MatchedParityCompletion.common_signed_match_third_axis"),
                H("Two orthogonal axes of the same signed parity force the complementary parity"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("With a common signed double transposition, equal eigenvalue, nonzero first coordinates and orthogonality, the two axes span the matching eigenspace. Every vector orthogonal to both carries the opposite eigenvalue."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-born-third-axis"), DeclarationHandle.Create("D5/S3/Quantum/FourierCircuit/MatchedParityCompletion.actual_born_third_axis"),
                H("Matching Born cofactors and equal first ratios force the third orthogonal axis into the opposite parity"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Apply the existing physical Born matching theorem with full rank, normalized spinors, strict paired bounds, matched cofactors and orthogonality. The additional ratio equality identifies the two eigenvalues without selecting a site sign gauge. A third vector orthogonal to both has the opposite signed parity. These are conditional chart constraints."))), DescribeRole.Theorem))));
}
