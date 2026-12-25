using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.FacialRandomEmbeddings;
internal sealed class MarkObservationCoefficientDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "MarkObservationCoefficient",
        H("MarkObservationCoefficient"), Blocks(
            Describe.Lean(DescribeId.Create("observed-polynomial-factor"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/MarkObservationCoefficient.observedPolynomial_factor"),
                H("Actual positional excess polynomial"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The literal per-position support polynomial factors into cap, positive-through and zero-through inventories."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("observed-polynomial-card"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/MarkObservationCoefficient.observedPolynomial_card"),
                H("Actual observed fibre coefficient"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A coefficient of the per-position polynomial counts the original pinned physical raw words in the specified literal positive-mark support fibre."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-observation-count"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/MarkObservationCoefficient.actual_observation_count"),
                H("Actual observation count"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The cap and positive-mark support cardinalities give the exact fixed-excess actual raw-word count."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-incompatible-observation-empty"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/MarkObservationCoefficient.actual_incompatible_observation_empty"),
                H("Incompatible observation empty"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A pinned physical mark-support observation intersecting its cap mask has no raw words."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-observation-likelihood"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/MarkObservationCoefficient.actual_observation_likelihood"),
                H("Actual conditional mark likelihood"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("In a nonempty fixed-excess mask fibre the literal positive-support probability is the exact scaled polynomial coefficient, including zero for incompatibility."))), DescribeRole.Theorem))));
}
