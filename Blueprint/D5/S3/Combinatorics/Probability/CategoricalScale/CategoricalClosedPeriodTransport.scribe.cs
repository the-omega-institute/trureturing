using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Probability.CategoricalScale;
internal sealed class CategoricalClosedPeriodTransportDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "CategoricalClosedPeriodTransport", H("Actual signed boundary period transport"), Blocks(
            Paragraph(Text("If two eventual arithmetic progressions describe the same positive scale law, consecutive sufficiently large multiples identify the same positive subgroup generator. The actual closed-box conductor theorem supplies such progression bounds from the true signed minimal-coordinate face. Consequently equality of all positive bounded feasible scales transports the actual signed period without assuming the faces or the intrinsic coordinates agree.")),
            Describe.Lean(DescribeId.Create("eventual-period-unique"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalClosedPeriodTransport.eventual_period_unique"),
                H("Uniqueness of eventual period"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("When each of two positive periods divides all feasible positive scales and all sufficiently large multiples are feasible, each divides the difference of two consecutive sufficiently large multiples of the other. Thus the two periods are equal."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-closed-period-transport"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/CategoricalScale/CategoricalClosedPeriodTransport.actual_closed_period_transport"),
                H("Actual signed minimal-face period transport"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Two actual surjective intrinsic closed integer boxes with equal positive bounded feasible-scale spectra have the same signed period on their respective actual minimal coordinate faces. This conclusion follows from the exact lattice period and conductor theorem, not from numerical evidence of a semigroup period."))), DescribeRole.Theorem)
        )));
}
