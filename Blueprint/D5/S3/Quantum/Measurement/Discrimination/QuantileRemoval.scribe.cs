using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Measurement.Discrimination;

internal sealed class QuantileRemovalDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Constructive quantile windows for finite reliability comparison",
        H("Constructive quantile windows for finite reliability comparison"), Blocks(
            Describe.Lean(DescribeId.Create("choose-sorted-window"),
                DeclarationHandle.Create("D5/S3/Quantum/Measurement/Discrimination/QuantileRemoval.choose_sorted_window"),
                H("Call domination supplies a sorted removal window"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The clipped cumulative source masses are the literal extracted weights. They are nonnegative, leave a nonnegative residual, and have the requested total. A crossing threshold at the top window makes its moment equal to the source call plus mass times threshold; the comparison against the requested atom then brackets the moment unless the bottom already overshoots. Continuity and the intermediate value theorem select the window. A separate interpolation result applies on an interval with no interior cutpoints and moments that bracket the target. This supplies the selection step rather than assuming a successful removal. Full iterative Lean composition and the Walsh readout consumer are separate."))), DescribeRole.Theorem))));
}
