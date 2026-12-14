using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions.OctantRestart;

internal sealed class OctantRestartContinuousReadoutDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Geometry/UnitQuaternions/OctantRestart/ContinuousReadout.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/QuantumGeometry/loning2026octantrestart");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Corner returns under continuous illumination", H("Corner returns under continuous illumination"), Blocks(
            Result("continuous-corner-mass", "held_corner_mass_scaled", "The scaled mass tends to the density at the corner", "The retained caps shrink to the marked vertex. Continuity bounds the error uniformly on each cap, and similarity gives the exact area factor."),
            Result("continuous-corner-tv", "continuous_corner_variation_tendsto_one", "Variation tends to one", "A sufficiently small fixed local cap has arbitrarily little fresh mass. The conditional mass of that same cap tends to one by the ratio of successive retained cell masses."))));

    private static DocumentBlock Result(string id, string declaration, string title, string content) =>
        Describe.Lean(
            DescribeId.Create(id),
            DeclarationHandle.Create(Owner + declaration),
            H(title),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromLiterature(Source),
            Blocks(Paragraph(Text(content))),
            DescribeRole.Theorem);
}
