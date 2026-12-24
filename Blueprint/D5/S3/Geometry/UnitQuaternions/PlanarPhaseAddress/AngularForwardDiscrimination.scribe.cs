using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress;

internal sealed class AngularForwardDiscriminationDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/AngularForwardDiscrimination.actual_optimal_forward_discrimination";
    private static readonly LibraryNoteRef Manuscript =
        LibraryNoteRef.Create("D5/L/ContinuousObservables/auriclexa2026angularprimejump");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Masked angular forward-query discrimination",
        H("Masked angular forward-query discrimination"),
        Blocks(Describe.Lean(
            DescribeId.Create("actual-optimal-four-angular-queries"),
            DeclarationHandle.Create(Gid),
            H("Four forward calls attain the exact optimum"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromLiterature(Manuscript),
            Blocks(Paragraph(Text("The same uniform quarter-turn mask is used throughout a trial. The averaged moments of all forward protocols through three queries agree. At four queries one pair of endpoint coefficients can distinguish the preparations. With equal priors, the optimum is one half plus one quarter of the absolute fourth-moment difference. A normalized equal-arm forward circuit and phase-aligned binary readout attain it."))),
            DescribeRole.Theorem))));
}
