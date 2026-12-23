using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress;

internal sealed class SharedContrastTransportDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/SharedContrastTransport.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/Convexity/auriclexa2026sharedangularcapacity");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Movement along the six angular cells",
        H("Movement along the six angular cells"),
        Blocks(
            Result("fixed-table-nonnegative", "step_nonneg_iff", "Closed movement interval at one table",
                "The signed change adds mass at three named cells and removes it at the three other cells. Their smallest entries give the exact allowed interval."),
            Result("fixed-table-positive", "step_pos_iff", "Open movement interval at one positive table",
                "If both tables must stay positive, each of the six bounds is strict."),
            Result("free-tables-nonnegative", "movement_attainable", "Movement at fixed marginals",
                "Two tables realize a nonnegative movement exactly when it fits in each of the three involved row masses and each of the three involved column masses. A product fill matches the residual marginals, including zero remaining mass."),
            Result("free-tables-positive", "strict_movement_attainable", "Movement between positive tables",
                "With positive marginal masses, positive endpoint tables realize exactly the nonnegative movements below the marginal bound."))));

    private static DocumentBlock Result(string id, string declaration, string title, string summary) =>
        Describe.Lean(
            DescribeId.Create(id),
            DeclarationHandle.Create(Module + declaration),
            H(title),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromLiterature(Source),
            Blocks(Paragraph(Text(summary))),
            DescribeRole.Theorem);
}
