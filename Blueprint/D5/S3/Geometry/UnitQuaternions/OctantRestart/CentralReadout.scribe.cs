using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions.OctantRestart;

internal sealed class OctantRestartCentralReadoutDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Geometry/UnitQuaternions/OctantRestart/CentralReadout.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/QuantumGeometry/loning2026octantrestart");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Uniqueness of central restart", H("Uniqueness of central restart"), Blocks(
            Result("central-restart-constant", "central_restart_law_iff_constant", "Central restart equality characterizes constant illumination", "For the source's opposite-edge ordering, the central projective map is a centered contraction. Its constant affine Jacobian converts the equality of event probabilities into equality of normalized density integrals. Continuity on the closed triangle and convergence of the iterates to the barycenter force the density to be constant."))));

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
