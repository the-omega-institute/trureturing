using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.PureState;

internal sealed class CubeAntipodeFidelitySphereDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/PureState/CubeAntipodeFidelitySphere.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/QuantumGeometry/loning2026cubefidelity");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Spherical mean and angular fidelity loss",
        H("Spherical mean and angular fidelity loss"),
        Blocks(
            Result("cube-spherical-mean", "uniform_bloch_fidelity_mean", AssessedProvenance.FromLiterature(Source), "Uniform spherical mean twenty-three twenty-eighths",
                "Use height and azimuth with normalized area measure. The azimuthal integral gives a polynomial in the height, whose integral gives the exact fidelity mean."),
            Result("cube-angular-error", "infidelity_vertex_angular_error", AssessedProvenance.FromRepo(Source), "A uniform angular estimate near every vertex",
                "The loss differs from thirteen twelfths times the squared angle by at most four hundred times the cubed angle for angles between zero and one radian. This bound holds for every unit tangent direction."))));

    private static DocumentBlock Result(string id, string declaration, AssessedProvenance provenance, string title, string explanation) =>
        Describe.Lean(
            DescribeId.Create(id),
            DeclarationHandle.Create(Module + declaration),
            H(title),
            StatementSource.WithoutFormula(),
            provenance,
            Blocks(Paragraph(Text(explanation))),
            DescribeRole.Theorem);
}
