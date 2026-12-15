using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.PureState;

internal sealed class CubeAntipodeFidelityReadoutDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/PureState/CubeAntipodeFidelityReadout.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/QuantumGeometry/loning2026cubefidelity");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Input-ray detection in the Bloch sphere",
        H("Input-ray detection in the Bloch sphere"),
        Blocks(
            Result("cube-spinor-loss", "fiveKraus_spinorChart_loss", "The exact input-ray detection probability",
                "Use the trace of the normalized pure input projector against the output of the normalized five-copy Dicke density. The four overlap polynomials give the loss in the three squared face-normal coordinates."),
            Result("cube-pole-loss", "fiveKraus_pole_loss", "The chart pole gives the face-normal loss",
                "The pure pole uses the last Dicke coordinate. The same channel gives the loss polynomial evaluated at squared coordinates zero, zero, and one."),
            Result("cube-bloch-coverage", "bloch_faceSquares_covered", "Coverage of the Bloch sphere",
                "Each unit face-normal vector belongs to the chart or is its south pole. The inverse chart recovers the squared coordinates used in the probability formula."))));

    private static DocumentBlock Result(string id, string declaration, string title, string explanation) =>
        Describe.Lean(
            DescribeId.Create(id),
            DeclarationHandle.Create(Module + declaration),
            H(title),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(explanation))),
            DescribeRole.Theorem);
}
