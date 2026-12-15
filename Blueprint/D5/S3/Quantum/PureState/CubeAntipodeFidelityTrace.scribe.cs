using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.PureState;

internal sealed class CubeAntipodeFidelityTraceDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/PureState/CubeAntipodeFidelityTrace.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/QuantumGeometry/loning2026cubefidelity");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Trace equations for the cube promises",
        H("Trace equations for the cube promises"),
        Blocks(
            Result("cube-kraus-trace-action", "cubeKraus_actions_eq", "The trace effect fixes the Kraus action",
                "The two sets of four roots force each promised Kraus row into the four-dimensional monomial span. The scaled integer left-inverse identity then fixes the whole coefficient Gram matrix from its trace effect."))));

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
