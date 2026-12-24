using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.PureState;

internal sealed class CubeAntipodeFidelityPolynomialDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/PureState/CubeAntipodeFidelityPolynomial.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/QuantumGeometry/loning2026cubefidelity");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Extrema of the five-copy antipode fidelity",
        H("Extrema of the five-copy antipode fidelity"),
        Blocks(
            Result("cube-vertex-extremum", "infidelity_eq_zero_iff", AssessedProvenance.FromRepo(Source), "Unit fidelity at the eight vertices",
                "On triples summing to one with the second and third coordinates nonnegative, loss is zero exactly when all three coordinates are one third."),
            Result("cube-face-extremum", "infidelity_eq_three_eighths_iff", AssessedProvenance.FromLiterature(Source), "Fidelity five eighths at the face normals",
                "The loss is three eighths exactly when one squared coordinate is one and the other two are zero."))));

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
