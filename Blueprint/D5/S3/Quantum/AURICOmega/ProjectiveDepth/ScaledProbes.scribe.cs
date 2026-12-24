using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.ProjectiveDepth;

internal sealed class ScaledProbesDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/AURICOmega/ProjectiveDepth/ScaledProbes";

    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/QuantumGeometry/loning2026projectivedepth");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Scaling a projective preparation", H("Scaling a projective preparation"), Blocks(
            Describe.Lean(DescribeId.Create("scaled-word-projective-depth"),
                DeclarationHandle.Create(Owner + ".word_probe_success_unscaled"),
                H("A nonzero scalar preserves every attainable decision probability"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source), Blocks(Paragraph(Text("Scalar multiplication commutes with both rotor actions. A nonzero scale can be inverted on the observed projective outputs."))),
                DescribeRole.Theorem))));
}
