using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.QuantumDepth;

internal sealed class TwoCallOptimumDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/AURICOmega/QuantumDepth/TwoCallOptimum";

    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/QuantumGeometry/loning2026quantumdepthquery");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Optimal physical measurements for two ordinary calls.", H("Optimal physical measurements for two ordinary calls"), Blocks(
            Describe.Lean(DescribeId.Create("quantum-depth-physical-two-call-upper"),
                DeclarationHandle.Create(Owner + ".physical_two_call_upper"),
                H("Upper bound for a physical two-outcome measurement"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Every normalized pure input and positive effect bounded by the identity obey the full endpoint success bound."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("quantum-depth-physical-two-call-optimal-lines"),
                DeclarationHandle.Create(Owner + ".physical_two_call_optimal_lines"),
                H("The exact pure inputs that attain the bound"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A measurement attains the bound precisely on the projective lines with two nonidentity axes."))),
                DescribeRole.Theorem))));
}
