using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.QuantumDepth;

internal sealed class ResidueLawDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/AURICOmega/QuantumDepth/ResidueLaw";

    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/QuantumGeometry/loning2026quantumdepthquery");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The residue experiment for two ordinary calls.", H("The residue experiment for two ordinary calls"), Blocks(
            Describe.Lean(DescribeId.Create("quantum-depth-residue-experiment-optimal-probe"),
                DeclarationHandle.Create(Owner + ".residue_experiment_optimal_probe"),
                H("Support of an optimal pure input"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A dephased input attains the likelihood bound precisely when its support is one cell with two nonidentity axes."))),
                DescribeRole.Theorem))));
}
