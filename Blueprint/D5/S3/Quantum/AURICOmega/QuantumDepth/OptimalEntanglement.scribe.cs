using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.QuantumDepth;

internal sealed class OptimalEntanglementDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/AURICOmega/QuantumDepth/OptimalEntanglement";

    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/QuantumGeometry/loning2026quantumdepthquery");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Entanglement and exact success at depth two.", H("Entanglement and exact success at depth two"), Blocks(
            Describe.Lean(DescribeId.Create("quantum-depth-optimal-pure-input-entanglement"),
                DeclarationHandle.Create(Owner + ".optimal_pure_input_entanglement"),
                H("Optimal pure inputs have Schmidt rank four"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Every optimal pure input reduces on its first register to the identity divided by four."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("quantum-depth-exact-depth-two"),
                DeclarationHandle.Create(Owner + ".exact_depth_two"),
                H("Seven eighths at depth two"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A measurement with one of the nine optimal input lines attains seven eighths at depth two."))),
                DescribeRole.Theorem))));
}
