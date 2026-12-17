using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.QuantumDepth;

internal sealed class NoisyOptimumDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/AURICOmega/QuantumDepth/NoisyOptimum";

    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/QuantumGeometry/loning2026quantumdepthquery");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Optimum with redraw and independent replacement.", H("Optimum with redraw and independent replacement"), Blocks(
            Describe.Lean(DescribeId.Create("quantum-depth-pure-common-output"),
                DeclarationHandle.Create(Owner + ".pure_common_output"),
                H("Common density for a normalized pure input"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The common output density of the two signals is the identity divided by sixteen."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("quantum-depth-noisy-two-call-optimum"),
                DeclarationHandle.Create(Owner + ".noisy_two_call_optimum"),
                H("Exact success under the two noise mechanisms"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The ideal advantage is weighted by the probability of reuse and retention of both signals. The same input and measurement attain the optimum."))),
                DescribeRole.Theorem))));
}
