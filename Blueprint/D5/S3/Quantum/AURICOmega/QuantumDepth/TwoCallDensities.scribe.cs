using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.QuantumDepth;

internal sealed class TwoCallDensitiesDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/AURICOmega/QuantumDepth/TwoCallDensities";

    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/QuantumGeometry/loning2026quantumdepthquery");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Output densities under reuse of one sampled word.", H("Output densities under reuse of one sampled word"), Blocks(
            Describe.Lean(DescribeId.Create("quantum-depth-sharedwordoutput-pure-density"),
                DeclarationHandle.Create(Owner + ".sharedWordOutput_pure_density"),
                H("Diagonal output law for a pure input"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The diagonal is the pushforward of the independent residue pair and the squared input amplitudes."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("quantum-depth-physicallongdecision-eq"),
                DeclarationHandle.Create(Owner + ".physicalLongDecision_eq"),
                H("Trace rule for the physical output"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The realized bilateral matrix acts on both registers by its tensor square. After dephasing, the diagonal of the effect gives the conditional measurement probabilities."))),
                DescribeRole.Theorem))));
}
