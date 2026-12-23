using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.ProjectiveDepth.NativeGateProbe;

internal sealed class ObservationsDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/AURICOmega/ProjectiveDepth/NativeGateProbe/Observations";

    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/QuantumGeometry/loning2026nativegateprobes");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Native projective records for a fixed bilateral address.", H("Native projective records for a fixed bilateral address"), Blocks(
            Describe.Lean(DescribeId.Create("native-gate-probe-first-bucket-size"),
                DeclarationHandle.Create(Owner + ".first_bucket_size"),
                H("The first identity reading has buckets of size eight and four"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The four coordinate-axis results have eight addresses each. The eight trigram results have four."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("native-gate-probe-adaptive-record-count-le"),
                DeclarationHandle.Create(Owner + ".adaptive_record_count_le"),
                H("At most 48 transcripts in two readings"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Each of the twelve first outputs can lead to at most four distinct second outputs under an adaptive policy."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("native-gate-probe-three-readings-injective"),
                DeclarationHandle.Create(Owner + ".three_readings_injective"),
                H("Three specified native preparations separate all addresses"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The third half-turn separates every pair remaining after the identity and the selected order-three input."))),
                DescribeRole.Theorem))));
}
