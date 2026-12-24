using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.ProjectiveDepth.NativeGateProbe;

internal sealed class SingleProbeCountDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/AURICOmega/ProjectiveDepth/NativeGateProbe/SingleProbeCount";

    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/QuantumGeometry/loning2026nativegateprobes");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Output counts for one arbitrary real preparation.", H("Output counts for one arbitrary real preparation"), Blocks(
            Describe.Lean(DescribeId.Create("native-gate-probe-real-common-group-distinct-outputs"),
                DeclarationHandle.Create(Owner + ".real_common_group_distinct_outputs"),
                H("Four possible output counts for a real preparation"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Common group orders 1, 2, 3 and 12 give respectively 64, 32, 48 and 12 distinct native address outputs."))),
                DescribeRole.Theorem))));
}
