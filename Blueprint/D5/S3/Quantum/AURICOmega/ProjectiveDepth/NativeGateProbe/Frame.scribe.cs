using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.ProjectiveDepth.NativeGateProbe;

internal sealed class FrameDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/AURICOmega/ProjectiveDepth/NativeGateProbe/Frame";

    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/QuantumGeometry/loning2026nativegateprobes");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Relative preparations for arbitrary first native inputs.", H("Relative preparations for arbitrary first native inputs"), Blocks(
            Describe.Lean(DescribeId.Create("native-gate-probe-native-readout-eq-iff"),
                DeclarationHandle.Create(Owner + ".native_readout_eq_iff"),
                H("Labels represent exactly the actual projective endpoints"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The labels distinguish two addresses precisely when their actual signed quaternion lines differ."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("native-gate-probe-normalize-adaptive-records"),
                DeclarationHandle.Create(Owner + ".normalize_adaptive_records"),
                H("An adaptive policy transports through the first reading"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Right multiplication and conjugation permute both native records and fixed addresses, sending the first preparation to the identity."))),
                DescribeRole.Theorem))));
}
