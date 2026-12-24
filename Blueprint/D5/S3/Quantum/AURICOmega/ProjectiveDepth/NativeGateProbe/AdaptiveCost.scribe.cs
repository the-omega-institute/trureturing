using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.ProjectiveDepth.NativeGateProbe;

internal sealed class AdaptiveCostDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/AURICOmega/ProjectiveDepth/NativeGateProbe/AdaptiveCost";

    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/QuantumGeometry/loning2026nativegateprobes");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Optimal native query costs in the identity frame.", H("Optimal native query costs in the identity frame"), Blocks(
            Describe.Lean(DescribeId.Create("native-gate-probe-sharp-two-reading-guess-count"),
                DeclarationHandle.Create(Owner + ".sharp_two_reading_guess_count"),
                H("The best two-reading guess is correct on 48 addresses"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A choice of one representative of each attainable order-three transcript realizes the bound."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("native-gate-probe-sharp-native-cost"),
                DeclarationHandle.Create(Owner + ".sharp_native_cost"),
                H("The worst count is three and the uniform mean is five halves"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Every policy has at least 32 unresolved addresses after two readings. The indicated three preparations attain total cost 160 over all 64 addresses."))),
                DescribeRole.Theorem))));
}
