using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.ProjectiveDepth.NativeGateProbe;

internal sealed class IntegerSeparationDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/AURICOmega/ProjectiveDepth/NativeGateProbe/IntegerSeparation";

    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/QuantumGeometry/loning2026nativegateprobes");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The smallest primitive integer identifying direction.", H("The smallest primitive integer identifying direction"), Blocks(
            Describe.Lean(DescribeId.Create("native-gate-probe-sharp-identifying-integer-norm"),
                DeclarationHandle.Create(Owner + ".sharp_identifying_integer_norm"),
                H("Squared norm nine is least"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Every integer direction of smaller squared norm has a collision. The primitive direction with coordinates (2,2,1,0) separates all addresses."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("native-gate-probe-rationalunit-overlap"),
                DeclarationHandle.Create(Owner + ".rationalUnit_overlap"),
                H("A bound on the largest absolute overlap"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Distinct outputs from the normalized direction have absolute overlap at most seventeen eighteenths."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("native-gate-probe-rationalunit-overlap-attained"),
                DeclarationHandle.Create(Owner + ".rationalUnit_overlap_attained"),
                H("Attainment of the largest absolute overlap"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A specific pair of distinct addresses attains the overlap bound."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("native-gate-probe-rationalunit-gaps"),
                DeclarationHandle.Create(Owner + ".rationalUnit_gaps"),
                H("Sharp squared fidelity and angular gap"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The greatest squared fidelity is 289/324 and the least angular gap is arccos(17/18). Both extrema are attained."))),
                DescribeRole.Theorem))));
}
