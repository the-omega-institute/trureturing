using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions.RationalPlanarHarmonics.UniformFrameSampling;

internal sealed class PrefixModelDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The deterministic decoder preserves an assigned label",
        H("The deterministic decoder preserves an assigned label"),
        Blocks(Describe.Lean(
            DescribeId.Create("uniform-frames-prefix-labels"),
            DeclarationHandle.Create("D5/S3/Geometry/UnitQuaternions/RationalPlanarHarmonics/UniformFrameSampling/PrefixModel.decode_persistent"),
            H("Assigned labels persist after an additional frame"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("An already assigned prefix contributes all 64 children to the same label. The pending prefixes supply the new assignments."))),
            DescribeRole.Theorem),
        Describe.Lean(
            DescribeId.Create("uniform-frames-prefix-counts"),
            DeclarationHandle.Create("D5/S3/Geometry/UnitQuaternions/RationalPlanarHarmonics/UniformFrameSampling/PrefixModel.attaining_resolved_count"),
            H("The assigned prefix counts reach their floors"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("The finite bijection sends each assigned prefix to one slot of its label, with the requested floor count of slots at every depth."))),
            DescribeRole.Theorem))));
}
