using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.ProjectiveDepth;

internal sealed class ShortIntegerProbesDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Quantum/AURICOmega/ProjectiveDepth/ShortIntegerProbes";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Fibers of short primitive integer probes", H("Fibers of short primitive integer probes"), Blocks(
            Describe.Lean(DescribeId.Create("primitive-height-low-order"),
                DeclarationHandle.Create(Owner + ".primitive_low_height_common_group"),
                H("Primitive squared heights at most four"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("Such a probe has all coordinates in {-1,0,1}. The finite quaternion classification gives common groups of order three or twelve."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("norm-five-native-fiber"),
                DeclarationHandle.Create(Owner + ".normFive_native_output_fiber_two"),
                H("Two addresses in each height-five output fiber"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text("Every projective output of an elementary address at the probe (2,1,0,0) has exactly two elementary addresses."))),
                DescribeRole.Theorem))));
}
