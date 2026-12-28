using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.ProjectiveVolume;
internal sealed class CFMPFlatSplitCrossWitnessDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "CFMPFlatSplitCrossWitness", H("CFMPFlatSplitCrossWitness exact theorem scope"), Blocks(
            Describe.Lean(DescribeId.Create("cross-numerator-positive"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPFlatSplitCrossWitness.cross_numerator_positive"),
                H("Cross numerator positive"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The exact original-cosine numerator is positive under the adjacent cross-product witness."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("mixed-two-label-cross"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPFlatSplitCrossWitness.mixed_two_label_cross"),
                H("Mixed two label cross"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A mixed two-label adjacent pattern forces the required cross-product inequality."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cross-raw-cos-positive"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPFlatSplitCrossWitness.cross_raw_cos_positive"),
                H("Cross raw cos positive"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The literal cosine is positive under the cross-product witness."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("mixed-two-label-no-pi"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPFlatSplitCrossWitness.mixed_two_label_no_pi"),
                H("Mixed two label no pi"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A mixed two-label split candidate cannot attain the flat negative cosine boundary."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("singleton-raw-formula"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPFlatSplitCrossWitness.singleton_raw_formula"),
                H("Singleton raw formula"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The literal raw cosine on the singleton-opposite chart has the exact rational form."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("singleton-pi-iff"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPFlatSplitCrossWitness.singleton_pi_iff"),
                H("Singleton pi iff"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The singleton-opposite flat threshold is equivalent to the exact inequality."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("singleton-pi-lower"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPFlatSplitCrossWitness.singleton_pi_lower"),
                H("Singleton pi lower"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The singleton threshold is bounded below by seventeen."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("singleton-pi-sharp"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/CFMPFlatSplitCrossWitness.singleton_pi_sharp"),
                H("Singleton pi sharp"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The threshold seventeen is attained at the exact majority coordinate two."))), DescribeRole.Theorem))));
}
