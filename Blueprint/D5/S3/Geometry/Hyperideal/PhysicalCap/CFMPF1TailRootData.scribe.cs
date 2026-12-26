using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.PhysicalCap;
internal sealed class CFMPF1TailRootDataDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Literal marked F1 slab root certificate", H("Literal marked F1 slab root certificate"), Blocks(
            Describe.Lean(DescribeId.Create("actual-f1-cut-root-certificate"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPF1TailRootData.actual_f1_cut_root_certificate"),
                H("Actual marked F1 cut-root partition certificate"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The eighteen slab cells are the actual union of the three marked owner rows, using the protected face pairing and row membership. Every occurrence has the correct owner, a marked inner-face parent path to its root, and a root label constant across actual adjacency; opposite-pair roots are distinct. The four full-owner fragments and the ordered cut-root registers are certified from this same partition, including actual cut pairing alignment and distinct left/right edge roots."))), DescribeRole.Theorem))));
}
