using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal;
internal sealed class CFMPRationalAngleWindingDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact winding tests for the CFMP splice",
        H("Exact winding tests for the CFMP splice"),
        Blocks(
            Describe.Lean(DescribeId.Create("exact-winding-certificate"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/CFMPRationalAngleWinding.literal_mixed_surrogate_prefix_angles"),
                H("Exact winding tests for the CFMP splice"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every actual edge class in the connected 160-tetrahedron carrier has a certified surrogate prefix sum above a full turn. The module also proves exact conditional shared-edge upper cutoffs. The continuous geometric reduction and the interior metric are not claimed."))),
                DescribeRole.Theorem))));
}
