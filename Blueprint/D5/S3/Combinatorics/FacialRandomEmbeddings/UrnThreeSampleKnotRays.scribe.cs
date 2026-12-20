using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.FacialRandomEmbeddings;
internal sealed class UrnThreeSampleKnotRaysDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The four arithmetic knot rays of the three-sample urn chord",
        H("The four arithmetic knot rays of the three-sample urn chord"), Blocks(
            Describe.Lean(DescribeId.Create("urn-three-sample-all-arithmetic-knot-rays"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/UrnThreeSampleKnotRays.knot_iff_four_rays"),
                H("The urn chord's integer knots lie on exactly four even-unit rays"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Integer descent and a bounded seed check classify all arithmetic knot parameters. The arithmetic classification includes the zero seed. An ambient population supporting three draws has size at least three."))), DescribeRole.Theorem))));
}
