using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.FacialRandomEmbeddings;
internal sealed class TwoCapConditionalAssociationDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Conditional negative dependence in the exchangeable two-cap count law",
        H("Conditional negative dependence in the exchangeable two-cap count law"), Blocks(
            Describe.Lean(DescribeId.Create("diamond-two-cap-condition-two-survivors"),
                DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/TwoCapConditionalAssociation.two_survivor_controls_zero_conditionings"),
                H("The two-survivor condition is the sharp zero-conditioning test"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Among zero-conditionings, the remaining support of two sites is extremal. Conditioning on a positive site leaves at most one additional cap."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("diamond-two-cap-conditional-box-criterion"),
                DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/TwoCapConditionalAssociation.uniform_box_cna_sign_iff"),
                H("An exact four-factor inequality decides the bounded field-box sign"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The two endpoints attain the sharp moment ratio in the abstract capped count law, not in an unrestricted physical embedding sampler."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("diamond-two-cap-conditional-endpoint-ratio"),
                DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/TwoCapConditionalAssociation.endpoint_ratio_optimizer"),
                H("The sharp ratio is realized by a single exact endpoint weight"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The tilted high weight is the lower field divided by the sum of the two fields."))), DescribeRole.Theorem))));
}
