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
                Blocks(Paragraph(Text("For nonnegative C, mean μ and second moment M, the scalar inequality at two survivors is equivalent to the same inequality for all survivor counts r ≥ 2. Its conditioning interpretation requires support on at most two caps and a positive mass for the event conditioned on."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("diamond-two-cap-conditional-box-criterion"),
                DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/TwoCapConditionalAssociation.uniform_box_cna_sign_iff"),
                H("An exact four-factor inequality decides the bounded field-box sign"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For K ≥ 0 and 0 < l ≤ h, the exact sign inequality for every pair (μ,M) with M ≤ (l+h)μ−lh is equivalent to K(l+h)² ≤ 4C²lh. Endpoint weights attain the sharp moment ratio in the abstract capped count law."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("diamond-two-cap-conditional-endpoint-ratio"),
                DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/TwoCapConditionalAssociation.endpoint_ratio_optimizer"),
                H("The sharp ratio is realized by a single exact endpoint weight"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The tilted high weight is the lower field divided by the sum of the two fields."))), DescribeRole.Theorem))));
}
