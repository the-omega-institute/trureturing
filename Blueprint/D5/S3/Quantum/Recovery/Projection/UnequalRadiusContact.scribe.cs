using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.Projection;
internal sealed class UnequalRadiusContactDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "UnequalRadiusContact", H("Unequal-radius literal contact obstructions"), Blocks(
            Describe.Lean(DescribeId.Create("literal-incident-radius-bound"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/UnequalRadiusContact.literal_incident_radius_bound"),
                H("Ordered adjacent contact bounds incident normalized radius"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Five actual literal ordered route pairs and three negative consecutive coefficients yield the strict endpoint gain bound; reciprocal radial comparison forces the explicit incident angular-radius inequality."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("literal-small-normalized-triangle-impossible"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/UnequalRadiusContact.literal_small_normalized_triangle_impossible"),
                H("Two small normalized intermediate gains forbid a positive endpoint"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The actual ordered route product at normalized coefficients contradicts a positive endpoint when both intermediate gains are at most sqrt(t)/2. The global isolated-axis and short-arc geometry is separately proved in the written radius-cap theorem."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("reciprocal-level-chart"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/UnequalRadiusContact.ReciprocalLevelChart"),
                H("Reflected literal reciprocal-level contact chart"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The endpoint and middle squared norms have product delta squared, not necessarily equal norms. Reflected planar coordinates, literal ordered routes, and angular cosine readouts encode the actual local contact."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("literal-reciprocal-level-endpoint-norm-unique"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/UnequalRadiusContact.literal_reciprocal_level_endpoint_norm_unique"),
                H("Reciprocal-level endpoint norm unique at threshold and angle"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Two literal reflected reciprocal-level charts share the same scalar equation because the even and odd Gram determinants cancel via the reciprocal norm product. Strict cosine and fraction comparisons force equal intermediate offset and endpoint norm. The written angular reflection and two-block geometry supply the chart hypotheses."))), DescribeRole.Theorem))));
}
