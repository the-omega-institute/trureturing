using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.CayleyGraphs.PSL2Jordan;

internal sealed class ProjectiveActionDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/ProjectiveAction.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Projective coordinates and triples", H("Projective coordinates and triples"),
        Blocks(
            Describe.Lean(DescribeId.Create("psl2-jordan-coordinateequiv"),
                DeclarationHandle.Create(Prefix + "coordinateEquiv"), H("Affine coordinates and infinity"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The point with affine coordinate a has representative (a,1). The extra point has representative (1,0). In these coordinates the upper transvection adds its parameter and fixes infinity."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("psl2-jordan-triplesign"),
                DeclarationHandle.Create(Prefix + "tripleSign"), H("The determinant character of a triple"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Rescaling the three representatives multiplies the product of cyclic determinants by a square, so the quadratic character descends to projective points."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("psl2-jordan-triplesign-psl"),
                DeclarationHandle.Create(Prefix + "tripleSign_psl"), H("Invariance under PSL₂"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Determinant-one transformations preserve every pair determinant and thus preserve the projective triple character."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("psl2-jordan-triplesign-eq-iff-exists-psl"),
                DeclarationHandle.Create(Prefix + "tripleSign_eq_iff_exists_psl"), H("Transitivity on each class of distinct triples"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Two ordered triples of pairwise distinct projective points are in the same PSL₂ orbit exactly when their determinant characters agree. Normalize the first two points to infinity and zero. The two third coordinates differ by a square precisely when the diagonal determinant-one action can identify them."))),
                DescribeRole.Theorem)),
        []));
}
