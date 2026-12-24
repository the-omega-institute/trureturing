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
                Blocks(Paragraph(Text("Over a field F, the affine coordinate a corresponds to the projective point represented by (a,1). Infinity has representative (1,0). These assignments define an equivalence between the affine chart with infinity and the projective line."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("psl2-jordan-triplesign"),
                DeclarationHandle.Create(Prefix + "tripleSign"), H("The determinant character of a triple"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For three points on the projective line over a finite field F, take the integer-valued quadratic character of the cyclic product of the determinants of representative pairs. Rescaling the representatives multiplies that product by a nonzero square."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("psl2-jordan-triplesign-psl"),
                DeclarationHandle.Create(Prefix + "tripleSign_psl"), H("Invariance under PSL₂"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Over a finite field F, every element of PSL₂(F) preserves the determinant character of each ordered projective triple. A determinant-one representative preserves each pair determinant."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("psl2-jordan-triplesign-eq-iff-exists-psl"),
                DeclarationHandle.Create(Prefix + "tripleSign_eq_iff_exists_psl"), H("Transitivity on each class of distinct triples"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Over a finite field F, two ordered triples of pairwise distinct projective points are in the same PSL₂(F) orbit exactly when their determinant characters agree. Once the first two points are sent to infinity and zero, the third coordinates are related by determinant-one diagonal scaling exactly when their ratio is a square."))),
                DescribeRole.Theorem)),
        []));
}
