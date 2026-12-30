using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.AngularReadouts;

internal sealed class FixedQueryCosineCollisionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A prescribed finite set of integer queries cannot identify every triple of projective gate keys.",
        H("Fixed-query collisions for triples of cosine gates"),
        Blocks(
            Describe.Lean(DescribeId.Create("fixed-query-cosine-triple-collision"),
                DeclarationHandle.Create("D5/S3/Geometry/AngularReadouts/FixedQueryCosineCollision.fixed_queries_collide"),
                H("Equal-length triples with a fixed-query collision"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Fix a finite set of nonzero integer queries in dimension four and use threshold one eighth in the squared-cosine gate. There are two triples of nonzero integer keys whose six projective directions are distinct. Their keys have a common squared length exceeding any prescribed natural bound. The sums of the three gates agree on every query in the set and differ at another nonzero integer query.")),
                    Paragraph(Text("Give both triples the same large positive first coordinate. Choose the final three coordinates to be the cyclic differences of three coordinate unit vectors in one triple and their negatives in the other. These choices have a common squared length and their sum is zero within each triple.")),
                    Paragraph(Text("For a given integer query, the six gate arguments eventually have the same strict sign. The excluded boundary would express seven as a sum of three rational squares if the first query coordinate were nonzero. With first coordinate zero, the other coordinates give a strictly negative leading term. The finite query set permits a common choice of the large coordinate. When the gates are positive, equality of the square sums follows from cancellation of the linear terms in the last three coordinates. When they vanish, both totals are zero.")),
                    Paragraph(Text("The projective gate independence theorem separates the two totals on nonzero real queries. Continuity after clearing the query norm and homogeneity extend equality on integer queries to equality on real queries. Thus an integer query separates the totals. The finite set in the statement is chosen in advance."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Geometry/AngularReadouts/ProjectiveCosineGates")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/QuadraticForms/LegendreThreeSquares"))
        ]));
}
