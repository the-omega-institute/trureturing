using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.VertexConnectivity;

internal sealed class ShapeLEvenDegreeDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeLEvenDegree.";
    private const string DegreeTenPrefix = "D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeLDegreeTen.";
    private const string DegreeTwelvePrefix = "D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeLDegreeTwelve.";
    private const string ProductWitness = "D5/S3/Combinatorics/Graph/VertexConnectivity/ShapeLProduct.exists_product_shapeL";
    private static readonly LibraryNoteRef Paper =
        LibraryNoteRef.Create("D5/L/GraphMetrics/basicpotocnik2026twoedgeorbits");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The minimum vertex connectivity is six at degrees d ≥ 12 with d ≡ 0 or 2 modulo six, "
        + "and at degrees d = 3p + 1 for primes p ≥ 3.",
        H("Vertex connectivity in shape (L) at even degree"),
        Blocks(
            Describe.Lean(DescribeId.Create("even-degree-bound"),
                DeclarationHandle.Create(Prefix + "six_le_vertexConnectivity_of_even_degree"),
                H("The lower bound in residue classes zero and two"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Paper),
                Blocks(
                    Paragraph(Text(
                        "Let d ≥ 12 be congruent to zero or two modulo six. Either residue makes d even. "
                        + "Every finite connected simple d-regular graph of shape (L) under "
                        + "the full automorphism group has vertex connectivity at least six.")),
                    Paragraph(
                        Ref(DegreeTwelvePrefix + "six_le_vertexConnectivity_of_degree_twelve"),
                        Text(" supplies the base case. For d = 2s with s ≥ 7, "
                        + "suppose the connectivity κ is at most five and take a minimum-cut atom of size a. "
                        + "Let r be the crossing degree of an atom vertex and let t be the number of "
                        + "atom neighbors of a boundary vertex. Then ar = κt, 2s = kt with k ≥ 2, "
                        + "and a ≥ 2s + 1 − κ and a ≥ 2s + 1 − r. These imply r ≤ 2.")),
                    Paragraph(Text(
                        "For r = 1, each atom vertex has a unique boundary label. Its odd internal degree "
                        + "2s − 1 gives transitivity on directed internal edges. A vertex stabilizer acts "
                        + "transitively on its internal neighbors and fixes its own label. Since each "
                        + "label appears at most t ≤ s times, these neighbors lie in at least two and at most "
                        + "four equal nonempty fibers of other labels. Their number divides 2s − 1, so it "
                        + "equals three. This contradicts the residue of d modulo six.")),
                    Paragraph(Text(
                        "For r = 2, the bounds force k = 2 and t = s. Summing intersections with a "
                        + "fixed vertex's pair of labels over all other atom vertices gives 2s − 2. "
                        + "The common intersection size on internal edges cannot be zero. Otherwise the "
                        + "2s − 2 internal neighbors avoid the s vertices with one fixed label, "
                        + "although a ≤ 5s/2. The common size is therefore one and every distinct "
                        + "nonneighbor contributes zero. All atom vertices would have distinct label pairs, "
                        + "while the boundary supplies at most ten pairs and a ≥ 2s − 1."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("even-degree-sharpness"),
                DeclarationHandle.Create(Prefix + "exists_even_degree_shapeL"),
                H("Attainment in residue classes zero and two"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Paper),
                Blocks(
                    Paragraph(Text(
                        "For every d ≥ 12 congruent to zero or two modulo six, "
                        + "a finite connected simple d-regular graph of shape (L) attains vertex connectivity six.")),
                    Paragraph(
                        Ref(ProductWitness),
                        Text(" supplies a connected shape (L) witness at s = d/2, with degree 2s "
                        + "and a cut of size six. The lower bound gives equality."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("prime-degree-bound"),
                DeclarationHandle.Create(Prefix + "six_le_vertexConnectivity_of_three_mul_prime_add_one"),
                H("The lower bound at degree three times an odd prime plus one"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Paper),
                Blocks(
                    Paragraph(Text(
                        "For each prime p ≥ 3, every finite connected simple (3p + 1)-regular "
                        + "graph of shape (L) under its full automorphism group has vertex connectivity at least six.")),
                    Paragraph(
                        Ref(DegreeTenPrefix + "six_le_vertexConnectivity_of_degree_ten"),
                        Text(" gives the bound at p = 3. Every prime p ≥ 3 is odd, so the remaining cases "
                        + "have p ≥ 5.")),
                    Paragraph(Text(
                        "For p ≥ 5, a cut of size at most five forces the atom crossing degree "
                        + "to be one or two. With one crossing neighbor, each atom vertex has a unique boundary "
                        + "label. The shared argument for odd internal degree gives equal nonempty neighbor "
                        + "fibers over other labels. At internal degree 3p there are three such fibers, "
                        + "with p neighbors in each. The common "
                        + "fiber size is t = (3p + 1)/2, so p < t < 2p.")),
                    Paragraph(Text(
                        "With five boundary labels, each vertex omits one other label. Among the p neighbors "
                        + "of a fixed vertex in a specified fiber, the omitted labels occur equally often. "
                        + "There are at most three candidates, so primality forces a single omission on that "
                        + "neighbor set. Every omission realized in a fiber therefore occurs at least p times. "
                        + "Since t < 2p, the omission is constant in each fiber. The resulting simple "
                        + "quotient would be cubic on five vertices, contrary to the degree sum formula.")),
                    Paragraph(Text(
                        "With four labels, any two fibers form a p-regular bipartite graph with a "
                        + "side-preserving group transitive on vertices in the left fiber and on the neighbors "
                        + "of a fixed left vertex. Equal-neighborhood classes in the left fiber have a "
                        + "common size dividing both t and p, so each is a singleton. The left vertex "
                        + "stabilizer contains an element of order p whose right projection is nontrivial. "
                        + "On the right it has a single p-cycle. On the left it fixes at least t − p ≥ 2 "
                        + "vertices. Each fixed vertex has p neighbors and fewer than p right vertices "
                        + "lie off the cycle, so its neighborhood is exactly the cycle. This contradicts "
                        + "the singleton equal-neighborhood classes.")),
                    Paragraph(Text(
                        "With two crossing neighbors the counts again give t = (3p + 1)/2. The pair-label "
                        + "obstruction forces all atom vertices to have distinct pairs of boundary labels. "
                        + "The degree forces more than ten atom vertices, while five boundary vertices "
                        + "supply at most ten pairs."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("prime-degree-sharpness"),
                DeclarationHandle.Create(Prefix + "exists_three_mul_prime_add_one_shapeL"),
                H("Attainment at degree three times an odd prime plus one"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Paper),
                Blocks(
                    Paragraph(
                        Ref(ProductWitness),
                        Text(" supplies a connected shape (L) witness at s = (3p + 1)/2, with degree 3p + 1 "
                        + "and a cut of size six. At p = 3 this uses s = 5. The lower bound at this degree "
                        + "gives vertex connectivity exactly six."))),
                DescribeRole.Theorem))));
}
