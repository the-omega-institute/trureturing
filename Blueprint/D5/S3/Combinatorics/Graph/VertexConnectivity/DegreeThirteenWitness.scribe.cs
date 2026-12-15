using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.VertexConnectivity;

internal sealed class DegreeThirteenWitnessDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/VertexConnectivity/DegreeThirteenWitness.";
    private static readonly LibraryNoteRef Paper =
        LibraryNoteRef.Create("D5/L/GraphMetrics/basicpotocnik2026twoedgeorbits");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A 16-vertex connected 13-regular graph with at most two edge orbits has a 12-vertex cut.",
        H("A degree-13 graph attaining connectivity twelve"),
        Blocks(
            Describe.Lean(DescribeId.Create("matching-join"),
                DeclarationHandle.Create(Prefix + "matchingJoin"), H("Joins of two-edge matchings"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Paper),
                Blocks(Paragraph(Text(
                    "For a natural number t, the vertices are triples in Fin t × Fin 2 × Fin 2 "
                    + "indexing a part, a matching edge in that part, and an endpoint of that edge. "
                    + "Two vertices are adjacent if they lie in different parts or are opposite "
                    + "endpoints of the same matching edge in one part."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("matching-join-degree"),
                DeclarationHandle.Create(Prefix + "matchingJoin_degree"), H("Degree of a matching join"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Paper),
                Blocks(Paragraph(Text(
                    "Every vertex has degree 4 * t − 3. It has one neighbor in its own part "
                    + "and four in each other part."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matching-join-connected"),
                DeclarationHandle.Create(Prefix + "matchingJoin_connected"), H("Connectedness of a matching join"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Paper),
                Blocks(Paragraph(Text(
                    "For 2 ≤ t, the graph is connected. Vertices in different parts are adjacent, "
                    + "and vertices in the same part can reach each other through another part."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matching-join-connectivity"),
                DeclarationHandle.Create(Prefix + "matchingJoin_connectivity"), H("Vertex connectivity of a matching join"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Paper),
                Blocks(Paragraph(Text(
                    "For 2 ≤ t, the vertex connectivity is exactly 4 * t − 4. Deleting all but "
                    + "one part leaves two disjoint edges. Any smaller deletion leaves at least "
                    + "five vertices across at least two parts, and the edges between those "
                    + "parts keep the surviving graph connected."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matching-join-edge-orbits"),
                DeclarationHandle.Create(Prefix + "matchingJoin_edgeOrbitCover"),
                H("Two edge representatives for a matching join"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Paper),
                Blocks(Paragraph(Text(
                    "Choose distinct parts p₀ and p₁. Every unordered edge is the image under "
                    + "a graph automorphism of the representative matching edge in p₀ or the "
                    + "representative edge joining p₀ and p₁. The automorphisms permute parts, "
                    + "matching edges within each part, and endpoints within each matching edge."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("four-matching-join"),
                DeclarationHandle.Create(Prefix + "graph"), H("The join of four two-edge matchings"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Paper),
                Blocks(
                    Paragraph(Text(
                        "The witness specializes MatchingJoin.matchingJoin to t = 4 and numbers the "
                        + "vertices in Fin 16 by 4 * part + 2 * matching + endpoint. The generic "
                        + "connectivity formula gives vertex connectivity twelve.")),
                    Paragraph(Text(
                        "Take four parts, each consisting of two disjoint edges, and add every edge "
                        + "between distinct parts. Each vertex has one neighbor in its part and twelve "
                        + "outside it. Distinct parts are completely joined, so the graph is connected. "
                        + "This is the repository's 16-vertex witness for the question of Bašić and "
                        + "Potočnik, arXiv:2612.18646v1, §6."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("two-orbit-cover"),
                DeclarationHandle.Create(Prefix + "atMostTwoEdgeOrbits"), H("Two edge representatives suffice"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Paper),
                Blocks(Paragraph(Text(
                    "Use one matching edge and one edge between distinct parts as representatives. "
                    + "Permuting parts, permuting matching edges inside each part and swapping their "
                    + "endpoints gives graph automorphisms. They carry a representative of the "
                    + "appropriate type to any given unordered edge."))), DescribeRole.Lemma),
            Describe.Lean(DescribeId.Create("twelve-vertex-cut"),
                DeclarationHandle.Create(Prefix + "connectivity_le_twelve"), H("A separator of size twelve"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Paper),
                Blocks(Paragraph(Text(
                    "Delete three whole parts. Four vertices survive, and the two matching edges "
                    + "lie in different connected components. This gives the upper bound of twelve."))),
                DescribeRole.Lemma))));
}
