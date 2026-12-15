using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.VertexConnectivity;

internal sealed class DegreeThirteenDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/VertexConnectivity/DegreeThirteen.";
    private static readonly LibraryNoteRef Paper =
        LibraryNoteRef.Create("D5/L/GraphMetrics/basicpotocnik2026twoedgeorbits");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The minimum vertex connectivity of finite connected 13-regular simple graphs "
        + "with at most two edge orbits is twelve.",
        H("Minimum vertex connectivity at degree thirteen"),
        Blocks(
            Paragraph(Text(
                "Bašić and Potočnik ask for the minimum vertex connectivity at prime degrees "
                + "at least thirteen congruent to one modulo six in arXiv:2612.18646v1, §6. "
                + "At degree thirteen, their Corollary 6 gives a lower bound of eleven, and "
                + "their 24-vertex lexicographic product K₆,₆[K₂] gives an upper bound of twelve. "
                + "Their census statement concerns graphs on at most 48 vertices with exactly "
                + "two edge orbits.")),
            Describe.Lean(DescribeId.Create("degree-thirteen-lower-bound"),
                DeclarationHandle.Create(Prefix + "twelve_le_vertexConnectivity"),
                H("Every qualifying graph has connectivity at least twelve"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Paper),
                Blocks(
                    Paragraph(Text(
                        "Suppose a finite connected 13-regular simple graph has at most two unordered "
                        + "edge orbits under its full automorphism group and connectivity at most "
                        + "eleven. The atoms cover the vertices by the prime-degree result. Write "
                        + "a for the size of an atom, m for the number of atoms in its boundary "
                        + "and κ for the connectivity. Boundary factorization gives κ = ma with "
                        + "m at least two. Counting neighbors of a vertex of the atom gives "
                        + "13 ≤ a − 1 + κ. These inequalities force κ to be ten or eleven. "
                        + "Both factors are greater than one, which excludes the prime eleven.")),
                    Paragraph(Text(
                        "At ten the inequalities force m = 2 and a = 5. "
                        + "Edges leaving atoms form a single orbit because an internal atom edge "
                        + "occupies the other orbit. An automorphism taking an edge from the atom "
                        + "to one boundary atom onto an edge from the atom to the other preserves "
                        + "the edge count between the two endpoint atoms, even if it exchanges "
                        + "their roles. The two boundary counts are therefore equal. The sum of "
                        + "degrees over the atom counts each internal edge twice and adds the two "
                        + "equal boundary counts, so it is even. Its value is five times thirteen, "
                        + "a contradiction."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("degree-thirteen-exact-minimum"),
                DeclarationHandle.Create(Prefix + "minimum_vertexConnectivity_degree_thirteen"),
                H("The exact minimum is twelve"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Paper),
                Blocks(Paragraph(Text(
                    "Every finite connected 13-regular simple graph whose full automorphism "
                    + "group has at most two orbits on unordered edges has vertex connectivity "
                    + "at least twelve, for arbitrary finite order. The join of four two-edge "
                    + "matchings on sixteen vertices meets those hypotheses and has a separator "
                    + "of size twelve. The universal lower bound makes its connectivity exactly "
                    + "twelve. This resolves the degree-13 instance of the question in §6."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("basic-potocnik-2026-degree-thirteen-connectivity"),
                    ResolutionKind.Proved)))));
}
