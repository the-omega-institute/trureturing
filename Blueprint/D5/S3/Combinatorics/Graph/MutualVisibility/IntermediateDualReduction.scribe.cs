using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.MutualVisibility;

internal sealed class IntermediateDualReductionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/MutualVisibility/IntermediateDualReduction";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/SetFamilies/cicerone2026faultvisibility");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Satisfiability reduces to existence of a fault-tolerant dual set in a graph of diameter two.",
        H("Intermediate-fault dual visibility"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("cicerone-dual-shortest"),
                DeclarationHandle.Create(Module + ".DualShortest"),
                H("The dual shortest-path condition"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("For every distinct nonadjacent pair with both endpoints selected or both unselected, there must be k + 1 internally vertex-disjoint shortest paths in the original graph. All their internal vertices must be outside the selection. This is Definition 2.2(iii) of Cicerone."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("intermediate-dual-constructor"),
                DeclarationHandle.Create(Module + ".constructor_correct"),
                H("The graph construction and its size"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Take n ≥ 3 variables and a list of m clauses, each with exactly three literals on distinct variables. Repeated clauses and the empty list are allowed. Put u = n + 10, d = m(n + 13) + n + 20, D = 2d − 1, and p = d − n − 8.")),
                    Paragraph(Text("Build H from one complementary literal pair per variable and a triangle per clause. Join each triangle vertex to each of the clause’s literals. Add u helper vertices per clause, each joined to the three triangle vertices and the three literals. Attach p private leaves to each triangle vertex and enough private leaves to each literal to give it degree d. Add D + 2 isolated vertices and take G to be the complement of H.")),
                    Paragraph(Text("The isolated vertices in H give a common neighbor in G for each distinct nonadjacent pair. The complementary literal pairs supply nonedges, so G is connected and has diameter exactly two. For any selection and fault level, the shortest-path condition at a nonedge is equivalent to having at least one more available common neighbor than the fault level. With N vertices the minimum and maximum numbers of internally disjoint original shortest paths at nonedges are k = N − D − 1 = N − 2d and N − d − 1. They are attained at a complementary literal pair and a literal with a private leaf, respectively, and 1 ≤ k < N − d − 1.")),
                    Paragraph(Text("An edge of H with both endpoints in the same membership class must have at most D vertices in the union of its two H-neighborhoods and the selection. A complementary pair has 2d vertices in its neighborhood union, forcing exactly one selected literal per variable. A clause edge has 2d − n vertices in its union. If the induced assignment falsifies that clause, the triangle has a same-class edge and its union misses all n selected literals, violating the bound.")),
                    Paragraph(Text("Conversely, select only the literals made true by a satisfying assignment. Every complementary pair is split and every clause edge already has a selected literal in its union. A triangle-to-literal edge has at least u common H-neighbors. On each other edge one endpoint has H-degree at most six. The degree and intersection bounds give the required inequality on these edges.")),
                    Paragraph(Text("The exact count satisfies N + 2mu + 6m = 2nd + 3mp + D + 2, and N is at most 4(n + m + 20)³. With unary headers consisting of N and k ones each followed by a zero and a full row-major adjacency matrix, the prescribed bit length N + 1 + k + 1 + N² is at most 36(n + m + 20)⁶."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("encoded-exact-three-dual"),
                DeclarationHandle.Create(Module + ".ExactThree.encoded_exact_three_iff_dual"),
                H("Exact-three CNF words"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The source word starts with the unary clause count. Each clause encodes its unary length, then its literals in order. Each literal begins with its sign bit, one for positive, followed by its unary variable index. Each unary numeral ends in a zero.")),
                    Paragraph(Text("The word is in the satisfiable exact-three language exactly when it encodes a well-formed clause list whose constructed graph has a dual set at its prescribed fault level. Preserve the original clause and slot order and append one all-negative clause on three fresh variables. Extending an assignment by setting these variables false satisfies the appended clause, and restricting a graph-derived assignment satisfies the original list. The appended clause also gives the empty formula a valid constructor input."))),
                DescribeRole.Theorem))));
}
