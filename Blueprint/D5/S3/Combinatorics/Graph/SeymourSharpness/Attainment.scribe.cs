using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.SeymourSharpness;

internal sealed class SeymourSharpnessAttainmentDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Combinatorics/sadhukhan2026locating");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact attainment of the deficit-weighted Seymour radius",
        H("A decreasing layered graph"),
        Blocks(
            Paragraph(Text("This elementary construction shows that the uniform-deficit hereditary root bound is exactly sharp. It concerns arbitrary roots and permits sinks. It makes no claim about positive minimum outdegree, strong connectivity, the unrestricted minimum-root conjecture, or literature novelty. The related hereditary root bound is discussed by Sadhukhan and Sen, arXiv:2606.30588v2, Theorem 1.3 and Section 4.")),
            Describe.Lean(DescribeId.Create("deficit-attainment"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Graph/SeymourSharpness/Attainment.exists_attainment"),
                H("Every positive deficit and natural distance are attained in one graph"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For every natural c and n with 0<c, there exist a positive natural N, an asymmetric relation R on Fin N, and a root v. Every nonempty subset S has a vertex good for its induced relation, with both neighborhoods and all two-edge intermediate witnesses computed inside S. Every globally bad vertex x satisfies secondDegree(R,x)+c=outDegree(R,x). The root has outDegree(R,v)=c*n. There is a globally good w and an actual R-walk of exact length n from v to w. For every globally good w, every natural k and every R-walk of length k from v to w, n=k. All clauses refer to this same R and root. There is no bound on c, n or N; n=0 and zero-length walks are included.")),
                    Paragraph(Text("ExactSecond(R,x,z) means z differs from x, R(x,z) fails, and some y satisfies R(x,y) and R(y,z). The degrees are the cardinalities of the first and exact second neighborhoods. Good means the first degree is at most the second degree. The construction uses these existing definitions and the existing inductive walk relation.")),
                    Paragraph(Text("For i from 0 through n, level i has c*(n+1-i) vertices. Put every possible edge from level i to level i+1 and no other edges. Each level is nonempty because c is positive. The first neighborhood of a level-i vertex is exactly level i+1, and its exact second neighborhood is exactly level i+2, interpreting levels beyond n as empty. Consequently its degrees are c*(n-i) and c*(n-(i+1)), with natural subtraction. At every i<n their difference is c; level n consists of sinks and precisely the good vertices.")),
                    Paragraph(Text("Any nonempty induced subset has a member of greatest level. That member has no outgoing edge inside the subset and is therefore internally good, regardless of its global goodness. Every edge raises the level by one, so induction on an arbitrary walk gives endpoint level equal to starting level plus length. The uniform-deficit hereditary location theorem supplies an actual walk from a level-zero root to a globally good vertex. The rank identity forces its length to be n; it also gives that length for every walk from this root to any good vertex. A finite equivalence transports the entire relation and its neighborhoods to Fin N; it preserves actual walks and their exact lengths.")),
                    Paragraph(Text("Taking c=1 and n=3 gives a root of outdegree three for which no good endpoint is reachable in zero or one step. Thus the hereditary premise alone does not permit replacing the arbitrary-root outdegree radius by one third of that root's outdegree. The sharper conjecture from minimum-outdegree roots remains a different question."))),
                DescribeRole.Theorem)), []));
}
