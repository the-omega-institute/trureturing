using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.SeymourSharpness;

internal sealed class OddReverseCapacityDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Combinatorics/guokangzwaneveld2026seymourtight");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A reverse exact second-neighborhood capacity endpoint in odd regular degree forces strict forward excess at an actual predecessor.",
        H("Odd reverse capacity endpoints"),
        Blocks(
            Describe.Lean(DescribeId.Create("odd-reverse-capacity"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Graph/SeymourSharpness/OddReverseCapacity.odd_reverse_capacity"),
                H("Strict excess at a predecessor"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Let V be any finite type, R an asymmetric relation on V, and h a natural number at least one. Set k=2h+1. Suppose every vertex has first outdegree k and first indegree k. If a vertex v has reverse exact second degree h+1, then there exists s with R(s,v) and forward exact second degree strictly greater than k. ExactSecond(R,x,z) means z!=x, not R(x,z), and the existence of y with R(x,y) and R(y,z). All degrees, paths and the predecessor in the conclusion use this same R; the reverse relation is exactly its argument swap.")),
                    Paragraph(Text("The carrier can be empty, in which case there is no selected root. There is no graph-order cutoff, connectivity, transitivity, composition or forward second-degree premise. The conclusion gives a predecessor of the specified root, rather than an unconstrained vertex. It asserts a strict inequality, rather than only the Seymour inequality. This is the odd reverse capacity endpoint obstruction; it is not the full converse-invariance conjecture in Section 8 of Guo, Kang and Zwaneveld, and it makes no assertion about degree four.")),
                    Paragraph(Text("Put S=N-(v) and U=N2-(v). Every edge entering S begins in S or U. The set S has 2h+1 elements and U has h+1. Thus every vertex in S has at least h incoming neighbors within S. Asymmetry bounds twice the total internal arc count by |S|(|S|-1). Equality is forced. Every internal indegree and outdegree is h, every pair of distinct vertices in S is adjacent in one direction, and every vertex of U points to every vertex of S. This is equality in a capacity bound for the actual relation.")),
                    Paragraph(Text("Assume every s in S has forward exact second degree at most k. Write O=N+(v) and Q_s=N+(s) outside S. The set Q_s has h+1 elements and contains v. The regular tournament on S contributes h internal exact second neighbors of s, by Guo, Kang and Zwaneveld's Lemma 2.2. Every vertex of O outside Q_s is another exact second neighbor through v. These two sets are disjoint. The degree bound forces them to exhaust the exact second neighborhood and forces Q_s outside {v} to lie in O. Consequently every first or exact second neighbor of s outside S lies in {v} union O.")),
                    Paragraph(Text("Choose t in Q_s outside {v}; h>=1 guarantees that this set is nonempty. Then t lies in O, outside both S and U. Every outneighbor of t is reached from s in two steps, cannot lie in S by the saturated incoming structure, and hence lies in {v} union O. Asymmetry excludes v and t. Thus all k outneighbors of t would lie in O outside {t}, a set of size k-1, which is impossible.")),
                    Paragraph(Text("The internal arc bound and regular tournament proof use relation/filter adaptations of Tyler B. Hughes's Apache-2.0 Lean suppliers at revision 67ecfee75947bed15c546b46633d8f12f3a05b07. They introduce no additional graph or degree definitions. A ten-vertex model illustrates the hypotheses: alternate two directed triangles and two independent pairs around a directed four-cycle, placing all cross edges from each block to the next. Every first in- and outdegree is three. A vertex in an independent pair has reverse exact second degree two, while each of its predecessors in the preceding triangle has forward exact second degree four."))),
                DescribeRole.Theorem)), []));
}
