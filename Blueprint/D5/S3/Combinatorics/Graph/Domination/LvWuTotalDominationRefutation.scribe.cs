using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Domination;

internal sealed class LvWuTotalDominationRefutationDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/Domination/LvWuTotalDominationRefutation.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Combinatorics/lvwu2018totaldomination");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An eleven-vertex graph refutes Lv and Wu's fourth-degree total [1,2]-domination conjecture.",
        H("Total [1,2]-domination in four-regular graphs"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("lv-wu-selected-neighbors"),
                DeclarationHandle.Create(Owner + "selectedNeighbors"),
                H("Selected open neighbors"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Intersect the chosen finite vertex set S with the open neighborhood of x."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("lv-wu-total-set"),
                DeclarationHandle.Create(Owner + "IsTotalOneTwoSet"),
                H("Total [1,2]-sets"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("Every vertex, including each member of S, has one or two open neighbors in S."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("lv-wu-common-neighbor-double-count"),
                DeclarationHandle.Create(Owner + "sum_commonNeighbor_card"),
                H("Ordered pair common-neighbor count"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For a finite simple graph and a finite vertex set S, put r(x) equal to the number "
                    + "of selected open neighbors of x. The sum of common-neighbor cardinalities over ordered "
                    + "distinct pairs (p,q) in S equals the sum over all vertices x of r(x)(r(x)−1). "
                    + "Count triples (p,q,x) by the pair of selected vertices and by the common neighbor."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("lv-wu-common-neighbor-order-bound"),
                DeclarationHandle.Create(Owner + "order_bound_of_commonNeighbors"),
                H("Order bound with pairwise common neighbors"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Let the finite graph be d-regular and admit a total [1,2]-set S. "
                    + "Suppose every two distinct members of S have a common open neighbor. With s=|S| and n=|V|, "
                    + "incidence counting gives the sum of r(x) as ds, while r(x) is one or two. "
                    + "The ordered-pair identity yields s(s−1)+2n ≤ 2ds. Completing the square gives "
                    + "8n ≤ (2d+1)²."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("lv-wu-conjecture-two"),
                DeclarationHandle.Create(Owner + "claim"),
                H("Conjecture 2"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("For any 4-regular graph G of order n, the total [1,2]-domination number is less "
                    + "than n (arXiv:1503.04939v1, §5, p. 15). The universal claim ranges over every finite "
                    + "simple graph, represented up to relabeling on Fin n. It requires a finite set S of cardinality "
                    + "less than n satisfying the total-set predicate. The source assigns +∞ when no such set exists."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("lv-wu-eleven-vertex-graph"),
                DeclarationHandle.Create(Owner + "counterexample"),
                H("Eleven-vertex graph"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Use vertices u,v,c₁,c₂,c₃,a₁,a₂,a₃,b₁,b₂,b₃. The edges are uv, ucᵢ, "
                    + "vcᵢ, cᵢaᵢ, cᵢbᵢ, aᵢbᵢ, and all edges within each of the a and b triples. "
                    + "The adjacency rows define a symmetric, loopless graph."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("lv-wu-witness-regular"),
                DeclarationHandle.Create(Owner + "counterexample_regular"),
                H("Degree four"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The open neighbor finset at every vertex has cardinality four. "
                    + "The finite calculation verifies all eleven rows."))), DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("lv-wu-witness-common-neighbors"),
                DeclarationHandle.Create(Owner + "counterexample_commonNeighbors"),
                H("Common open neighbor for every distinct pair"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Each pair of distinct vertices has a common open neighbor, a finite "
                    + "kernel-checked fact. It also gives connectivity by a walk of length two between "
                    + "distinct vertices."))), DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("lv-wu-no-total-set"),
                DeclarationHandle.Create(Owner + "counterexample_no_totalOneTwoSet"),
                H("No total [1,2]-set"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Any total [1,2]-set on the eleven-vertex graph would satisfy the order "
                    + "bound with d=4. This yields 88 ≤ 81, a contradiction. The exclusion applies to every "
                    + "vertex set, including the entire vertex set."))), DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("lv-wu-conjecture-two-refuted"),
                DeclarationHandle.Create(Owner + "result"),
                H("Conjecture 2 is false"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The literal negation of the universal claim follows by instantiating "
                    + "it at the connected four-regular graph on eleven vertices. Its total [1,2]-domination "
                    + "number is +∞ under the source's convention."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("lv-wu-2015-total-domination-conjecture-2"),
                    ResolutionKind.Refuted))), []));
}
