using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.EdgeDivision;

internal sealed class SongHuangRefutationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/EdgeDivision/SongHuangRefutation.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/GraphMetrics/songhuang2023edv");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two trees on seventeen vertices refute the sufficiency in Song–Huang Problem 5.1.",
        H("A singleton branch-exchange orbit with a nontrivial EDV fiber"),
        Blocks(
            Describe.Lean(DescribeId.Create("claim"), DeclarationHandle.Create(Prefix + "claim"),
                H("The quantified published equivalence"),
                StatementSource.FromAuthor(Disp(Biconditional(F.Id("claim"), WholeClaim()))),
                AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text("Problem 5.1, printed page 364 of the journal article, compares " +
                        "DEDV with the singleton isomorphism orbit under branch exchange. Tree n is " +
                        "a simple graph on Fin n together with its IsTree proof. Same T U means " +
                        "existence of an adjacency-preserving vertex bijection. Fin n supplies labels " +
                        "for all finite trees of order n.")),
                    Paragraph(Text("For each unordered edge uv, cut G u v deletes that edge. " +
                        "branch G u v is the vertices reachable from v in the cut graph. " +
                        "branchSize is its cardinality and splitSize is the minimum of the two " +
                        "component orders. edv T i counts actual edges with splitSize equal to i+1, " +
                        "where i ranges over Fin (n/2). DEDV T asserts Same T U for every tree U " +
                        "of the same order with edv U = edv T.")),
                    Paragraph(Text("Step T U chooses distinct anchors u,v and arbitrary finite subsets " +
                        "S,R of adjacent branch roots. Each x in S is adjacent to u and its cut " +
                        "component excludes v. Each y in R satisfies the opposite condition. This " +
                        "is exactly exclusion of the neighbor on the unique anchor-to-anchor path. " +
                        "The sums of component vertex counts agree. All edges ux and vy for " +
                        "selected roots are deleted and all vx and uy are inserted, respectively. " +
                        "The output U is a tree on the same vertices. Both empty subsets are allowed " +
                        "and give the identity. Lean's ReflTransGen allows all finite sequences, " +
                        "including zero steps. The prose of Definition 3.1 and Figure 2 fixes the " +
                        "attachment index in the printed equation (1)."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("result"), DeclarationHandle.Create(Prefix + "result"),
                H("The seventeen-vertex refutation"),
                StatementSource.FromAuthor(Disp(new Formula.Not(F.Id("claim")))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The two trees T and U are given by paths. T has 1-0-2, " +
                        "1-5-6-7-8, 1-9-10-11, 0-3-4, 2-12-13-14-15, 2-16. U has " +
                        "0-1-2, 0-3-4-5-6, 0-7-8-9-10, 1-11, 2-12-13-14, 2-15-16. " +
                        "Following decreasing parent labels proves connection to 0, and " +
                        "nonroot vertices index the edges bijectively. The cut masks and their " +
                        "complements are the actual cut components, proved by parent paths and " +
                        "invariance of membership across surviving edges. Their EDVs both equal " +
                        "(5,4,3,2,0,1,0,1). The middle degree-three vertex in U is adjacent " +
                        "to a leaf, whereas no vertex with that property exists in T.")),
                    Paragraph(Text("The certificate quantifies over the full powersets of eligible " +
                        "roots for each increasing pair of anchors. The masks agree with actual " +
                        "component cardinalities. All balanced choices are empty or one of twenty " +
                        "listed rows. Each row defines an explicit permutation swapping equal " +
                        "path suffixes, whose action on the full adjacency relation is checked. " +
                        "Reversing the anchors preserves the exchanged edge set. Transporting an " +
                        "arbitrary step through a graph isomorphism preserves eligible sets, " +
                        "branch orders and output adjacency. Induction on ReflTransGen proves " +
                        "that every tree reachable from T is isomorphic to T.")),
                    Paragraph(Text("The EDV mate U contradicts DEDV T, so the reverse implication " +
                        "of the full quantified equivalence fails. The proof establishes the " +
                        "singleton orbit for T and the two trees' EDV equality and nonisomorphism. " +
                        "The general family, minimum witness order and global classification " +
                        "are outside the theorem. The earlier equiseparability and plucking " +
                        "polynomial exchange examples are discussed in the source note."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("song-huang-2023-dedv-branch-exchange"), ResolutionKind.Refuted))),
        []));

    private static Formula Biconditional(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Iff, Seq(Open, right, Close));

    private static Formula All(string name, Formula type, Formula body) =>
        Seq(Forall, Sp, Open, F.Id(name), Sp, Colon, Sp, type, Close, Comma, Sp, body);

    private static Formula WholeClaim()
    {
        var n = F.Id("n");
        var t = F.Id("T");
        var u = F.Id("U");
        var tree = Call("Tree", n);
        var reach = Call("ReflTransGen", F.Id("Step"), t, u);
        return All("n", Seq(Mathbb, Grp(F.Id("N"))), All("T", tree,
            Biconditional(Call("DEDV", t), All("U", tree,
                new Formula.Logic(reach, FormulaLogicOperator.Implies, Call("Same", t, u))))));
    }
}
