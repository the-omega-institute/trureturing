using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Certificates.Hypergraphs;

internal sealed class CuiWanDongProblem1Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S0/Certificates/Hypergraphs/CuiWanDongProblem1.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/SetFamilies/cui2026dpcolorversus");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An expanded theta hypergraph has Berge girth four and its DP and ordinary coloring counts agree for every k ≥ 2.",
        H("A counterexample to Cui–Wan–Dong Problem 1"),
        Blocks(
            Describe.Lean(DescribeId.Create("cui-wan-dong-problem-1-claim"),
                DeclarationHandle.Create(Prefix + "problem1Claim"),
                H("The published universal assertion"), StatementSource.FromAuthor(ClaimFormula()),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "Problem 1, p. 2, asks whether every hypergraph of finite even girth has strictly fewer DP colorings than ordinary colorings for all integers k above a positive threshold depending on that hypergraph. The domain family of forbidden maps is read as a subset of the hyperedge set, in accordance with the edge-deletion rule and the natural cover in §2.2. The cycle convention requires at least two distinct vertices and two distinct edges, with cyclic incidence. With only the displayed incidence condition, the two positions coincide at length one. The Berge-cycle convention excludes that sequence."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("cui-wan-dong-problem-1-girth"),
                DeclarationHandle.Create(Prefix + "expandedTheta_girth_four"),
                H("Girth of the expanded theta"), StatementSource.FromAuthor(GirthFormula()),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "Use paths s–u–t, s–v–t and s–w–z–t. Each edge on a short path gains its own private leaf. The length-four witness runs through s, u, t, v in that order. Checking intersections of distinct edge pairs excludes length two. Checking pairwise distinct edges and distinct intersection vertices for three consecutive incidences excludes length three. A vertex bijection and an edge bijection identify all seven supports with the supports in the counting proof."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cui-wan-dong-problem-1-count"),
                DeclarationHandle.Create(Prefix + "expandedTheta_dp_eq_proper"),
                H("The natural cover minimizes the count"), StatementSource.FromAuthor(CountFormula()),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "On each edge, fix an anchor coordinate. The forbidden tuples induce partial bijections from the occupied anchor colors to the occupied colors at each coordinate. Extend these by bijections of complements to get a perfect matching. Adding forbidden tuples can only decrease the allowed count.")),
                    Paragraph(Text(
                        "For fixed starting and terminal colors, the two short paths have extension counts a+δ(u,y) and a+δ(v,y), where a=k³−2k. The long path has b−δ(w,y), where b=k²−3k+3. Here y is the terminal color, u, v and w are the images of the starting color under the respective path permutations, and δ is the equality indicator. The disjoint interiors give the product of these factors. Summing over y gives b(ka²+2a+δ(u,v))−(a+δ(u,w))(a+δ(v,w)). For k ≥ 2, a≥0 and b≤a+1 imply by case analysis on the equalities of u, v and w that coincidence attains the minimum in each row.")),
                    Paragraph(Text(
                        "The natural cover has identity transports and attains that coincidence in every row. Its forbidden partial maps are exactly the constant maps on each edge. The cover and coloring bijections use the checked supports and the one-based to zero-based palette equivalence. They preserve allowance and carry the paper's natural cover to the natural cover used in the count."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cui-wan-dong-problem-1-refutation"),
                DeclarationHandle.Create(Prefix + "problem1_refutation"),
                H("Refutation of Problem 1"), StatementSource.FromAuthor(Disp(new Formula.Not(FormulaDsl.Id("problem1Claim")))),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "Apply the proposed universal assertion to the expanded theta and its even girth four. For any threshold N it gives, choose k=max(N,2). The verified equality at that k contradicts strict inequality."))),
                DescribeRole.Theorem)),
        []));

    private static Formula V(string s) => FormulaDsl.Id(s);
    private static Formula Fn(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(V(name))), [.. args]);
    private static Formula Equal(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);

    private static Formula ClaimFormula()
    {
        var h = V("H");
        var k = V("k");
        var n = V("N");
        var nat = Seq(Mathbb, Grp(V("N")));
        return Disp(Seq(Forall, Sp, h, Sp, Colon, Sp, V("Hypergraph"), Comma, Sp,
            Fn("Even", Fn("girth", h)), Sp, Implies, Sp,
            Exists, Sp, n, Sp, Colon, Sp, nat, Comma, Sp,
            new Formula.Relation(D(0), FormulaRelationOperator.LessThan, n), Sp, Land, Sp,
            Open, Forall, Sp, k, Sp, Ge, Sp, n, Comma, Sp,
            new Formula.Relation(Fn("dpCard", h, k), FormulaRelationOperator.LessThan, Fn("properCard", h, k)), Close));
    }

    private static Formula GirthFormula() =>
        Disp(Equal(Fn("girth", V("expandedTheta")), D(4)));

    private static Formula CountFormula()
    {
        var h = V("expandedTheta");
        var k = V("k");
        return Disp(Seq(Forall, Sp, k, Sp, Ge, Sp, D(2), Comma, Sp,
            Equal(Fn("dpCard", h, k), Fn("properCard", h, k))));
    }
}
