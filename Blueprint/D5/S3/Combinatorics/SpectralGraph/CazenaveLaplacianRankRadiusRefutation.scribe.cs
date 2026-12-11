using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph;

internal sealed class CazenaveLaplacianRankRadiusRefutationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/SpectralGraph/CazenaveLaplacianRankRadiusRefutation.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Eigenstructure/cazenave2026spectralgraphconjectures");
    private static readonly LibraryNoteRef TableOne =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/cazenave2026spectralgraphconjecturesv2");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A depth-four 27-ary tree refutes Cazenave's Table 1 row 38.",
        H("The Laplacian rank–radius inequality"),
        Blocks(
            Describe.Lean(DescribeId.Create("cazenave-rank-radius-lap-rank"),
                DeclarationHandle.Create(Prefix + "lapRank"), H("Ordinary Laplacian rank"),
                StatementSource.FromAuthor(Disp(RankDefinition())),
                AssessedProvenance.FromLiterature(Source), Blocks(Paragraph(Text(
                    "The real matrix is the ordinary Laplacian D − A."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("op-cazenave2611-rank-radius-claim"), DeclarationHandle.Create(Prefix + "claim"),
                H("Table 1 row 38"), StatementSource.FromAuthor(Disp(Eqn(Call("claim"), Parenthesized(ClaimBody())))),
                AssessedProvenance.FromLiterature(TableOne), Blocks(Paragraph(Text(
                    "Table 1 of arXiv:2611.03879v2 gives “rk(ℒ) ≤ λ₁^(2 + rad)” in row 38, which corresponds to companion identifier 2547129 in the preregistration. Section 1 assumes a finite simple undirected connected graph with at least two vertices. Fin (n + 2) supplies the labels and the order bound. The instance binder supplies decidable adjacency. Index 0 is the largest algebraic adjacency eigenvalue. The radius of a connected finite graph is finite, so toNat gives its ordinary natural-number radius. The left side is ordinary Laplacian rank."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("op-cazenave2611-rank-radius-result"), DeclarationHandle.Create(Prefix + "result"),
                H("Refutation by the labeled word tree"),
                StatementSource.FromAuthor(Disp(Seq(Neg, Sp, Parenthesized(ClaimBody())))),
                AssessedProvenance.FromRepo(Source), Blocks(
                    Paragraph(Text("The vertex set consists of words of length at most four over Fin 27, with each nonempty word joined to its parent. Relabel the 551881 vertices by Fin (551879 + 2). The root reaches every vertex in at most four steps. For the root, choose any depth-four leaf. For a nonroot vertex, choose a depth-four leaf in a different first-letter branch. Signed depth changes by at most one along an edge and gives distance at least four to the chosen leaf. The positive depth weights (729, 243, 54, 9, 1) satisfy the adjacency eigenvector equation with eigenvalue 9. Comparing any eigenvector at a coordinate maximizing its absolute ratio to these weights bounds the absolute value of its eigenvalue by 9.")),
                    Paragraph(Text("The real rank of the ordinary Laplacian is 551880. Connectedness makes its kernel one-dimensional, and rank–nullity gives the rank. The proposed upper bound is 9⁶ = 531441."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(ProblemSlugRef.Create("op-cazenave2611-rank-radius"), ResolutionKind.Refuted)))));

    private static Formula ClaimBody()
    {
        Formula g = V("G");
        Formula left = Seq(Open, Call("lapRank", V("G")), Sp, Colon, Sp, C("Real"), Close);
        Formula radius = DotName(DotName(g, "radius"), "toNat");
        Formula eigenvalue = Qualified("CazenaveRandicSpectralBound", "adjEig", g, D(0));
        Formula power = new Formula.Power(Parenthesized(eigenvalue), Add(D(2), radius));
        Formula bound = new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, power);
        return All("n", C("Nat"), All("G", Call("SimpleGraph", Call("Fin", Add(V("n"), D(2)))),
            Seq(OpenBracket, Call("DecidableRel", DotName(g, "Adj")), CloseBracket, Sp,
                new Formula.Logic(DotName(g, "Connected"), FormulaLogicOperator.Implies, bound))));
    }

    private static Formula RankDefinition() =>
        All("V", C("Type"), Seq(OpenBracket, Call("Fintype", V("V")), CloseBracket, Sp,
            OpenBracket, Call("DecidableEq", V("V")), CloseBracket, Sp,
            All("G", Call("SimpleGraph", V("V")), Seq(
                OpenBracket, Call("DecidableRel", DotName(V("G"), "Adj")), CloseBracket, Sp,
                Eqn(Call("lapRank", V("G")), DotName(App(DotName(V("G"), "lapMatrix"), C("Real")), "rank"))))));

    private static Formula V(string name) => F.Id(name);
    private static Formula C(string name) => new Formula.NamedConstant(FormulaIdentifier.Create(name));
    private static Formula Op(string name) => Seq(Operatorname, Grp(V(name)));
    private static Formula Call(string name, params Formula[] args) => args.Length == 0
        ? Op(name) : App(Op(name), args);
    private static Formula App(Formula value, params Formula[] args) => new Formula.Apply(value, [.. args]);
    private static Formula Qualified(string owner, string name, params Formula[] args) =>
        App(Seq(Op(owner), Dot, Op(name)), args);
    private static Formula Parenthesized(Formula value) => Seq(Open, value, Close);
    private static Formula DotName(Formula value, string name) => Seq(Parenthesized(value), Dot, Op(name));
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Eqn(Formula left, Formula right) => new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula Add(Formula left, Formula right) => Seq(left, Plus, right);
}
