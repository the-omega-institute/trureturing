using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.SpectralGraph;

internal sealed class CazenaveRandicRadiusRefutationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/SpectralGraph/CazenaveRandicRadiusRefutation.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Eigenstructure/cazenave2026spectralgraphconjectures");
    private static readonly LibraryNoteRef TableOne =
        LibraryNoteRef.Create("D5/L/LinearAlgebra/cazenave2026spectralgraphconjecturesv2");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A depth-four 27-ary tree refutes Cazenave's Table 1 row 39.",
        H("The Randić–radius inequality"),
        Blocks(
            Describe.Lean(DescribeId.Create("cazenave-randic-radius-tree"),
                DeclarationHandle.Create(Prefix + "finTree"), H("The labeled depth-four word tree"),
                StatementSource.FromAuthor(Disp(TreeDefinition())), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The local graph tree has words of length at most four over Fin 27 for vertices and an edge from each nonempty word to its parent. The local equivalence labelVertices gives a bijection with Fin (551879 + 2). The displayed comap gives the induced labeling."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("cazenave-randic-radius-tree-decidability"),
                DeclarationHandle.Create(Prefix + "finTreeDecidableAdj"), H("Decidable adjacency"),
                StatementSource.FromAuthor(Disp(Seq(Call("finTreeDecidableAdj"), Sp, Colon, Sp,
                    Call("DecidableRel", DotName(Call("finTree"), "Adj"))))),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The SimpleGraph comap instance transports the word tree's decidable adjacency to the labeled graph."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("cazenave-randic-radius-tree-properties"),
                DeclarationHandle.Create(Prefix + "finTree_properties"), H("Tree, radius and adjacency eigenvalue"),
                StatementSource.FromAuthor(Disp(TreeProperties())), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The tree has radius four and largest algebraic adjacency eigenvalue nine."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("op-cazenave2611-randic-radius-claim"), DeclarationHandle.Create(Prefix + "claim"),
                H("Table 1 row 39"), StatementSource.FromAuthor(Disp(Eqn(Call("claim"), Parenthesized(ClaimBody())))),
                AssessedProvenance.FromLiterature(TableOne), Blocks(Paragraph(Text(
                    "Table 1 of arXiv:2611.03879v2 gives “R ≤ λ₁^(1 + rad)” in row 39, which corresponds to companion identifier 1009909 in the preregistration. Section 1 assumes a finite simple undirected connected graph with at least two vertices. Fin (n + 2) supplies the labels and the order bound. The instance binder supplies decidable adjacency. Index 0 is the largest algebraic adjacency eigenvalue. The radius of a connected finite graph is finite, so toNat gives its ordinary natural-number radius. The left side is the Randić sum over unordered edges."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("op-cazenave2611-randic-radius-result"), DeclarationHandle.Create(Prefix + "result"),
                H("Refutation by the labeled word tree"),
                StatementSource.FromAuthor(Disp(Seq(Neg, Sp, Parenthesized(ClaimBody())))),
                AssessedProvenance.FromRepo(Source), Blocks(
                    Paragraph(Text("The vertex set consists of words of length at most four over Fin 27, with each nonempty word joined to its parent. Relabel the 551881 vertices by Fin (551879 + 2). The root reaches every vertex in at most four steps. For the root, choose any depth-four leaf. For a nonroot vertex, choose a depth-four leaf in a different first-letter branch. Signed depth changes by at most one along an edge and gives distance at least four to the chosen leaf. The positive depth weights (729, 243, 54, 9, 1) satisfy the adjacency eigenvector equation with eigenvalue 9. Comparing any eigenvector at a coordinate maximizing its absolute ratio to these weights bounds the absolute value of its eigenvalue by 9.")),
                    Paragraph(Text("Each of the 531441 unordered leaf edges has endpoint degrees 1 and 28. Those edges contribute 531441 / √28. Since √28 < 6 and 6 · 9⁵ < 531441, that contribution exceeds the proposed bound 9⁵."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(ProblemSlugRef.Create("op-cazenave2611-randic-radius"), ResolutionKind.Refuted)))));

    private static Formula TreeDefinition() =>
        Eqn(Parenthesized(Seq(Call("finTree"), Sp, Colon, Sp,
                Call("SimpleGraph", Call("Fin", Add(D(5, 5, 1, 8, 7, 9), D(2)))))),
            App(DotName(Call("tree"), "comap"), DotName(Call("labelVertices"), "symm")));

    private static Formula TreeProperties()
    {
        Formula tree = Call("finTree");
        return new Formula.Logic(DotName(tree, "IsTree"), FormulaLogicOperator.And,
            new Formula.Logic(Eqn(DotName(tree, "radius"), D(4)), FormulaLogicOperator.And,
                Eqn(Qualified("CazenaveRandicSpectralBound", "adjEig", tree, D(0)), D(9))));
    }

    private static Formula ClaimBody()
    {
        Formula g = V("G");
        Formula left = Qualified("CazenaveRandicSpectralBound", "randic", V("G"));
        Formula radius = DotName(DotName(g, "radius"), "toNat");
        Formula eigenvalue = Qualified("CazenaveRandicSpectralBound", "adjEig", g, D(0));
        Formula power = new Formula.Power(Parenthesized(eigenvalue), Add(D(1), radius));
        Formula bound = new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, power);
        return All("n", C("Nat"), All("G", Call("SimpleGraph", Call("Fin", Add(V("n"), D(2)))),
            Seq(OpenBracket, Call("DecidableRel", DotName(g, "Adj")), CloseBracket, Sp,
                new Formula.Logic(DotName(g, "Connected"), FormulaLogicOperator.Implies, bound))));
    }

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
