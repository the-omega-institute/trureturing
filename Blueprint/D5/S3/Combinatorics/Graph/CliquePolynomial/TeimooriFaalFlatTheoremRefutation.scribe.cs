using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.CliquePolynomial;

internal sealed class TeimooriFaalFlatTheoremRefutationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/CliquePolynomial/TeimooriFaalFlatTheoremRefutation.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/GraphInvariants/teimoorifaal2021flat");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two octahedra sharing one vertex form a connected flat K₄-free graph whose clique polynomial has a nonreal zero.",
        H("A glued-octahedron counterexample to Theorem 3.3"),
        Blocks(
            Describe.Lean(DescribeId.Create("flat-theorem-claim"), DeclarationHandle.Create(Prefix + "claim"),
                H("Theorem 3.3 of On Clique Roots of Flat Graphs"),
                StatementSource.FromAuthor(Disp(new Formula.Logic(
                    F.Id("claim"), FormulaLogicOperator.Iff, Parens(ClaimBody())))),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "Theorem 3.3 on page 5 asserts that every finite simple K₄-free flat graph has only clique roots. "
                    + "Definition 2.2 calls a graph flat when every edge belongs to at most two triangles. "
                    + "Equation (1) counts cliques by size, including one empty clique. "
                    + "The paper calls a real zero a clique root, so the claim requires every complex zero to have imaginary part zero. "
                    + "The theorem permits disconnected graphs. Question 4.1 on page 6 asks for an algorithmic proof of it."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("flat-theorem-refutation"), DeclarationHandle.Create(Prefix + "result"),
                H("Two octahedra sharing a vertex"),
                StatementSource.FromAuthor(Disp(new Formula.Not(F.Id("claim")))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Take complete tripartite graphs with parts {0,1}, {2,3}, {4,5} and {0,6}, {7,8}, {9,10}. "
                        + "They share vertex 0 and their union is connected. Every clique of size at least two lies in one copy. "
                        + "For each edge, the two vertices in the third part of its copy complete exactly two triangles. "
                        + "The clique counts in sizes zero through three are 1, 11, 24, and 16. The three parts preclude larger cliques.")),
                    Paragraph(Text(
                        "The cubic discriminant is −1664. A real splitting would express it as a square, so the clique polynomial has a nonreal complex zero. "
                        + "This refutes Theorem 3.3 even under connectedness and rules out a sound algorithmic proof as asked for in Question 4.1. "
                        + "The shared vertex is a cut vertex. Its neighborhood consists of two disjoint four-cycles, which the partition in the paper's proof omits.")),
                    Paragraph(Text(
                        "Direct clique counts also give smaller counterexamples. A triangle and an isolated vertex give the coefficients (1, 4, 3, 1) and discriminant −31 on four vertices. "
                        + "Two disjoint triangles give (1, 6, 6, 2) and −108 on six vertices, with no isolated vertices. "
                        + "An octahedron with a pendant edge gives (1, 7, 13, 8) and −107 on seven vertices. It is connected and the pendant edge lies in zero triangles. "
                        + "An octahedron and a triangle sharing one vertex give (1, 8, 15, 9) and −279 on eight vertices. It is connected with one triangle on each edge of the added triangle and two on each octahedron edge. "
                        + "The Lean declaration uses the eleven-vertex witness."))),
                DescribeRole.Theorem)), []));

    private static Formula ClaimBody()
    {
        var v = F.Id("V");
        var g = F.Id("G");
        var z = F.Id("z");
        var zero = new Formula.Relation(
            Call("Polynomial.aeval", z, Call("cliquePoly", g)), FormulaRelationOperator.Equal, D(0));
        var real = new Formula.Relation(Call("Complex.im", z), FormulaRelationOperator.Equal, D(0));
        var allZeros = All(z, Seq(Mathbb, Grp(F.Id("C"))), Implies(zero, real));
        var graphCondition = Implies(Call("SimpleGraph.CliqueFree", g, D(4)),
            Implies(Call("IsFlat", g), allZeros));
        return All(v, F.Id("Type"), Seq(
            Instance(Call("Fintype", v)),
            Instance(Call("DecidableEq", v)),
            All(g, Call("SimpleGraph", v), Seq(
                Instance(Call("DecidableRel", Qualified("G.Adj"))), graphCondition))));
    }

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.Apply(Seq(Operatorname, Grp(Qualified(name))), [.. arguments]);

    private static Formula Qualified(string name)
    {
        var parts = new System.Collections.Generic.List<Formula>();
        foreach (var part in name.Split('.'))
        {
            if (parts.Count != 0) parts.Add(Dot);
            parts.Add(F.Id(part));
        }
        return Seq([.. parts]);
    }

    private static Formula Parens(Formula value) => Seq(Open, value, Close);
    private static Formula Instance(Formula value) => Seq(OpenBracket, value, CloseBracket, Sp);
    private static Formula All(Formula name, Formula type, Formula body) =>
        Seq(Forall, Sp, Parens(Seq(name, Sp, Colon, Sp, type)), Comma, Sp, body);
    private static Formula Implies(Formula premise, Formula conclusion) =>
        new Formula.Logic(Parens(premise), FormulaLogicOperator.Implies, Parens(conclusion));
}
