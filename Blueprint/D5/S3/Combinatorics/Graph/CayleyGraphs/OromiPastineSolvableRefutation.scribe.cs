using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.CayleyGraphs;

internal sealed class OromiPastineSolvableRefutationDocument : IScribeDocumentDefinition
{
    private const string Prefix =
        "D5/S3/Combinatorics/Graph/CayleyGraphs/OromiPastineSolvableRefutation.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/GraphInvariants/oromipastine2026cddr");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A connected Cayley graph on 96 vertices over the solvable group S₄ × C₄ is 1-CDDR and fails CDDR.",
        H("A solvable Cayley graph with noncommuting distance matrices"),
        Blocks(
            Node("cayley", "The source's Cayley graph", CayleyFormula(),
                "For a group G and subset S, pull the Mathlib Cayley graph back along inversion. "
                    + "For an inverse-closed set excluding the identity, this gives exactly the "
                    + "adjacency yx⁻¹ ∈ S from §1 of arXiv:2606.14538v1.",
                DescribeRole.Definition),
            Node("distanceMatrix", "Exact-distance matrices", MatrixFormula(),
                "For each natural index i and simple graph H on a vertex type V, Dᵢ(H) is "
                    + "the integer matrix indexed by V with the indicated zero-one entries. "
                    + "The distance is Mathlib's shortest-walk distance. On a connected graph, "
                    + "a product entry counts vertices at the two prescribed distances.",
                DescribeRole.Definition),
            Node("claim", "The solvable-group conjecture", IffOf(F.Id("claim"), Implication()),
                "Section 9 asks whether 1-CDDR implies CDDR for every Cayley graph on a "
                    + "finite solvable group. The closure condition means S generates G. "
                    + "Inverse closure and exclusion of the identity give the simple undirected "
                    + "Cayley graph of the paper. The paper's intersection-size formulation uses "
                    + "positive indices up to the diameter. The equivalent matrix formulation in "
                    + "Definition 7.1 includes index zero, and Section 2 includes the identity "
                    + "matrix A₀ in the CDDR family. Lean quantifies over all natural indices, "
                    + "with zero matrices above the diameter of the connected Cayley graph. "
                    + "[Definition 7.1](https://arxiv.org/html/2606.14538v1#S7.Thmtheorem1.p2.1) · "
                    + "[Section 2](https://arxiv.org/html/2606.14538v1#S2.p4.1)",
                DescribeRole.Definition),
            Node("result", "The 96-vertex counterexample", new Formula.Not(Paren(Implication())),
                "Use the group of permutations of four letters times the additive group of ZMod 4. "
                    + "The generators at cyclic coordinate 2 have image strings 0213, 1230, 2310, "
                    + "3012, 3120 and 3201. The remaining generators are 1032 at coordinates "
                    + "1 and 3 and 3210 at coordinates 0, 1 and 3. Mathlib gives solvability of "
                    + "the permutation factor and the cyclic factor is abelian. The distance "
                    + "certificate checks the label at the identity, the bound across edges, and "
                    + "a descending step at every positive label. It yields connectedness and "
                    + "exact graph distances, with equal shell sizes from every vertex. "
                    + "Reindexing the matrix product at (x,z) by t = xy⁻¹ replaces its intermediate "
                    + "vertex y by a first group factor t. Its second factor is t⁻¹xz⁻¹. "
                    + "The kernel checks both orders involving the adjacency matrix at every "
                    + "endpoint difference and every radius up to four. At g = (0231, 2), "
                    + "the (1, g⁻¹) entries of D₂D₃ and D₃D₂ are 13 and 14 respectively.",
                DescribeRole.Theorem, fromRepo: true, resolution: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("oromi-pastine-2026-solvable-cddr"),
                    ResolutionKind.Refuted))),
        []));

    private static DocumentBlock Node(string declaration, string title, Formula formula,
        string prose, DescribeRole role, bool fromRepo = false, OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create(declaration.ToLowerInvariant()),
            DeclarationHandle.Create(Prefix + declaration), H(title),
            StatementSource.FromAuthor(Disp(formula)),
            fromRepo ? AssessedProvenance.FromRepo(Source) : AssessedProvenance.FromLiterature(Source),
            Blocks(Paragraph(Text(prose))), role, resolution);

    private static Formula CayleyFormula()
    {
        var g = F.Id("G");
        var s = F.Id("S");
        var x = F.Id("x");
        var y = F.Id("y");
        var membership = Logic(Member(Mul(x, Inv(y)), s), FormulaLogicOperator.Or,
            Member(Mul(y, Inv(x)), s));
        return All("G", Constant("Type"), Instance(Call("Group", g),
            All("S", Call("Set", g), All("x", g, All("y", g,
                IffOf(Call("Adj", Call("cayley", s), x, y),
                    And(Rel(x, FormulaRelationOperator.NotEqual, y), membership)))))));
    }

    private static Formula MatrixFormula()
    {
        var v = F.Id("V");
        var graph = F.Id("H");
        var i = F.Id("i");
        var x = F.Id("x");
        var y = F.Id("y");
        var entry = Call("D", graph, i, x, y);
        var distance = Eq(Call("dist", graph, x, y), i);
        return All("V", Constant("Type"), All("H", Call("SimpleGraph", v), All("i", Constant("Nat"),
            All("x", v, All("y", v, Eq(entry, Call("if", distance, D(1), D(0))))))));
    }

    private static Formula Implication()
    {
        var g = F.Id("G");
        var s = F.Id("S");
        var i = F.Id("i");
        var j = F.Id("j");
        var t = F.Id("t");
        var nat = Constant("Nat");
        var inverseClosed = All("t", g, Imp(Member(t, s), Member(Inv(t), s)));
        var adjacencyCommutes = All("i", nat, Commutes(s, D(1), i));
        var allCommute = All("i", nat, All("j", nat, Commutes(s, i, j)));
        var hypotheses = Imp(Call("IsSolvable", g),
            Imp(new Formula.Not(Paren(Member(D(1), s))),
                Imp(inverseClosed, Imp(Eq(Call("closure", s), g), Imp(adjacencyCommutes, allCommute)))));
        return All("G", Constant("Type"), Instance(Call("Group", g), Instance(Call("Fintype", g),
            All("S", Call("Set", g), hypotheses))));
    }

    private static Formula Commutes(Formula s, Formula i, Formula j)
    {
        var di = Call("D", Call("cayley", s), i);
        var dj = Call("D", Call("cayley", s), j);
        return Eq(Mul(di, dj), Mul(dj, di));
    }

    private static Formula All(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), domain, body);
    private static Formula Instance(Formula type, Formula body) =>
        Seq(OpenBracket, type, CloseBracket, Comma, Sp, body);
    private static Formula Constant(string name) => new Formula.NamedConstant(FormulaIdentifier.Create(name));
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);
    private static Formula Rel(Formula left, FormulaRelationOperator op, Formula right) =>
        new Formula.Relation(left, op, right);
    private static Formula Logic(Formula left, FormulaLogicOperator op, Formula right) =>
        new Formula.Logic(Paren(left), op, Paren(right));
    private static Formula Paren(Formula value) => Seq(Open, value, Close);
    private static Formula Inv(Formula value) => new Formula.Power(value, Seq(Minus, D(1)));
    private static Formula Mul(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Multiply, right);
    private static Formula Member(Formula left, Formula right) => Rel(left, FormulaRelationOperator.MemberOf, right);
    private static Formula Eq(Formula left, Formula right) => Rel(left, FormulaRelationOperator.Equal, right);
    private static Formula And(Formula left, Formula right) => Logic(left, FormulaLogicOperator.And, right);
    private static Formula Imp(Formula left, Formula right) => Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula IffOf(Formula left, Formula right) => Logic(left, FormulaLogicOperator.Iff, right);
}
