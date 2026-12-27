using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.HomologicalAlgebra.SurfaceCurl;

internal sealed class SignedFirstCohomologyCountDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/HomologicalAlgebra/SurfaceCurl/SignedFirstCohomologyCount";

    public DocumentDefinition Create()
    {
        Formula c = F.Id("c");
        Formula coefficients = F.Id("coefficients");
        Formula e = F.Id("e");
        Formula f = F.Id("f");
        Formula faces = F.Id("faces");
        Formula g = F.Id("g");
        Formula h = F.Id("h");
        Formula m = F.Id("m");
        Formula n = F.Id("n");
        Formula p = F.Id("p");
        Formula S = F.Id("S");
        Formula s = F.Id("s");
        Formula t = F.Id("t");
        Formula v = F.Id("v");
        Formula vertices = F.Id("vertices");
        return DocumentDefinition.Create(ScribeNode.Create(
            "The number of elements of first cohomology of a signed surface with removed faces, as a criterion for gradients to be curl-free.",
            H("Counting first cohomology of a signed surface"),
            Blocks(
                Paragraph(Text("Each of finitely many edges has a left face, a right face and a sign. Equality of edges and equality of faces can be tested. The signed curl of an edge function at a face adds its values on the edges with this left face and subtracts the values, multiplied by their signs, on the edges with this right face. The values lie in a commutative group whose equality is a relation.")),
                Paragraph(Text("Every edge also has a tail and a head among the vertices, and equality of vertices can be tested. The gradient of a vertex function is its value at the head minus its value at the tail. H1(S) consists of the edge functions whose signed curl vanishes at every face outside S, where two functions are equal when their difference is a gradient.")),
                Law("gradients-curl-free-iff-count", "gradients_curl_free_iff_count", "Gradients are curl-free exactly when the cohomology has the expected number of elements",
                    Same(
                        All(g, C("closedOff", S, C("gradient", g))),
                        Eq(Times(h, Pow(n, Plus(v, s))), Times(Pow(n, Plus(Plus(e, c), p)), Pow(t, m)))),
                    "The letters count finite sets: n the coefficients, t the coefficients a with a + a = 0, e the edges, v the vertices, c the connected components of the graph of vertices and edges, s the faces outside S, p the orientable linked classes of faces without a face of S, m the linked classes without a face of S that are not orientable, and h the elements of H1(S). Each count is a hypothesis of the theorem, and the set of faces is finite.",
                    "The left side says that the signed curl of every gradient vanishes at every face outside S. The formula avoids division by moving the factors of the denominator to the left.",
                    "This is Omega.Multigraph.card_first_cohomology."),
                Law("counts-exist", "counts_exist", "The counts exist",
                    All(
                        S,
                        If(
                            And(
                                All(f, Or(Not(C("S", f)), Not(Not(C("S", f))))), C("finite", coefficients),
                                C("finite", vertices), C("finite", faces)),
                            Some(Vars(t, e, c, s, p, m, h), C("counts", S, t, e, c, s, p, m, h)))),
                    "For every face it is known whether it lies outside S. The seven numbers are those of the first theorem, and counts says that each of them counts its set. The number of edges is finite by the definition of a surface.",
                    "This is Omega.Multigraph.exists_cohomology_counts."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula Not(Formula body) => new Formula.Not(body);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula Or(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Or, right);
    private static Formula If(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Same(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula Plus(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Add, right);
    private static Formula Times(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Multiply, right);
    private static Formula Pow(Formula body, Formula exponent) => new Formula.Power(body, exponent);
    private static Formula All(Formula variables, Formula body) =>
        Grp(Seq(Open, Forall, Sp, variables, Comma, Sp, body, Close));
    private static Formula Some(Formula variables, Formula body) =>
        Grp(Seq(Open, Exists, Sp, variables, Comma, Sp, body, Close));
    private static Formula Vars(Formula first, params Formula[] rest) =>
        Seq([first, .. rest.SelectMany(next => new Formula[] { Comma, Sp, next })]);

    private static DocumentBlock.Describe Law(string id, string selector, string title, Formula statement,
        params string[] commentary) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{selector}"), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks([.. commentary.Select(line => Paragraph(Text(line)))]), DescribeRole.Theorem);
}
