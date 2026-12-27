using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.HomologicalAlgebra.SurfaceCurl;

internal sealed class BipyramidCohomologyDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/HomologicalAlgebra/SurfaceCurl/BipyramidCohomology";

    public DocumentDefinition Create()
    {
        Formula a = F.Id("a");
        Formula c = F.Id("c");
        Formula curl = F.Id("curl");
        Formula e = F.Id("e");
        Formula f = F.Id("f");
        Formula @false = F.Id("false");
        Formula g = F.Id("g");
        Formula gradients = F.Id("gradients");
        Formula i = F.Id("i");
        Formula S = F.Id("S");
        Formula @true = F.Id("true");
        Formula v = F.Id("v");
        Formula w = F.Id("w");
        return DocumentDefinition.Create(ScribeNode.Create(
            "On a bipyramid with any finite rim, curl-free edge functions are gradients, and removed faces give free coordinates of cohomology.",
            H("Cohomology of a bipyramid"),
            Blocks(
                Paragraph(Text("The rim is a finite cycle of any positive length, and next(i) is the rim vertex after i. Equality of rim vertices can be tested, which gives a test for equality of faces. There are two poles, named by the Boolean values. The edge rim(i) runs from i to next(i), and the edge spoke(b, i) runs from the pole b to i. The face (b, i) is spanned by the pole b and the edge rim(i). The curl of an edge function adds its values on the edges with a given left face and subtracts those with this right face. The gradient of a vertex function is its value at the head of an edge minus its value at the tail.")),
                Paragraph(Text("The values lie in a commutative group whose equality is a relation, written as an equivalence sign below.")),
                Law("curl-at-faces", "curl_at_faces", "The curl at the two kinds of faces",
                    All(
                        Vars(c, i),
                        And(
                            Similar(
                                C("curl", c, @false, i),
                                Minus(
                                    Plus(C("c", C("rim", i)), C("c", C("spoke", @false, i))),
                                    C("c", C("spoke", @false, C("next", i))))),
                            Similar(
                                C("curl", c, @true, i),
                                Minus(
                                    Minus(C("c", C("spoke", @true, C("next", i))), C("c", C("rim", i))),
                                    C("c", C("spoke", @true, i)))))),
                    "The faces at the two poles have opposite orientations along the rim, so the value on a rim edge occurs with both signs.",
                    "This is Omega.Multigraph.bipyramid_curl_false and bipyramid_curl_true."),
                Law("kernels-and-ranges", "kernels_and_ranges", "Kernels and ranges of the gradient and the curl",
                    And(
                        All(
                            g,
                            Same(
                                All(e, Similar(C("gradient", g, e), D(0))),
                                Some(a, All(v, Similar(C("g", v), a))))),
                        All(
                            c,
                            Same(
                                All(f, Similar(C("curl", c, f), D(0))),
                                Some(g, All(e, Similar(C("c", e), C("gradient", g, e)))))),
                        All(
                            w,
                            Same(
                                Some(c, All(f, Similar(C("curl", c, f), C("w", f)))),
                                Similar(C("sum", w), D(0))))),
                    "Here e runs over the edges, v over the vertices, f over the faces, and sum(w) is the sum of the face function w over all faces. The three parts say which vertex functions have gradient zero, which edge functions have curl zero, and which face functions are curls.",
                    "This is Omega.Multigraph.bipyramid_exact."),
                Law("cohomology-with-removed-faces", "cohomology_with_removed_faces", "Cohomology of the bipyramid with removed faces",
                    All(
                        Vars(S, g),
                        If(
                            C("S", g),
                            C(
                                "isomorphism", curl, C("quotient", C("closedOff", S), gradients),
                                C("functions", C("without", S, g))))),
                    "A Boolean test S selects the removed faces, and g is one of them. closedOff(S) consists of the edge functions whose curl vanishes at every face that is not removed. The target consists of all functions, with values in the coefficient group, on the removed faces different from g. The map reads the curl at these faces. The theorem also states that the quotient is a commutative group, and it names the inverse map.",
                    "This is Omega.Multigraph.bipyramid_removed_faces with bipyramid_closedOffModGradients_laws."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Similar(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equivalent, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula If(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Same(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula Plus(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Add, right);
    private static Formula Minus(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Subtract, right);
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
