using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.HomologicalAlgebra.SurfaceCurl;

internal sealed class CurlRangeDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/HomologicalAlgebra/SurfaceCurl/CurlRange";

    public DocumentDefinition Create()
    {
        Formula a = F.Id("a");
        Formula c = F.Id("c");
        Formula closed = F.Id("closed");
        Formula curl = F.Id("curl");
        Formula f = F.Id("f");
        Formula g = F.Id("g");
        Formula S = F.Id("S");
        Formula v = F.Id("v");
        Formula y = F.Id("y");
        return DocumentDefinition.Create(ScribeNode.Create(
            "The range of the curl on a surface, all additive relations between the face equations, and the effect of removing any set of faces.",
            H("The range of the curl and removed faces"),
            Blocks(
                Paragraph(Text("A surface is given by a finite set of edges and, for each edge, a left face and a right face. Equality of edges and equality of faces can be tested. The curl of an edge function c at a face f is the sum of c over the edges with left face f minus the sum over the edges with right face f. The values lie in a commutative group whose equality is a relation. An equivalence sign below stands for this relation.")),
                Paragraph(Text("Two faces are linked when a finite chain of shared edges joins them. A linked class is the set of all faces linked to a given one, and classSum(f, v) is the sum of the face function v over the class of f. The number of faces is finite.")),
                Law("curl-range-iff-class-sums-zero", "curl_range_iff_class_sums_zero", "A face function is a curl exactly when it sums to zero over every linked class",
                    All(
                        v,
                        Same(
                            Some(c, All(f, Similar(C("curl", c, f), C("v", f)))),
                            All(f, Similar(C("classSum", f, v), D(0))))),
                    "The condition is necessary because every edge is added once and subtracted once within one class. A tree of shared edges in each class shows that it is sufficient.",
                    "This is Omega.Multigraph.mem_range_curl_iff."),
                Law("relations-are-constant-on-classes", "annihilates_curls_iff_constant_on_classes", "An additive relation holds for all curls exactly when it is constant on linked classes",
                    All(
                        a,
                        If(
                            All(f, C("homomorphism", C("a", f))),
                            Same(
                                All(c, Similar(C("sum", f, C("apply", C("a", f), C("curl", c, f))), D(0))),
                                All(
                                    Vars(f, g),
                                    If(
                                        C("linked", f, g),
                                        All(y, Similar(C("apply", C("a", f), y), C("apply", C("a", g), y)))))))),
                    "For every face f, a(f) is a homomorphism from the coefficients into one commutative group. The sum on the left runs over all faces f. The face equations therefore have one independent relation for each linked class and no others.",
                    "This is Omega.Multigraph.curl_relation_iff."),
                Law("curl-classifies-removed-faces", "curl_classifies_removed_faces", "The curl classifies the edge functions that removed faces add",
                    All(S, C("isomorphism", curl, C("quotient", C("closedOff", S), closed), C("balanced", S))),
                    "S is any set of faces, with or without a membership test. closedOff(S) consists of the edge functions whose curl vanishes at every face outside S, and closed of those whose curl vanishes everywhere. balanced(S) consists of the face functions that vanish outside S and sum to zero over every linked class. The theorem also states that both sides are commutative groups, and it names the inverse map.",
                    "The surface need not be connected.",
                    "This is Omega.Multigraph.removed_faces_classification with closedOffModClosed_laws and balancedGroup_laws."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Similar(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equivalent, right);
    private static Formula If(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Same(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Iff, right);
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
