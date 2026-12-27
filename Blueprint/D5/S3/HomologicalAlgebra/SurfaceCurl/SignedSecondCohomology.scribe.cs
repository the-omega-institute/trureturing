using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.HomologicalAlgebra.SurfaceCurl;

internal sealed class SignedSecondCohomologyDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/HomologicalAlgebra/SurfaceCurl/SignedSecondCohomology";

    public DocumentDefinition Create()
    {
        Formula curls = F.Id("curls");
        Formula q = F.Id("q");
        Formula restriction = F.Id("restriction");
        Formula S = F.Id("S");
        Formula s = F.Id("s");
        return DocumentDefinition.Create(ScribeNode.Create(
            "Second cohomology of a signed surface with removed faces, by oriented sums and sums modulo doubles over the linked classes of faces.",
            H("Second cohomology of a signed surface"),
            Blocks(
                Paragraph(Text("Each of finitely many edges has a left face, a right face and a sign. Equality of edges and equality of faces can be tested. The signed curl of an edge function at a face adds its values on the edges with this left face and subtracts the values, multiplied by their signs, on the edges with this right face. The values lie in a commutative group whose equality is a relation.")),
                Paragraph(Text("A linked class of faces is orientable when signs on its faces exist that agree across every edge of the class up to the sign of the edge. H2(S) consists of the functions on all faces, where two functions are equal when their difference agrees with a signed curl at every face outside S. The group classValues(S) has one copy of the coefficients for each orientable class without faces of S and one copy modulo doubles for each class without faces of S that is not orientable.")),
                Law("class-sums-classify", "class_sums_classify", "Sums over linked classes classify second cohomology",
                    All(
                        Vars(S, s),
                        If(
                            And(
                                All(q, Or(C("meets", S, q), C("avoids", S, q))),
                                All(
                                    q,
                                    If(And(C("orientable", q), C("avoids", S, q)), C("orients", C("s", q), q)))),
                            C("isomorphism", C("totals", s), C("H2", S), C("classValues", S)))),
                    "S is a set of faces such that every linked class contains a face of S or contains none. Every set given by a Boolean test has this property, by the second theorem. For every orientable class q without faces of S, s(q) is an orientation of q. The map totals(s) adds a face function over the classes, with the signs of s(q) on orientable classes and without signs on the others. The theorem also states that both sides are commutative groups, and it names the inverse map.",
                    "This is Omega.Multigraph.second_cohomology with secondCohomology_laws and classValues_laws."),
                Law("restriction-to-remaining-faces", "restriction_to_remaining_faces", "Second cohomology is computed on the remaining faces",
                    All(
                        S,
                        And(
                            All(q, Or(C("meets", S, q), C("avoids", S, q))),
                            C(
                                "isomorphism", restriction, C("H2", S),
                                C("quotient", C("functions", C("outside", S)), C("restricted", curls))))),
                    "S is given by a Boolean test. The target consists of the functions on the faces outside S modulo the restrictions of all signed curls to these faces. The theorem names the inverse map, which extends a function by zero.",
                    "This is Omega.Multigraph.meetsOrAvoids_of_test and Omega.Multigraph.secondCohomology_restrict_isIso."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula Or(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Or, right);
    private static Formula If(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula All(Formula variables, Formula body) =>
        Grp(Seq(Open, Forall, Sp, variables, Comma, Sp, body, Close));
    private static Formula Vars(Formula first, params Formula[] rest) =>
        Seq([first, .. rest.SelectMany(next => new Formula[] { Comma, Sp, next })]);

    private static DocumentBlock.Describe Law(string id, string selector, string title, Formula statement,
        params string[] commentary) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{selector}"), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks([.. commentary.Select(line => Paragraph(Text(line)))]), DescribeRole.Theorem);
}
