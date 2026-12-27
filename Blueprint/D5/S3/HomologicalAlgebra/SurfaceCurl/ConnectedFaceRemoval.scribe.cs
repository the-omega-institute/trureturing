using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.HomologicalAlgebra.SurfaceCurl;

internal sealed class ConnectedFaceRemovalDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/HomologicalAlgebra/SurfaceCurl/ConnectedFaceRemoval";

    public DocumentDefinition Create()
    {
        Formula closed = F.Id("closed");
        Formula curl = F.Id("curl");
        Formula g = F.Id("g");
        Formula S = F.Id("S");
        return DocumentDefinition.Create(ScribeNode.Create(
            "On a connected surface the curls at all removed faces but one are free coordinates of the edge functions closed at the other faces.",
            H("Removing faces from a connected surface"),
            Blocks(
                Paragraph(Text("A surface is given by a finite set of edges and, for each edge, a left face and a right face. Equality of edges and equality of faces can be tested. The curl of an edge function c at a face f is the sum of c over the edges with left face f minus the sum over the edges with right face f. The values lie in a commutative group whose equality is a relation.")),
                Paragraph(Text("The surface is connected: a finite chain of shared edges joins any two faces. The removed faces are those for which a Boolean test S is true.")),
                Law("curl-coordinates-on-removed-faces", "curl_coordinates_on_removed_faces", "All removed faces but one give free coordinates",
                    All(
                        Vars(S, g),
                        If(
                            C("S", g),
                            C(
                                "isomorphism", curl, C("quotient", C("closedOff", S), closed),
                                C("functions", C("without", S, g))))),
                    "closedOff(S) consists of the edge functions whose curl vanishes at every face that is not removed, and closed of those whose curl vanishes everywhere. The target consists of all functions, with values in the coefficient group, on the removed faces different from g. The map reads the curl at these faces. The theorem also states that the quotient is a commutative group, and it names the inverse map.",
                    "At least one face is removed. When g is the only removed face the target has one element, so removing a single face adds nothing.",
                    "This is Omega.Multigraph.removed_faces_equiv_of_connected with closedOffModClosed_laws."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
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
