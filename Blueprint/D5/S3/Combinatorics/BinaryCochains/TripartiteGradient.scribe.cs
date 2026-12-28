using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.BinaryCochains;

internal sealed class TripartiteGradientDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/BinaryCochains/TripartiteGradient";

    public DocumentDefinition Create()
    {
        Formula a = F.Id("a"), b = F.Id("b"), c = F.Id("c"), f = F.Id("f"), g = F.Id("g");
        return DocumentDefinition.Create(ScribeNode.Create(
            "A binary edge labelling between three nonempty vertex classes has zero curl on every triangle exactly when it is a gradient.",
            H("Gradients on a complete tripartite complex"),
            Blocks(
                Paragraph(Text("The vertices form three classes A, B and C, of any size. Edges join vertices of different classes, and a triangle takes one vertex from each class. All labels are bits, added modulo two.")),
                Paragraph(Text("The gradient d0 of a vertex labelling has on each edge the sum of its two end values, and the curl d1 of an edge labelling has on each triangle the sum of its three edge values.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorem below applies its proof.")),
                Law("zero-curl-iff-gradient", "zero_curl_iff_gradient", "Zero curl characterizes gradients",
                    If(And(C("nonempty", F.Id("A")), C("nonempty", F.Id("B")), C("nonempty", F.Id("C"))), All(f, Same(All(Vars(a, b, c), Eq(C("d1", f, a, b, c), D(0))), Some(g, Eq(f, C("d0", g)))))),
                    "Equality of two edge labellings means equality on every edge. The three classes must be nonempty: with an empty third class there is no triangle, and a labelling need not be a gradient.",
                    "This is Omega.BinaryCochain.closed_iff_gradient."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Eq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula If(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Same(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula All(Formula variables, Formula body) => Grp(Seq(Open, Forall, Sp, variables, Comma, Sp, body, Close));
    private static Formula Some(Formula variables, Formula body) => Grp(Seq(Open, Exists, Sp, variables, Comma, Sp, body, Close));
    private static Formula Vars(Formula first, params Formula[] rest) =>
        Seq([first, .. rest.SelectMany(next => new Formula[] { Comma, Sp, next })]);

    private static DocumentBlock.Describe Law(string id, string selector, string title, Formula statement,
        params string[] commentary) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{selector}"), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks([.. commentary.Select(line => Paragraph(Text(line)))]), DescribeRole.Theorem);
}
