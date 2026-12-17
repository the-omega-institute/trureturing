using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Graphon;

internal sealed class GraphonDegreeWindowDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The type sample determines the early threshold through a conditional first moment.",
        H("A type-measurable degree window"),
        Blocks(
            Paragraph(DefinitionDsl.Text("Let μ be a probability measure on the type space and W a symmetric measurable unit-interval kernel. Fix a natural r. Write L(x,s) for the expected number of vertices of degree at most r conditional on types x at cut s. The event B consists of L(x,qₙ)≤hₙ, an early low count strictly between zero and n+1−r, every late degree greater than r, and no new edge joining two early low vertices. The probability uses the joint law of n+1 types and the two cuts. Write aₙ for initialCut n. In the eventual condition all three requirements hold for every type vector x.")),
            Describe.Lean(
                DescribeId.Create("graphon-degreewindow"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Graph/Graphon/DegreeWindow.exists_joint_degree_window"),
                H("A type-measurable degree window"),
                StatementSource.FromAuthor(Disp(new Formula.Aligned([
                Seq(FormulaDsl.Id("g"), Open, FormulaDsl.Id("t"), Close, Eq, FormulaDsl.Id("o"), Open, FormulaDsl.Id("t"), Close, Sp, Open, FormulaDsl.Id("t"), To, D(0), Caret, Grp(Plus), Close, Sp, Implies, Sp, Exists, Sp, FormulaDsl.Id("q"), Comma, FormulaDsl.Id("h"), Comma, FormulaDsl.Id("p"), Comma),
                Seq(Forall, Sp, FormulaDsl.Id("n"), Comma, Sp, D(0), Sp, Lt, Sp, FormulaDsl.Id("q"), Underscore, FormulaDsl.Id("n"), Sp, Le, Sp, D(1), Comma, Sp, FormulaDsl.Id("p"), Underscore, FormulaDsl.Id("n"), Sp, Colon, Sp, FormulaDsl.Id("X"), Caret, Grp(FormulaDsl.Id("n"), Plus, D(1)), To, OpenBracket, D(0), Comma, FormulaDsl.Id("q"), Underscore, FormulaDsl.Id("n"), CloseBracket, Comma, Sp, FormulaDsl.Id("Measurable"), Open, FormulaDsl.Id("p"), Underscore, FormulaDsl.Id("n"), Close, Comma),
                Seq(FormulaDsl.Id("q"), Underscore, Grp(FormulaDsl.Id("n"), Plus, D(1)), Sp, Le, Sp, FormulaDsl.Id("q"), Underscore, FormulaDsl.Id("n"), Comma, Sp, FormulaDsl.Id("q"), Underscore, FormulaDsl.Id("n"), To, D(0), Comma, Sp, FormulaDsl.Id("h"), Underscore, FormulaDsl.Id("n"), To, Infty, Comma, Sp, FormulaDsl.Id("q"), Underscore, FormulaDsl.Id("n"), Sp, FormulaDsl.Id("h"), Underscore, FormulaDsl.Id("n"), Caret, D(2), To, D(0), Comma),
                Seq(FormulaDsl.Id("a"), Underscore, FormulaDsl.Id("n"), Sp, Le, Sp, FormulaDsl.Id("p"), Underscore, FormulaDsl.Id("n"), Open, FormulaDsl.Id("x"), Close, Sp, FormulaDsl.Id("eventually"), Comma, Sp, FormulaDsl.Id("L"), Open, FormulaDsl.Id("x"), Comma, FormulaDsl.Id("q"), Underscore, FormulaDsl.Id("n"), Close, Sp, Le, Sp, FormulaDsl.Id("h"), Underscore, FormulaDsl.Id("n"), Sp, Implies, Sp, FormulaDsl.Id("L"), Open, FormulaDsl.Id("x"), Comma, FormulaDsl.Id("p"), Underscore, FormulaDsl.Id("n"), Open, FormulaDsl.Id("x"), Close, Close, Eq, FormulaDsl.Id("h"), Underscore, FormulaDsl.Id("n"), Comma),
                Seq(FormulaDsl.Id("h"), Underscore, FormulaDsl.Id("n"), Sp, Lt, Sp, FormulaDsl.Id("L"), Open, FormulaDsl.Id("x"), Comma, FormulaDsl.Id("q"), Underscore, FormulaDsl.Id("n"), Close, Sp, Implies, Sp, FormulaDsl.Id("p"), Underscore, FormulaDsl.Id("n"), Open, FormulaDsl.Id("x"), Close, Eq, FormulaDsl.Id("q"), Underscore, FormulaDsl.Id("n"), Sp, Quad, Sp, Open, FormulaDsl.Id("eventual"), Close, Comma),
                Seq(Lim, Underscore, Grp(FormulaDsl.Id("n"), To, Infty), Sp, FormulaDsl.Id("P"), Underscore, Grp(FormulaDsl.Id("p"), Underscore, FormulaDsl.Id("n"), Comma, FormulaDsl.Id("q"), Underscore, FormulaDsl.Id("n")), Open, FormulaDsl.Id("B"), Underscore, FormulaDsl.Id("n"), Close, Eq, D(1), Dot)
            ]))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(DefinitionDsl.Text("The type sample determines the early threshold through a conditional first moment. Both cuts use the same pair statuses. A shared bound controls low vertices and edges between them over the whole window up to the late threshold."))),
                DescribeRole.Theorem)),
        []));
}
