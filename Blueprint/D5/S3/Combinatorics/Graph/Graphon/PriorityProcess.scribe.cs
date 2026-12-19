using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Graphon;

internal sealed class GraphonPriorityProcessDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The graph is sampled by independent uniform threshold marks on distinct unordered vertex pairs.",
        H("The uniformly ordered graphon host"),
        Blocks(
            Paragraph(DefinitionDsl.Text("Fix a sample size n and a symmetric Borel-measurable graphon with values in the unit interval. H is the host drawn from uniform types and independent edge marks. Order sorts its realized edges by independent continuous priorities. On the atom H=G the order is a bijection from the |E(G)| positions to E(G), so the specified order o ranges over exactly these bijections.")),
            Describe.Lean(
                DescribeId.Create("graphon-priorityprocess"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Graph/Graphon/PriorityProcess.graphonPriorityOrder_cond_host"),
                H("The uniformly ordered graphon host"),
                StatementSource.FromAuthor(Disp(new Formula.Aligned([
                Seq(FormulaDsl.Id("G"), Sp, Colon, Sp, FormulaDsl.Id("SimpleGraph"), Open, FormulaDsl.Id("Fin"), Open, FormulaDsl.Id("n"), Close, Close, Comma, Sp, FormulaDsl.Id("P"), Open, FormulaDsl.Id("H"), Eq, FormulaDsl.Id("G"), Close, Gt, D(0), Comma, Sp, FormulaDsl.Id("o"), Sp, Colon, Sp, FormulaDsl.Id("Fin"), Open, Bar, FormulaDsl.Id("E"), Open, FormulaDsl.Id("G"), Close, Bar, Close, Sp, Equiv, Sp, FormulaDsl.Id("E"), Open, FormulaDsl.Id("G"), Close),
                Seq(Implies, Sp, FormulaDsl.Id("P"), Open, FormulaDsl.Id("Order"), Eq, FormulaDsl.Id("o"), Sp, Mid, Sp, FormulaDsl.Id("H"), Eq, FormulaDsl.Id("G"), Close, Eq, D(1), Slash, Open, Bar, FormulaDsl.Id("E"), Open, FormulaDsl.Id("G"), Close, Bar, Bang, Close, Dot)
            ]))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(DefinitionDsl.Text("The graph is sampled by independent uniform threshold marks on distinct unordered vertex pairs. Independent continuous priorities have no ties almost surely. Conditional on any host of positive probability, each order of its realized edges has probability one over the factorial of its edge count."))),
                DescribeRole.Theorem)),
        []));
}
