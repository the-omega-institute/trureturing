using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Graphon;

internal sealed class GraphonDeletionConnectivityDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For each allowed deletion, any component with an edge must contain more than half the original vertices.",
        H("Connectivity after bounded deletions"),
        Blocks(
            Paragraph(DefinitionDsl.Text("Let H and J be simple graphs on the same finite vertex set V, with H contained in J. For a fixed natural number r, let L be the vertices of H of degree at most r and let B be the external-neighbor set in H. The small-side hypothesis applies to all subsets of size between two and the floor of half the order.")),
            Describe.Lean(
                DescribeId.Create("graphon-deletionconnectivity"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Graph/Graphon/DeletionConnectivity.connected_after_deleting_of_le"),
                H("Connectivity after bounded deletions"),
                StatementSource.FromAuthor(Disp(new Formula.Aligned([
                Seq(FormulaDsl.Id("H"), Sp, Subseteq, Sp, FormulaDsl.Id("J"), Sp, Land, Sp, Open, Forall, Sp, FormulaDsl.Id("A"), Sp, Subseteq, Sp, FormulaDsl.Id("V"), Comma, Sp, D(2), Sp, Le, Sp, Bar, FormulaDsl.Id("A"), Bar, Sp, Le, Sp, Lfloor, Bar, FormulaDsl.Id("V"), Bar, Slash, D(2), Rfloor, Sp, Land, Sp, FormulaDsl.Id("Conn"), Open, FormulaDsl.Id("H"), OpenBracket, FormulaDsl.Id("A"), CloseBracket, Close, Sp, Implies, Sp, Bar, FormulaDsl.Id("B"), Open, FormulaDsl.Id("A"), Close, Bar, Sp, Gt, Sp, FormulaDsl.Id("r"), Close, Comma),
                Seq(Bar, FormulaDsl.Id("L"), Bar, Sp, Lt, Sp, Bar, FormulaDsl.Id("V"), Bar, Minus, FormulaDsl.Id("r"), Comma, Sp, Forall, Sp, FormulaDsl.Id("u"), Comma, FormulaDsl.Id("v"), Sp, InMacro, Sp, FormulaDsl.Id("L"), Comma, Sp, FormulaDsl.Id("u"), Sim, Underscore, FormulaDsl.Id("J"), Sp, FormulaDsl.Id("v"), Sp, Implies, Sp, FormulaDsl.Id("u"), Sim, Underscore, FormulaDsl.Id("H"), Sp, FormulaDsl.Id("v"), Comma, Sp, Forall, Sp, FormulaDsl.Id("v"), Sp, InMacro, Sp, FormulaDsl.Id("V"), Comma, Sp, FormulaDsl.Id("deg"), Underscore, FormulaDsl.Id("J"), Open, FormulaDsl.Id("v"), Close, Sp, Ge, Sp, FormulaDsl.Id("r"), Plus, D(1)),
                Seq(Implies, Sp, Forall, Sp, FormulaDsl.Id("T"), Sp, Subseteq, Sp, FormulaDsl.Id("V"), Comma, Sp, Bar, FormulaDsl.Id("T"), Bar, Sp, Le, Sp, FormulaDsl.Id("r"), Sp, Implies, Sp, FormulaDsl.Id("Conn"), Open, FormulaDsl.Id("J"), OpenBracket, FormulaDsl.Id("V"), Setminus, Sp, FormulaDsl.Id("T"), CloseBracket, Close, Dot)
            ]))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(DefinitionDsl.Text("For each allowed deletion, any component with an edge must contain more than half the original vertices. The low-degree count guarantees that such a component exists. Every other survivor is initially isolated and attaches to that same component once the minimum degree reaches the threshold."))),
                DescribeRole.Theorem)),
        []));
}
