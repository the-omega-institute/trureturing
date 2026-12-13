using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Graphon;

internal sealed class GraphonSmallCutsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A spanning tree certificate controls the probability that the early graph on the small side is connected.",
        H("Small connected cut sides"),
        Blocks(
            Paragraph(DefinitionDsl.Text("Let μ be a probability law on outcomes, and let the three-valued pair-status functions Z be independent over the unordered pairs of the ambient finite vertex type. Let G₁ be their stage-one cut graph, which uses status zero on distinct pairs. Fix any finite subset A with j vertices.")),
            Describe.Lean(
                DescribeId.Create("graphon-smallcuts"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Graph/Graphon/SmallCuts.induced_connected_prob_le"),
                H("Small connected cut sides"),
                StatementSource.FromAuthor(Disp(new Formula.Aligned([
                Seq(FormulaDsl.Id("j"), Eq, Bar, FormulaDsl.Id("A"), Bar, Sp, Ge, Sp, D(2), Comma, Sp, Forall, Sp, FormulaDsl.Id("u"), Sp, Neq, Sp, FormulaDsl.Id("v"), Comma, Sp, Mu, Open, FormulaDsl.Id("Z"), Underscore, Grp(FormulaDsl.Id("uv")), Eq, D(0), Close, Sp, Le, Sp, FormulaDsl.Id("p")),
                Seq(Implies, Sp, Mu, Open, FormulaDsl.Id("Conn"), Open, FormulaDsl.Id("G"), Underscore, D(1), OpenBracket, FormulaDsl.Id("A"), CloseBracket, Close, Close, Sp, Le, Sp, FormulaDsl.Id("j"), Caret, Grp(FormulaDsl.Id("j"), Minus, D(2)), Sp, FormulaDsl.Id("p"), Caret, Grp(FormulaDsl.Id("j"), Minus, D(1)), Dot)
            ]))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(DefinitionDsl.Text("A spanning tree certificate controls the probability that the early graph on the small side is connected. The external-neighbor event uses disjoint pair coordinates to obtain its joint bound with internal connectivity."))),
                DescribeRole.Theorem)),
        []));
}
