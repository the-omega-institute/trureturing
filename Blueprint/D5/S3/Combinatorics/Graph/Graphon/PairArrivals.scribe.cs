using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Graphon;

internal sealed class GraphonPairArrivalsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The early, middle, and absent outcomes are sampled from one product law conditional on the vertex types.",
        H("Conditional laws of pair arrivals"),
        Blocks(
            Paragraph(DefinitionDsl.Text("Fix a finite vertex type V and a weight w(e) in the unit interval for every unordered pair e, including diagonal pairs. Under the fixed-type law, Z(e) is its three-valued pair status. Status zero has mass p w(e), status one has mass (q−p) w(e), and status two has mass 1−q w(e).")),
            Describe.Lean(
                DescribeId.Create("graphon-pairarrivals"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Graph/Graphon/PairArrivals.iIndepFun_pairStatus"),
                H("Conditional laws of pair arrivals"),
                StatementSource.FromAuthor(Disp(new Formula.Aligned([
                Seq(D(0), Sp, Le, Sp, FormulaDsl.Id("p"), Sp, Le, Sp, FormulaDsl.Id("q"), Sp, Le, Sp, D(1), Comma, Sp, Forall, Sp, FormulaDsl.Id("e"), Comma, Sp, D(0), Sp, Le, Sp, FormulaDsl.Id("w"), Open, FormulaDsl.Id("e"), Close, Sp, Le, Sp, D(1)),
                Seq(Implies, Sp, FormulaDsl.Id("Law"), Open, FormulaDsl.Id("Z"), Close, Eq, Prod, Underscore, Grp(FormulaDsl.Id("e")), Sp, FormulaDsl.Id("Law"), Open, FormulaDsl.Id("Z"), Open, FormulaDsl.Id("e"), Close, Close, Dot)
            ]))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(DefinitionDsl.Text("The early, middle, and absent outcomes are sampled from one product law conditional on the vertex types. Their cumulative probabilities are the graphon weights multiplied by the two respective cut times."))),
                DescribeRole.Theorem)),
        []));
}
