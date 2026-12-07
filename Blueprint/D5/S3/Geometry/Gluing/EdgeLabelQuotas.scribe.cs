using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Gluing;

internal sealed class EdgeLabelQuotasDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Vertex and complementary edge quotas preserve the weighted sum over edge labelings.",
        H("Finite edge labeling by table item quotas"),
        Blocks(
            Paragraph(Text("Fix an orientation of each edge and let the labels range from zero through k. "
                + "An item is a vertex and a row of its table of incident edge labels. Each vertex column "
                + "requires one item at that vertex. Each edge column requires total k, with contributions "
                + "a and k minus b from its tail and head rows respectively.")),
            Paragraph(Text("The alphabet bound makes the complementary contribution an ordinary natural "
                + "subtraction. The quota holds exactly when the endpoint labels agree. A satisfying item "
                + "set therefore reconstructs one edge labeling, and restricting the label assignment at "
                + "each vertex recovers the original items. Isolated vertices have the empty local row.")),
            Describe.Lean(DescribeId.Create("edge-label-quota-state-sum"),
                DeclarationHandle.Create("D5/S3/Geometry/Gluing/EdgeLabelQuotas.weighted_sum"),
                H("The weighted sums over both witness sets agree"),
                StatementSource.FromAuthor(F.Disp(F.Seq(
                    F.Sum, F.Underscore, F.Grp(F.SigmaLower),
                    F.Prod, F.Underscore, F.Grp(F.Id("v")),
                    F.Id("w"), F.Open, F.Id("v"), F.Comma, F.SigmaLower,
                    F.Underscore, F.Grp(F.Id("v")), F.Close,
                    F.Eq, F.Sum, F.Underscore, F.Grp(F.Id("S")),
                    F.Prod, F.Underscore, F.Grp(F.Id("i"), F.InMacro, F.Sp, F.Id("S")),
                    F.Id("w"), F.Open, F.Id("i"), F.Close))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Here the left sum is over edge labelings and the right sum is over feasible item sets. "
                    + "The equivalence preserves the product of weights because it maps "
                    + "each global labeling to its distinct vertex rows. Taking independent indeterminates "
                    + "as weights gives the finite table encoding of the graph state-sum polynomial."))),
                DescribeRole.Theorem),
            Paragraph(Text("The polynomial substitution from realized disks, the circuit verifier "
                + "and the circuit lower bounds require additional arguments.")))));
}
