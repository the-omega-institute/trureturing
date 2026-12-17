using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Saturation;

internal sealed class CodimensionOneSubcubeDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For dimensions at least three, the minimum edge count of a subcube-facet-saturated graph is the cube edge count minus one more than the dimension.",
        H("Ordinary saturation by cube facets"),
        Blocks(Describe.Lean(
            DescribeId.Create("codimension-one-saturation"),
            DeclarationHandle.Create("D5/S3/Combinatorics/Graph/Saturation/CodimensionOneSubcube.codimension_one_saturation"),
            H("The minimum number of retained edges"),
            StatementSource.FromAuthor(Statement()),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text("Let Q denote the Boolean cube graph, with edges joining vertices that differ in one coordinate. "
                    + "For the displayed minimum, a graph G spans Q of dimension d. It avoids ordinary copies of "
                    + "the cube of dimension d minus one, and adding any missing host edge creates a copy. "
                    + "The minimum is attained and bounds the cardinality of the edge set of every such G. "
                    + "The dimension-two boundary can be checked by hand. The forbidden one-dimensional cube is a single edge. "
                    + "The edgeless spanning graph is then the unique saturated graph, with zero edges. "
                    + "The displayed expression gives one in that dimension.")),
                Paragraph(Text("Each forbidden copy in the host is a coordinate facet. The deleted edges meet every facet, "
                    + "and each deleted edge lies alone in some facet. Choose one such facet for each deleted edge. "
                    + "If both facets at one coordinate are chosen, every deleted edge besides their two witnesses varies in that coordinate. "
                    + "With at least five deletions, two different coordinates therefore cannot both have two chosen facets. "
                    + "At most four deletions already satisfy the bound for d at least three. "
                    + "There are at most d plus one deletions.")),
                Paragraph(Text("To attain the bound, delete a direction-zero edge at each unit word in the remaining coordinates, "
                    + "and one direction-one edge at the zero word of each zero-coordinate layer. "
                    + "Each direction-zero edge is alone in the high facet corresponding to its unit word. "
                    + "The direction-one edges are alone in their respective layers. Each other low facet contains a direction-zero edge."))),
            DescribeRole.Theorem))));

    private static Formula Statement()
    {
        Formula d = F.Id("d"), g = F.Id("G");
        Formula previous = Seq(d, Sp, Minus, Sp, D(1));
        Formula complete = Seq(d, Sp, Times, Sp, new Formula.Power(D(2), previous));
        Formula minimum = Seq(complete, Sp, Minus, Sp, Open, d, Plus, D(1), Close);
        Formula graphClass = Call("Saturated", g, d, previous);
        Formula edgeCount = Call("EdgeCount", g);
        return Disp(Seq(Forall, Sp, d, Colon, Seq(Mathbb, Grp(F.Id("N"))), Comma, Sp,
            D(3), Sp, Leq, Sp, d, Sp, Rightarrow, Sp,
            minimum, Sp, Eq, Sp, Call("Least", Seq(OpenBrace, edgeCount, Sp, Mid, Sp, graphClass, CloseBrace))));
    }
}
