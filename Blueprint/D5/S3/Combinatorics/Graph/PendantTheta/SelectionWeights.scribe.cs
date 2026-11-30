using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.PendantTheta;

internal sealed class SelectionWeightsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The weighted sum over actual vertex subsets with both terminals and a crossed path factors by the terminal leaves and path choices.",
        H("Weights of pendant theta vertex selections"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("sum-selected-weights"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Graph/PendantTheta/SelectionWeights.sum_selected_weights"),
                H("Exact sum over selected subsets"),
                StatementSource.FromAuthor(Statement()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For a natural number n, the vertex labels form the disjoint sum of Fin 4 and Fin n × Bool. "
                        + "The four left labels are the two terminals 0 and 1 and the two leaves 2 and 3. "
                        + "The right labels (i, false) and (i, true) are the two internal vertices of path i.")),
                    Paragraph(Text(
                        "Aₙ is the family of actual subsets of these labels that contain both terminals and, "
                        + "for some i in Fin n, both internal vertices of path i. Each subset S has weight z to the power |S|, "
                        + "where z is any complex number. If n is zero the selection condition is impossible, so the sum is zero.")),
                    Paragraph(Text(
                        "Splitting a subset into its left labels and its path fibers preserves the sum of the cardinalities. "
                        + "The mandatory terminals and two optional leaves give weight z²(1+z)². Each path has four subsets "
                        + "with total weight (1+z)². The three choices that omit at least one internal vertex have total weight 1+2z. "
                        + "The path choices multiply independently. Subtracting the weight of selections with no full path "
                        + "leaves exactly the selections with at least one full path."))),
                DescribeRole.Theorem))));

    private static Formula Statement()
    {
        Formula n = F.Id("n"), z = F.Id("z"), subset = F.Id("S");
        var selections = new Formula.Subscript(Seq(Mathcal, Grp(F.Id("A"))), n);
        var sum = new Formula.Subscript(Sum, Seq(subset, InMacro, selections));
        return Disp(Seq(Forall, Sp, n, InMacro, Mathbb, Grp(F.Id("N")), Comma, Sp,
            z, InMacro, Mathbb, Grp(F.Id("C")), Comma, Quad,
            sum, Sp, z, Caret, Grp(Seq(Bar, subset, Bar)), Eq,
            z, Caret, Grp(D(2)), Open, D(1), Plus, z, Close, Caret, Grp(D(2)),
            Open, Open, D(1), Plus, z, Close, Caret, Grp(Seq(D(2), n)),
            Minus, Open, D(1), Plus, D(2), z, Close, Caret, Grp(n), Close));
    }
}
