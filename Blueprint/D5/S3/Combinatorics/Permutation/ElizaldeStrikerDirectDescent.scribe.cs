using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutation;

internal sealed class ElizaldeStrikerDirectDescentDocument : IScribeDocumentDefinition
{
    private const string Root = "D5/S3/Combinatorics/Permutation/ElizaldeStrikerDirectDescent.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Descent/elizaldestriker2026rowmotion");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A direct bijection transports descent positions between natural labelings.",
        H("Descent positions under a change of natural labeling"),
        Blocks(
            Paragraph(Text("Let P be a poset with n elements. A linear extension is an order-preserving "
                + "bijection from P to the chain of n positions. A natural labeling is a chosen linear "
                + "extension. Read its labels in the order specified by an input extension t. "
                + "The descent set consists of the positions where a label exceeds the following label. "
                + "Lean counts positions from zero, so adding one recovers the paper's indices.")),
            Describe.Lean(DescribeId.Create("elizalde-striker-direct-descent-transport"),
                DeclarationHandle.Create(Root + "direct_transport"),
                H("Direct descent transport"),
                StatementSource.FromAuthor(Disp(Conclusion())),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The bijection F takes two natural labelings u and v as parameters. "
                        + "Scan the target order v from left to right. Move each next element left to its "
                        + "target position by adjacent crossings. Each crossed pair appears in opposite "
                        + "orders in the current and target labelings, so its elements are incomparable.")),
                    Paragraph(Text("At each crossing, exchange the two elements of the input extension "
                        + "if they occur consecutively there. In that case swapping both the labels and "
                        + "their positions preserves the entire reading word. If the elements are "
                        + "separated in the extension, no adjacent comparison compares them to each "
                        + "other. Their consecutive labels have the same order relation to any third "
                        + "label, so every descent position is preserved in this case as well.")),
                    Paragraph(Text("Each exchange is an involution. The inverse of F applies the same "
                        + "exchanges in reverse order. An empty or singleton poset permits no crossing, "
                        + "so F is the identity. Equality of descent-position sets gives equality of "
                        + "their cardinalities as asked in Problem 5.2.")),
                    Paragraph(Text("Stanley's P-partition theory gives descent-count equidistribution, "
                        + "and Gessel's quasisymmetric functions give the set-valued equidistribution. "
                        + "Elizalde's Proposition 7.2 gives a bijection by recursive correction over "
                        + "proper subsets of the descent set. Here the sequence of operations depends "
                        + "only on the two labelings, and each operation transports the descent set."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("elizalde-striker-2026-direct-descent-problem-5-2"), ResolutionKind.Proved)))));

    private static Formula Apply(string name, params Formula[] args) =>
        new Formula.Apply(F.Id(name), [.. args]);

    private static Formula Conclusion()
    {
        Formula u = F.Id("u"), v = F.Id("v"), t = F.Id("t");
        var transport = Apply("F", u, v);
        var descents = Equal(Apply("Des", v, Apply("F", u, v, t)), Apply("Des", u, t));
        var small = new Formula.Relation(F.Id("n"), FormulaRelationOperator.LessThanOrEqual, D(1));
        var identity = new Formula.Logic(small, FormulaLogicOperator.Implies,
            Equal(transport, F.Id("id")));
        return new Formula.Logic(descents, FormulaLogicOperator.And, Seq(Open, identity, Close));
    }
}
