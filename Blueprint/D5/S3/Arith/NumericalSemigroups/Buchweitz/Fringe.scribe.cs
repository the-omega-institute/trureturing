using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.NumericalSemigroups.Buchweitz;

internal sealed class BuchweitzFringeDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Arith/NumericalSemigroups/Buchweitz/Fringe";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Truncated iterated sumsets of a separated fringe have a sum-of-squares cardinality.",
        H("Square counts for a separated fringe"),
        Blocks(
            Node("fringe", "The separated fringe", DescribeRole.Definition,
                "The four low points are 0, a, a+1 and a+2. For each h in Fin W, the high point is (R+1−cap(h))a+(h+1)b, where h in this expression denotes its natural-number value. All these parameters are natural numbers."),
            Node("zero_mem_fringe", "The zero summand", DescribeRole.Theorem,
                "Zero belongs to the fringe for every choice of the parameters. Padding with zeros allows sums using fewer nonzero terms to occur at a prescribed order."),
            Node("fringe_point_lt_cutoff_sub_one", "A missing point below the cutoff", DescribeRole.Theorem,
                "If R ≥ 2, b > 2R, a ≥ (W+1)b, and every cap is at least two, each fringe point x satisfies x+1 < (R+1)a. In particular the last natural number below the cutoff is absent."),
            Node("card_fringe", "Cardinality of the fringe", DescribeRole.Theorem,
                "Under the same separation and lower cap bounds, assume also that twice each cap is at most R+1. The low points and the W high points are then distinct and the fringe has size 4+W."),
            Node("card_truncated_fringe", "Square cardinality at every order", DescribeRole.Theorem,
                "Set b=2R+1 and assume a ≥ (W+1)b and 2 ≤ cap(h) with 2·cap(h) ≤ R+1 for each h. For every natural n, count sums of exactly n fringe points that are strictly below (R+1)a. The count is (min(n,R)+1)² plus the sum of min(n,cap(h))² over h in Fin W.",
                "A sum below the cutoff uses at most one high point. Separation distinguishes the residue blocks for the different high points and the block for low points alone. Within a block the successive row sizes are consecutive odd numbers, whose sum gives the corresponding square."))));

    private static DocumentBlock Node(string name, string title, DescribeRole role, params string[] paragraphs) =>
        Describe.Lean(DescribeId.Create(name.Replace('_', '-')), DeclarationHandle.Create(Module + "." + name),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(paragraphs.Select(paragraph => Paragraph(Text(paragraph))).ToArray()), role);
}
