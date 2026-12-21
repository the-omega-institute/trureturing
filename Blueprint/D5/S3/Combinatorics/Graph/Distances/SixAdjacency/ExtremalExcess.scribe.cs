using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Distances.SixAdjacency;

internal sealed class ExtremalExcessDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/Distances/SixAdjacency/ExtremalExcess.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/GraphMetrics/khanhayathaidar2026adjacencyjoins");
    private static readonly Formula Budget = F.Id("s");
    private static readonly Formula Depth = F.Id("d");
    private static readonly Formula Naturals = Seq(Mathbb, Grp(F.Id("N")));
    private static readonly Formula Excess = Seq(new Formula.Subscript(F.Id("E"), D(6)), Open, Budget, Close);
    private static readonly Formula BudgetSquared = new Formula.Power(Budget, D(2));
    private static readonly Formula Coefficient = new Formula.Fraction(D(1), D(1, 2));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The sharp quadratic leading coefficient of the six-adjacency join excess.",
        H("The six-adjacency join excess"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("six-adjacency-extremal-excess"),
                DeclarationHandle.Create(Owner + "E6"),
                H("The extremal excess at a natural budget"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "Take the real supremum of the excess over finite simple graphs of positive order "
                    + "with base six-adjacency dimension at most the budget and a feasible six-adjacency "
                    + "generator of the join. Disconnected graphs are included. Both dimensions "
                    + "are attained natural numbers on this class, and the excess is their nonnegative difference. "
                    + "The class is nonempty for every budget at least nine."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("six-adjacency-excess-upper"),
                DeclarationHandle.Create(Owner + "E6_upper"),
                H("Finite upper bound"),
                StatementSource.FromAuthor(Disp(Seq(BudgetPremise(), Excess, Sp, Leq, Sp,
                    new Formula.Fraction(BudgetSquared, D(1, 2)), Sp, Plus, Sp, D(1, 0), Budget,
                    Sp, Plus, Sp, D(6)))),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "The repair counts each four-element outside set by its six unordered pairs. "
                    + "The repairs for the other deficient vertices cost at most a linear term."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("six-adjacency-excess-lower"),
                DeclarationHandle.Create(Owner + "E6_lower"),
                H("Finite lower bound at fixed depth"),
                StatementSource.FromAuthor(Disp(Seq(
                    Forall, Sp, Depth, Sp, InMacro, Sp, Naturals, Comma, Sp, BudgetPremise(),
                    Open, Coefficient, Sp, Minus, Sp, new Formula.Fraction(D(1),
                        Seq(D(1, 2), Sp, Cdot, Sp, new Formula.Power(D(4), Depth))), Close,
                    BudgetSquared, Sp, Minus, Sp, Open, D(6), Sp, Plus, Sp, D(2), Depth, Close, Budget,
                    Sp, Leq, Sp, Excess))),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "Use nine times the integer part of the budget divided by nine as the number of old points. "
                    + "At depth d, the recursive packing covers all but a bounded fraction of the pairs and a linear error. "
                    + "Remove blocks that repeat a copy. For each retained block, the tight apex pair forces its "
                    + "block vertex into every join generator. The retained block count gives the excess lower bound."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("six-adjacency-sharp-coefficient"),
                DeclarationHandle.Create(Owner + "tendsto_E6_div_sq"),
                H("Exact quadratic coefficient"),
                StatementSource.FromAuthor(Disp(Seq(
                    Lim, Underscore, Grp(Budget, Sp, InMacro, Sp, Naturals, Comma, Sp, Budget, Sp, To, Sp, Infty),
                    Sp, new Formula.Fraction(Excess, BudgetSquared), Sp, Eq, Sp, Coefficient))),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "For any positive error, fix the packing depth so that its deficit in the quadratic coefficient "
                    + "is smaller than half the error. For that depth, division by the square of the budget "
                    + "makes the linear errors in the finite lower and upper bounds tend to zero. "
                    + "This gives the leading constant at multiplicity six in the authors' section 9 question."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("khan-hayat-haidar-2026-six-adjacency-leading-constant"),
                    ResolutionKind.Proved))),
        []));

    private static Formula BudgetPremise() =>
        Seq(Forall, Sp, Budget, Sp, InMacro, Sp, Naturals, Comma, Sp,
            D(9), Sp, Leq, Sp, Budget, Sp, Implies, Sp);
}
