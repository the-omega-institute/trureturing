using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Distances.EightAdjacency;

internal sealed class ExtremalExcessDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/Distances/EightAdjacency/ExtremalExcess.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/GraphMetrics/khanhayathaidar2026adjacencyjoins");
    private static readonly Formula Budget = F.Id("s");
    private static readonly Formula Naturals = Seq(Mathbb, Grp(F.Id("N")));
    private static readonly Formula Excess = Seq(new Formula.Subscript(F.Id("E"), D(8)), Open, Budget, Close);
    private static readonly Formula BudgetCubed = new Formula.Power(Budget, D(3));
    private static readonly Formula Coefficient = new Formula.Fraction(D(1), D(1, 2, 0));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The sharp cubic coefficient of the eight-adjacency join excess.",
        H("The eight-adjacency join excess"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("eight-adjacency-excess-values"),
                DeclarationHandle.Create(Owner + "excessValuesEight"),
                H("Graphs eligible at a natural budget"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "Include every finite positive-order simple graph with base eight-adjacency dimension "
                    + "at most the budget and a feasible eight-adjacency generator of its one-vertex join. "
                    + "Disconnected graphs are included. Both dimensions are finite on this class. "
                    + "The excess is the join dimension minus the base dimension."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("eight-adjacency-extremal-excess"),
                DeclarationHandle.Create(Owner + "E8"),
                H("The extremal excess"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("Take the real supremum of the excess values at the given budget."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("eight-adjacency-excess-upper"),
                DeclarationHandle.Create(Owner + "E8_upper"),
                H("Finite upper bound"),
                StatementSource.FromAuthor(Disp(Seq(D(4, 0, 2), Sp, Leq, Sp, Budget, Sp, Implies, Sp,
                    Excess, Sp, Leq, Sp, new Formula.Fraction(BudgetCubed, D(1, 2, 0)), Sp, Plus, Sp,
                    new Formula.Fraction(D(7), D(2)), new Formula.Power(Budget, D(2)), Sp, Plus, Sp,
                    D(7), Budget, Sp, Plus, Sp, D(8)))),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "The repair counts each six-point deficiency by its twenty unordered triples. "
                    + "The remaining repairs contribute at most a quadratic term."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("eight-adjacency-excess-lower"),
                DeclarationHandle.Create(Owner + "E8_lower"),
                H("Finite lower bound at fixed projective line size"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "For each positive integer d put r equal to five to the power d plus one. At every "
                    + "natural budget s of at least 67 times r, the excess is at least one over 120 minus "
                    + "one over 40r, times the cube of s, minus 2010r over 40 times the square of s. "
                    + "Use r groups of size 67 times one plus a multiple of 30, taking the largest such "
                    + "size that fits the budget. Each group splits into full copies of the 67-point graph. "
                    + "The transversal blocks meet each copy at most once. Every block contributes a forced "
                    + "vertex, so the count is the number of master blocks times the cube of the group size."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("eight-adjacency-sharp-coefficient"),
                DeclarationHandle.Create(Owner + "tendsto_E8_div_cube"),
                H("Exact cubic coefficient"),
                StatementSource.FromAuthor(Disp(Seq(
                    Lim, Underscore, Grp(Budget, Sp, InMacro, Sp, Naturals, Comma, Sp, Budget, Sp, To, Sp, Infty),
                    Sp, new Formula.Fraction(Excess, BudgetCubed), Sp, Eq, Sp, Coefficient))),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "Fix a projective line large enough for the desired accuracy in the leading coefficient. "
                    + "At that size the normalized quadratic errors tend to zero through the natural budgets. "
                    + "The resulting coefficient answers the authors' section 9 question at multiplicity eight."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("khan-hayat-haidar-2026-eight-adjacency-leading-constant"),
                    ResolutionKind.Proved))),
        []));
}
