using StrataLint.Engine;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Poset.AtlasThickness;

internal sealed class ChartCountingDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Poset/AtlasThickness/ChartCounting";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/felsner2026navigating");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module, "Each plane map is tight on at most two to the word length lower words.",
            "evidence-not-specified-by-formal-manifest",
            Anchor.ParseCanonical("mathlib/module/Mathlib.Algebra.Order.BigOperators.Group.Finset")),
        H("Counting tight lower words in plane charts"),
        Blocks(
            Describe.Lean(DescribeId.Create("tight-word"), DeclarationHandle.Create(Module + ".Tight"),
                H("Tightness on one word"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "For a real coordinate pair assigned to each word, a word x is tight if for every word y, "
                    + "the order comparison from x to y holds exactly when both coordinates at x are at most those at y. "
                    + "This is the upper-set test in §1 of Felsner, Hodor, Ortali and Wolff, arXiv:2605.20877v3. "
                    + "The comparison includes equality and allows coordinate ties."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("plane-atlas"), DeclarationHandle.Create(Module + ".IsAtlas"),
                H("A family of charts covers every word"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "A family indexed by Fin k is an atlas if each map into the real plane is injective "
                    + "and each word is tight in at least one map. This specializes the plane-atlas definition in §1 to the word poset."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("atlas-card-bound"), DeclarationHandle.Create(Module + ".atlas_card_bound"),
                H("A chart covers at most two branches at each prefix"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For any word length m and any atlas with k maps, the theorem gives "),
                        Math(new Formula.Relation(new Formula.Power(Num(3), Id("m")),
                            FormulaRelationOperator.LessThanOrEqual,
                            Multiply(Id("k"), new Formula.Power(Num(2), Id("m"))))), Text(".")),
                    Paragraph(Text(
                        "If tight lower words occur in all three first-letter branches of a map, choose one from each and "
                        + "compare them with the three upper first letters on a fixed tail. Every crossed comparison is weak "
                        + "dominance. Each diagonal fails in some coordinate, and any two failures on the same coordinate "
                        + "would make a strict cycle with the crossed comparisons. This is the obstruction of Lemma 3.16 "
                        + "applied to the first-letter branches.")),
                    Paragraph(Text(
                        "A tight word remains tight on restricting the map to its own branch. Induction gives at most "
                        + "2 to the power m tight all-lower words in each map, starting with the single empty word at length zero. "
                        + "The k maps must cover all 3 to the power m all-lower words, so the union bound gives the stated inequality."))),
                DescribeRole.Theorem))));
}
