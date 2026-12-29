using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Parking;

internal sealed class StirlingLuckyCountDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Parking/StirlingLuckyCount.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/PermutationPatterns/colmenarejo2024lucky");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An exact recurrence for the number of Stirling permutations with a prescribed lucky count.",
        H("Counting Stirling permutations by number of lucky cars"),
        Blocks(
            Describe.Lean(DescribeId.Create("lucky-count"),
                DeclarationHandle.Create(Prefix + "luckyCount"),
                H("Stirling permutations with a prescribed lucky count"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text("A car is lucky when it occupies its preferred spot. "
                    + "For order n and count k, count the words whose displacement composition has "
                    + "k zero entries. Problem 49 asks for the intermediate counts between one and n."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("overflow-state-recurrence"),
                DeclarationHandle.Create(Prefix + "distribution"),
                H("The recurrence on overflow vectors"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Record whether each arrival parked above the largest label, along "
                    + "with the number of lucky cars. The empty word has an empty vector and zero lucky cars. "
                    + "For each cut, insert two ones into the vector and replace its first one by zero. "
                    + "Increase the lucky count exactly when that first one belongs to the inserted pair. "
                    + "Add the old state's multiplicity to the resulting state at the next order."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("sum-overflow-vectors"),
                DeclarationHandle.Create(Prefix + "recurrenceCount"),
                H("Summing over the overflow vectors"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For count k at order n, sum the state multiplicities with that "
                    + "count over every binary vector of length 2n."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("exact-lucky-count"),
                DeclarationHandle.Create(Prefix + "result"),
                H("The recurrence gives the exact count"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Summing the recurrence at order n over all vectors with lucky count k "
                        + "gives the number of order-n Stirling permutations with k lucky cars. "
                        + "Counts greater than the word length are zero.")),
                    Paragraph(Text("The two copies of the largest letter are adjacent. Removing them recovers "
                        + "a unique smaller word and insertion cut. Inserting the pair leaves all old parking "
                        + "decisions at or below the old largest label unchanged. The inserted cars and old "
                        + "overflow cars occupy the upper spots in arrival order. The first such arrival "
                        + "takes the new largest label, which explains both the vector update and the change "
                        + "in luck. The insertion bijection therefore transfers the state counts exactly."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(ProblemSlugRef.Create("stirling-lucky-car-count"),
                    ResolutionKind.Proved))), []));
}
