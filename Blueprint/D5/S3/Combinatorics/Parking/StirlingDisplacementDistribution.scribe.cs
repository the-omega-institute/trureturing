using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Parking;

internal sealed class StirlingDisplacementDistributionDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Parking/StirlingDisplacementDistribution.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/PermutationPatterns/colmenarejo2024lucky");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A recurrence gives the attainable displacement compositions and their fibre sizes.",
        H("The displacement distribution of Stirling permutations"),
        Blocks(
            Paragraph(Text("A Stirling word of order n has two copies of each label from 1 to n, "
                + "with only larger labels between the two copies. Cars arrive in word order and "
                + "take the first vacant spot at or above their preference. The displacement "
                + "composition lists the occupied spot minus the preference for each arrival.")),
            Paragraph(Text("The frozen result for journal Problem 48 shows that every allowed "
                + "number of nonzero entries occurs for each positive order. Problem 5 in "
                + "Section 6 of the arXiv preprint asks for the full set of lists. "),
                Ref("D5/S3/Combinatorics/StirlingLuckyDisplacementSpectrum.result")),
            Describe.Lean(DescribeId.Create("displacement-support"),
                DeclarationHandle.Create(Prefix + "displacementSupport"),
                H("Projecting to displacement compositions"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A state records the displacement list and one overflow bit "
                    + "per arrival, set when the occupied spot exceeds the current order. Start "
                    + "at order zero with both lists empty. At each order, apply the insertion "
                    + "update at every cut of each reachable state. The support is the finite set "
                    + "of displacement lists obtained by dropping the overflow bits."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("displacement-weight"),
                DeclarationHandle.Create(Prefix + "displacementWeight"),
                H("Counting words above each displacement composition"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The empty state has weight one. Each cut contributes the "
                    + "full weight of its predecessor state to the successor, even if another "
                    + "cut reaches the same successor. For a list d, sum the resulting weights "
                    + "over all states with displacement list d. An empty sum is zero."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("exact-displacement-distribution"),
                DeclarationHandle.Create(Prefix + "result"),
                H("The recurrence gives the exact support and fibre sizes"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("For every natural order n, the support equals the image "
                        + "of displacement on all Stirling words of order n. Its cardinality "
                        + "counts the distinct displacement compositions. For every list d of "
                        + "natural numbers, the projected weight is the number of words with "
                        + "displacement d. This last equality answers the enumeration part of "
                        + "Problem 6. The orbit question is outside the theorem's scope.")),
                    Paragraph(Text("Remove the adjacent pair of largest labels to recover a "
                        + "unique smaller word and insertion cut. Parking at or below the old "
                        + "cutoff n is preserved for old cars. The cars above n occupy "
                        + "consecutive spots in arrival order. If r old overflow cars precede "
                        + "the cut, the new cars take spots n + r + 1 and n + r + 2 with "
                        + "preference n + 1, so their displacements are r and r + 1. Each old "
                        + "overflow car after the cut gains two units of displacement. All "
                        + "other old displacements stay the same.")),
                    Paragraph(Text("For the overflow bits, insert two ones at the cut and "
                        + "clear the first one of the resulting list because that arrival "
                        + "parks at n + 1. The insertion bijection transfers reachability "
                        + "and multiplicity at each order. Projecting the reached states and "
                        + "summing their weights gives the two equalities."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(ProblemSlugRef.Create("stirling-displacement-distribution"),
                    ResolutionKind.Proved))), []));
}
