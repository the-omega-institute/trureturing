using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutations;

internal sealed class MarkedCycleCountDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Permutations/MarkedCycleCount.";

    private static LibraryNoteRef MarkedReturns =>
        LibraryNoteRef.Create("D5/L/Combinatorics/gonczarowski2014spannedcycles");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Counts permutations with two ordered marks by cycle lengths, directed gap and separation of the marked neighborhoods.",
        H("Two Ordered Marks in a Permutation"),
        Blocks(
            Describe.Lean(DescribeId.Create("marked-permutation"),
                DeclarationHandle.Create(Owner + "MarkedPerm"), H("Ordered marks"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The object consists of a permutation, a first mark and a second mark."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("permutation-cycle-period"),
                DeclarationHandle.Create(Owner + "period"), H("Cycle length"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The cycle length is the least positive time at which iteration returns to the marked point. Mathlib assigns zero when there is no positive return."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("marked-common-cycle"),
                DeclarationHandle.Create(Owner + "SameCycleGap"), H("Common cycle and directed gap"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The first mark has the specified cycle length, and the specified number of forward iterates sends it to the second mark."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("marked-distinct-cycles"),
                DeclarationHandle.Create(Owner + "DistinctCycleLengths"), H("Distinct ordered cycles"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Each mark has its specified cycle length, and no forward iterate of the first reaches the second. The marks order the two cycles even if their lengths agree."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("marked-pair-legal"),
                DeclarationHandle.Create(Owner + "Legal"), H("Distinct marks of period at least three"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The marks differ, and two applications of the permutation fix neither mark. On a finite carrier this means each marked cycle has length at least three."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("separated-mark-neighborhoods"),
                DeclarationHandle.Create(Owner + "Separate"), H("Separated neighborhoods"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The predecessor, mark and successor of each mark give six distinct entries."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("marks-in-same-cycle"),
                DeclarationHandle.Create(Owner + "InSameCycle"), H("Forward reachability"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A forward iterate of the first mark reaches the second."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("count-common-cycle-gap"),
                DeclarationHandle.Create(Owner + "count_one"), H("Count at a fixed common cycle length and gap"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(MarkedReturns),
                Blocks(
                    Paragraph(Text("The common cycle has positive length at most the ambient size, and the directed gap is smaller than the cycle length. Each such class contains exactly one ambient factorial of marked permutations. A gap of zero counts coincident marks.")),
                    Paragraph(Text("Number the cycle from its first mark. An injection of these positions into the carrier gives the cycle and both marks, and the permutation on the unused labels is unrestricted. Iteration from the mark recovers the injection. The injection count times the factorial of the complement size is the ambient factorial.")),
                    Paragraph(Text("At cycle length at least three, applying the permutation to the two neighborhoods turns each triple into three consecutive forward iterates without changing distinctness. Their disjointness is equivalent to each directed gap being at least three."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("count-distinct-mark-cycles"),
                DeclarationHandle.Create(Owner + "count_two"), H("Count at fixed distinct-cycle lengths"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(MarkedReturns),
                Blocks(
                    Paragraph(Text("For two positive ordered cycle lengths with sum at most the carrier size, this class again has one ambient factorial of elements.")),
                    Paragraph(Text("Number each cycle from its own mark and inject the disjoint union of positions into the carrier. Both prescribed cycles and the free complement permutation are then recovered uniquely. The two neighborhoods have six distinct entries whenever both cycles have length at least three."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("marked-cycle-counts"),
                DeclarationHandle.Create(Owner + "total_counts"), H("Totals and separated counts"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For a carrier of size at least four, sum over the cycle length and the positive directed gap in the common-cycle case, or over the two ordered lengths in the distinct-cycle case. Every class contributes one ambient factorial.")),
                    Paragraph(Text("The common-cycle keys are increasing pairs of positions, with the unique key for a cycle of length two removed. The separated common-cycle keys shift to increasing pairs with four fewer available positions. The ordered lengths in distinct cycles also index increasing pairs on that smaller set, by recording the first length and the total length with the respective offsets.")),
                    Paragraph(Text("The two separated counts are equal. Six distinct neighborhood entries require at least six ambient labels. The total formula starts at four labels. On three labels the two oriented three-cycles give twelve ordered marked permutations, while the displayed coefficient would give eighteen."))),
                DescribeRole.Theorem))));
}
