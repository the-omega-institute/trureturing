using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutation;

internal sealed class SillsCycleLengthExpectationDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Permutation/SillsCycleLengthExpectation";
    private static readonly LibraryNoteRef Sills =
        LibraryNoteRef.Create("D5/L/PermutationPatterns/sills2019integerpartitions");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A support count proves Sills’s binomial expansion for a ranked cycle-length expectation.",
        H("Sills’s expected ranked cycle length"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("cycle-length"),
                DeclarationHandle.Create(Module + ".cycleLength"),
                H("Ranked cycle length"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Sills),
                Blocks(Paragraph(Text(
                    "List all cycle lengths of a permutation in decreasing order, including singleton cycles. "
                    + "Append zeros to the ambient size and read the requested one-based rank."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("uniform-expectation"),
                DeclarationHandle.Create(Module + ".uniformExpectation"),
                H("Uniform permutation expectation"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Sills),
                Blocks(Paragraph(Text(
                    "Sum the natural-valued statistic over the permutations of n labels and divide by "
                    + "their number. Both operations take place in the rationals."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("support-coefficient"),
                DeclarationHandle.Create(Module + ".supportCoefficient"),
                H("Coefficient for a fixed moved support"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Sills),
                Blocks(Paragraph(Text(
                    "For budget j and support size i, count the derangements of i labels for which "
                    + "i minus the total number of cycles is at most j."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("sills-equation-four-four"),
                DeclarationHandle.Create(Module + ".ranked_cycle_length_expectation"),
                H("Sills’s equation (4.4)"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Sills),
                Blocks(
                    Paragraph(Text(
                        "For each integer j ≥ 1, the coefficients a(i) are the fixed-support counts "
                        + "and are positive for 2 ≤ i ≤ 2j. For every n ≥ 2j + 1, multiply the uniform "
                        + "expectation at rank n − j by n factorial. The result is one plus the sum of "
                        + "a(i) times n choose i over 2 ≤ i ≤ 2j.")),
                    Paragraph(Text(
                        "The highest coefficient a(2j) is (2j − 1) double factorial. For j ≥ 2, "
                        + "a(2j − 1) is (2j + 1) double factorial divided by three, minus (2j − 1) "
                        + "double factorial. The low coefficients are a(2) = 1, a(3) = 2 for j ≥ 2, "
                        + "and a(4) = 9 for j ≥ 3.")),
                    Paragraph(Text(
                        "The selected rank exceeds half the ambient size. If the entry is present, "
                        + "it is a singleton cycle, so its value is the indicator of having at least "
                        + "n − j cycles. Every moved cycle uses at least two letters, giving a support "
                        + "bound of 2j. Restricting to the exact support identifies each fiber with "
                        + "the derangements counted by the corresponding coefficient.")),
                    Paragraph(Text(
                        "Pairings, with one three-cycle at odd support sizes, witness positivity. "
                        + "The only cycle types at the two largest support sizes are all pairs "
                        + "and one three-cycle with the remaining letters paired. At the stated "
                        + "low-index budgets all derangements of the given size qualify."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("sills-cycle-length-expectation"),
                    ResolutionKind.Proved)))));
}
