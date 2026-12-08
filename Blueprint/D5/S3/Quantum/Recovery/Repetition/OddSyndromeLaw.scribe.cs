using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.Repetition;

internal sealed class OddSyndromeLawDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Recovery/Repetition/OddSyndromeLaw.";
    private static AssessedProvenance Correlations => AssessedProvenance.FromRepo(
        LibraryNoteRef.Create("D5/L/Observer/wagner2022syndromemoments"));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Even endpoint characters determine the entire law of the observed adjacent checks.",
        H("Odd repetition syndrome law"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("syndrome-law-moments"),
                DeclarationHandle.Create(Module + "syndrome_law_moments"),
                H("Actual branch probabilities and even endpoint moments"),
                StatementSource.WithoutFormula(), Correlations,
                Blocks(Paragraph(Text(
                    "The pushforward of independent flip weights groups a word with its complement. "
                    + "Every even endpoint product is constant on the complementary pair. Its expectation "
                    + "is the product of the means on the selected sites."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("pair-moment-path"),
                DeclarationHandle.Create(Module + "pair_moment_path"),
                H("Pair observables as adjacent-check paths"),
                StatementSource.WithoutFormula(), Correlations,
                Blocks(Paragraph(Text(
                    "Let sⱼ be the sign, +1 or −1, of the check between sites j and j+1. Accumulate adjacent checks from the first site. The XOR of the two endpoint prefixes "
                    + "is the bit for the product of the signs on the intervening path. On a physical word "
                    + "this product is the product of the two endpoint signs."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("syndrome-law-iff"),
                DeclarationHandle.Create(Module + "syndrome_law_iff"),
                H("Exact consistency of a full syndrome law"),
                StatementSource.WithoutFormula(), Correlations,
                Blocks(
                    Paragraph(Text(
                        "Pair moments must equal the corresponding products of the candidate means. "
                        + "For each even endpoint set, partition it into disjoint pairs and multiply their "
                        + "pair moments. Every such partition has the same product when the pair checks pass. "
                        + "The resulting product must equal the observed character moment. The empty set "
                        + "checks total mass.")),
                    Paragraph(Text(
                        "Relative signs to the first site determine a complementary pair. A subset "
                        + "of the other sites gives a character by adjoining the first site when needed "
                        + "to make its size even. Summing products of these characters gives the diagonal "
                        + "kernel, so the exact character identities determine every syndrome probability."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("uniform-syndrome"),
                DeclarationHandle.Create(Module + "uniform_syndrome"),
                H("Uniform law from fair site signs"),
                StatementSource.WithoutFormula(), Correlations,
                Blocks(Paragraph(Text(
                    "The two words in each syndrome fiber have equal mass 2^(−2r−1) when every site is fair."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("perturbed-law-counterexample"),
                DeclarationHandle.Create(Module + "perturbed_law_counterexample"),
                H("Uniform pair moments with a nonzero four-site moment"),
                StatementSource.WithoutFormula(), Correlations,
                Blocks(Paragraph(Text(
                    "For at least five sites the law μ(s) = 2^(−2r)(1 + s₁s₃/2) on adjacent-check signs is positive and normalized. "
                    + "The character on sites {1,2,3,4} has mean 1/2. All pair moments are zero, so their required product for these four sites is zero. Orthogonality "
                    + "follows because multiplication of endpoint characters is symmetric difference."))),
                DescribeRole.Theorem))));
}
