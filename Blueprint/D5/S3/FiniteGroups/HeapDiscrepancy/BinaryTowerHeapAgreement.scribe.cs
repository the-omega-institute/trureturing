using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.FiniteGroups.HeapDiscrepancy;

internal sealed class BinaryTowerHeapAgreementDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/FiniteGroups/HeapDiscrepancy/BinaryTowerHeapAgreement";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "How many ordered triples retain their heap value when cyclic words are read bit by bit?",
        H("Cyclic and bitwise heaps on a compatible tower"),
        Blocks(
            Paragraph(Text("On two bits the triple (1,0,1) gives 2 by cyclic addition and 0 by XOR. " +
                "Count an ordered triple when its relabeled cyclic value x−y+z agrees with the XOR " +
                "of its three relabeled words. Adjacent labelings are compatible when discarding " +
                "the high bit commutes with relabeling.")),
            Describe.Lean(DescribeId.Create("binary-heap-adjacent"),
                DeclarationHandle.Create(Module + ".agreementCount_succ_bounds"),
                H("Two-sided growth for successive lifts"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At widths m, m+1 and m+2 assume both adjacent compatibilities. " +
                    "Each of the two lifts sends the two words over any fixed lower word to distinct images. " +
                    "The count at width m+2 lies between two and six times the middle count. " +
                    "In a block that agrees at width m+1, the next lift compares the parity of the outgoing signed carry " +
                    "with an affine Boolean function. Exactly two, four or six of the eight middle-bit triples pass. " +
                    "Each gives eight free choices for the newest input bits. Clearing the lowest bit at widths one, " +
                    "two and three gives compatible maps that separate the two words on each of the two lifts " +
                    "although none of the three maps is injective. Constant-zero maps give the successive ratio eight."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("binary-heap-prefix"),
                DeclarationHandle.Create(Module + ".agreementCount_prefix_le"),
                H("A bound at the end of a finite tower"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Choose labelings at each width from zero through " +
                    "m+1, compatible on every adjacent pair and injective at the terminal width. At width m+1 at most 8 times 6 to the " +
                    "power m ordered triples agree. Each permutation at width one preserves all " +
                    "eight triples. A preimage of a lifted word projects to a preimage at the preceding width. " +
                    "Thus terminal injectivity descends the finite prefix and supplies the separation on every lift."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("binary-heap-digits"),
                DeclarationHandle.Create(Module + ".agreementCount_digits"),
                H("Ordinary digits attain the bound at every width"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The identity labeling of the binary words has exactly " +
                    "8 times 6 to the power m agreements at width m+1. A surviving block has zero " +
                    "signed carry, and six of its middle-bit triples survive the next comparison. " +
                    "The first six counts are 8, 48, 288, 1728, 10368 and 62208."))),
                DescribeRole.Theorem),
            Paragraph(Text("Both truncation squares matter. At width three swap the labels 6 and 7, " +
                "fix every other label, and lift the permutation to width four with the new bit unchanged. " +
                "The upper square commutes, but the counts are 192 and 1344. For the other square, " +
                "start with ordinary digits at width three, swap 0 and 8 at width four, and take " +
                "ordinary digits at width five. The first square commutes, but the last two counts " +
                "are 1600 and 10368.")),
            Paragraph(Text("The finite-tower optimum applies to relabelings respecting every low-bit " +
                "quotient. The manuscript leaves the optimum among unrestricted bijections at orders 32 " +
                "and above undetermined. [Order-sixteen calculation and scope](https://github.com/the-omega-institute/trureturing-books/issues/1952#issuecomment-7251271592) " +
                "It derives the two-bit count before stating the adjacent " +
                "inequality, the finite-prefix bound and the sharp digit count. " +
                "[Two-sided adjacent estimate](https://github.com/the-omega-institute/trureturing/issues/35760#issuecomment-7253028061) " +
                "[Bilingual two-sided application](https://github.com/the-omega-institute/trureturing-books/issues/1952#issuecomment-7253043960) " +
                "[Carry calculation and manuscript application](https://github.com/the-omega-institute/trureturing-books/issues/1952#issuecomment-7251694396)"))),
        []));
}
