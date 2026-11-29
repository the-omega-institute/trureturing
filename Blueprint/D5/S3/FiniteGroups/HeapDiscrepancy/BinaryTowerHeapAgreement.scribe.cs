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
                    "Write N = 2^m for the number of low words and A for the ordered agreement count. " +
                    "Then 2A(Q) + 32(2N²−N) ≤ A(R) ≤ 6A(Q) for the middle and top maps Q and R. " +
                    "In a block that agrees at width m+1, the next lift compares the parity of the outgoing signed carry " +
                    "with an affine Boolean function. Exactly two, four or six of the eight middle-bit triples pass. " +
                    "Each gives eight free choices for the newest input bits. When the first two or last two low words " +
                    "coincide, all eight middle choices agree and precisely six survive the outgoing carry. " +
                    "Each of these 2N²−N blocks supplies 48 top agreements, an excess of 32 over twice eight. " +
                    "At m = 0 both endpoints equal 48 for every admissible pair of lifts. Clearing the lowest bit at widths one, " +
                    "two and three gives compatible maps that separate the two words on each of the two lifts " +
                    "although none of the three maps is injective. Constant-zero maps give the successive ratio eight."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("binary-heap-prefix"),
                DeclarationHandle.Create(Module + ".agreementCount_prefix_le"),
                H("A bound at the end of a finite tower"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Choose labelings on the binary words through width m+1. " +
                    "For each lift from positive width j to j+1 the labelings commute with deletion of the " +
                    "top bit, and the two words over every shorter word have distinct images. At width m+1 " +
                    "at most 8 times 6 to the power m ordered triples agree. The labeling at width one can " +
                    "be constant. At width one there are eight triples in all. At width two the carry test " +
                    "on the single width-zero block gives at most 48. Each subsequent step multiplies the " +
                    "upper estimate by six. Clearing the lowest bit gives a noninjective example at every " +
                    "positive width. A terminal injection on a compatible prefix implies the separation " +
                    "hypothesis by finite surjective descent."))),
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
                "[Repeated-pair block count](https://github.com/the-omega-institute/trureturing/issues/35760#issuecomment-7253468876) " +
                "[Two-sided adjacent estimate](https://github.com/the-omega-institute/trureturing/issues/35760#issuecomment-7253028061) " +
                "[A noninjective finite prefix](https://github.com/the-omega-institute/trureturing-books/issues/1952#issuecomment-7253795555) " +
                "[Positive-width fiber separation](https://github.com/the-omega-institute/trureturing/issues/35760#issuecomment-7253781263) " +
                "[Bilingual repeated-pair examples](https://github.com/the-omega-institute/trureturing-books/issues/1952#issuecomment-7253606658) " +
                "[Carry calculation and manuscript application](https://github.com/the-omega-institute/trureturing-books/issues/1952#issuecomment-7251694396)"))),
        []));
}
