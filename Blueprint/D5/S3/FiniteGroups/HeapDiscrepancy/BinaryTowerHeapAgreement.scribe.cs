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
                Blocks(Paragraph(Text("Label the four words 0,1,2,3 by a,b,c,d. Let e₀ and e₁ indicate " +
                    "equality of the first and second antipodal label pairs, and s indicate zero XOR " +
                    "of all four labels. Their exact agreement count is 32 + 8e₀ + 8e₁ + 16s. " +
                    "The count is at most 48 exactly when at least one antipodal pair is separated. " +
                    "For a compatible separating lift R of the four-word map Q, the eight-word count " +
                    "satisfies A(R) = 4A(Q) + 96. For a low triple (x,y,z), group its four word indices " +
                    "x, y, z, x−y+z (mod 4) by the set of indices occurring an odd number of times. " +
                    "This gives both identities, including when different indices have equal labels. The four labels (0,0,0,1) " +
                    "give 40 agreements and every compatible separating lift gives 256. " +
                    "For a finite prefix, assume the antipodal condition whenever width two occurs " +
                    "and compatibility and fiber separation on each lift from widths j ≥ 2. " +
                    "The one-bit labeling may be arbitrary. At width m+1 at most 8 times 6 to the " +
                    "power m ordered triples agree. The four- and eight-word counts start the induction, " +
                    "and the adjacent upper bound supplies each subsequent step."))),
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
            Paragraph(Text("For the individual separation assumptions, take low labels (0,0). " +
                "Without middle separation, middle labels (2,0,0,0) and top labels " +
                "(6,4,4,4,2,0,0,0) give 40 and 256 agreements, outside both adjacent endpoints. " +
                "Without top separation, middle labels (2,2,0,0) have 48 agreements. Top labels " +
                "(2,2,0,0,2,2,0,0) give 384 above the upper endpoint, and (6,2,0,0,2,2,0,0) " +
                "give 264 below the lower endpoint.")),
            Paragraph(Text("Both truncation squares matter. At width three swap the labels 6 and 7, " +
                "fix every other label, and lift the permutation to width four with the new bit unchanged. " +
                "The upper square commutes, but the counts are 192 and 1344. For the other square, " +
                "start with ordinary digits at width three, swap 0 and 8 at width four, and take " +
                "ordinary digits at width five. The first square commutes, but the last two counts " +
                "are 1600 and 10368.")),
            Paragraph(Text("Ordinary digits attain the finite-tower maximum when at least one antipodal " +
                "pair on four words has distinct labels and every lift from width two onward commutes " +
                "with truncation and separates its fibers. At width one the labeling is arbitrary. " +
                "The constant-zero labeling on four words gives 64 agreements and violates the antipodal condition. The manuscript leaves the optimum among unrestricted bijections at orders 32 " +
                "and above undetermined. [Order-sixteen calculation and scope](https://github.com/the-omega-institute/trureturing-books/issues/1952#issuecomment-7251271592) " +
                "It derives the two-bit count before stating the adjacent " +
                "inequality, the finite-prefix bound and the sharp digit count. " +
                "[Repeated-pair block count](https://github.com/the-omega-institute/trureturing/issues/35760#issuecomment-7253468876) " +
                "[Two-sided adjacent estimate](https://github.com/the-omega-institute/trureturing/issues/35760#issuecomment-7253028061) " +
                "[Four-word crossover](https://github.com/the-omega-institute/trureturing/issues/35760#issuecomment-7254009382) " +
                "[Four-word book example](https://github.com/the-omega-institute/trureturing-books/issues/1952#issuecomment-7254050847) " +
                "[A noninjective finite prefix](https://github.com/the-omega-institute/trureturing-books/issues/1952#issuecomment-7253795555) " +
                "[Positive-width fiber separation](https://github.com/the-omega-institute/trureturing/issues/35760#issuecomment-7253781263) " +
                "[Bilingual repeated-pair examples](https://github.com/the-omega-institute/trureturing-books/issues/1952#issuecomment-7253606658) " +
                "[Carry calculation and manuscript application](https://github.com/the-omega-institute/trureturing-books/issues/1952#issuecomment-7251694396)"))),
        []));
}
