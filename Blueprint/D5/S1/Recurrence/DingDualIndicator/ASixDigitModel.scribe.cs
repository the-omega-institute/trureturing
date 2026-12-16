using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Recurrence.DingDualIndicator;

internal sealed class DingASixDigitModelDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Recurrence/DingDualIndicator/ASixDigitModel.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/RegularSequences/ding2026reduction");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Ding’s modulus-six indicator recurrence has a 24-coordinate digit model and three adjacent shift relations.",
        H("Digit coordinates of Ding’s modulus-six indicator sequence"),
        Blocks(
            Describe.Lean(DescribeId.Create("asix"),
                DeclarationHandle.Create(Prefix + "aSix"), H("Original recurrence"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(
                    Paragraph(Text("The initial terms are a₆(0) = 0 and a₆(1) = 1. For n ≥ 1 the even term a₆(2n) equals a₆(n). The odd term a₆(2n + 1) adds a₆(n) to a₆(n) when six divides a₆(n), and to a₆(n + 1) otherwise. https://arxiv.org/html/2612.17056v2#S10.E1"))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("digitvector"),
                DeclarationHandle.Create(Prefix + "digitVector"), H("Source digit coordinates"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("An active pair stores both consecutive values in its residue block, with simultaneous negation identifying residues modulo six. The seed and the state where the first value is divisible by six each occupy one coordinate. The eleven active pairs are (1, 0) through (1, 5), (2, 1), (2, 3), (2, 5), (3, 1), and (3, 2)."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("digitvector-even"),
                DeclarationHandle.Create(Prefix + "digitVector_even"), H("Even transition"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("At every natural index the even digit sends (u, v) to (u, u + v) in the active blocks. It fixes the seed and retains u in the divisible block."))),
                DescribeRole.Lemma),
            Describe.Lean(DescribeId.Create("digitvector-odd"),
                DeclarationHandle.Create(Prefix + "digitVector_odd"), H("Odd transition"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The odd digit sends an active pair to (u + v, v). It retains just u + v when that value is divisible by six. It takes the seed to (1, 1) and doubles u in the divisible block."))),
                DescribeRole.Lemma),
            Describe.Lean(DescribeId.Create("digitvector-read"),
                DeclarationHandle.Create(Prefix + "digitVector_read"), H("Readout"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The readout recovers a₆(n) for every n from the first entry of each active or divisible block. The seed contributes zero."))),
                DescribeRole.Lemma),
            Describe.Lean(DescribeId.Create("transition"),
                DeclarationHandle.Create(Prefix + "transition"), H("Digit pencil"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The pencil T(x) is the even matrix plus x times the odd matrix."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("selectors"),
                DeclarationHandle.Create(Prefix + "selectors"), H("Selector pencil"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The pencil H(x) is the left selector minus x times the right selector."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("selector-adjacent"),
                DeclarationHandle.Create(Prefix + "selector_adjacent"), H("Adjacent selector relation"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The left selector of the state at n equals the right selector of the state at n − 1 for n ≥ 1. At zero the left selector vanishes.")),
                    Paragraph(Text("The even step exchanges the two gcd-three parity classes on both sides of adjacency. The odd step matches the left selector after an odd digit with the right selector after an even digit. These products include the seed and transitions into and within the divisible block."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("selector-transport"),
                DeclarationHandle.Create(Prefix + "selector_transport"), H("Selector transport"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Over every commutative ring, H(x)T(x) equals H(x²) with its last two rows interchanged. The two mixed digit products cancel, and the two remaining products permute the same pair of rows."))),
                DescribeRole.Theorem))));
}
