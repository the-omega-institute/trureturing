using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Polycubes;

internal sealed class Formula42AddressDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Polycubes/Formula42Address.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Typed binary addresses and their physical placement in the 64-bit tile.",
        H("Formula 42 Addresses"),
        Blocks(
            DescribeResult("address_round_trips", "The four address slices",
                "The address decoders and encoders are inverse on both sides. The tagged "
                + "slices have 16, 16, 8 and 2 members. They contain a spatial triple with a throat bit, a binary gate, a spatial "
                + "triple, and a polarity bit. They start at 0, 16, 32, and 40 respectively. "
                + "Voxel coordinates are ordered least significant first. Gate bits are "
                + "ordered by inputs 00, 01, 10, 11."),
            DescribeResult("gate_round_trips", "Cells and two-input truth tables",
                "Every cell is recovered by converting it to a gate and back, and every gate "
                + "is recovered in the other direction. Cells indexed by 7 and 6 give NAND "
                + "and XOR. On natural dimensions, the capacity equation equates the cells "
                + "with the gates exactly at dimension 3."),
            DescribeResult("prefix_staircase", "Physical address swap and prefix carry",
                "The physical address map is an involution on the first 42 slots. It "
                + "interchanges the first two 16-site slabs and fixes slots 32 through 41. "
                + "The four prefix masks have populations 16, 16, 8, and 2. They are "
                + "pairwise disjoint, and the second contains bit 21. Their union is the "
                + "42-bit prefix lying in the chair body. Adding one gives bit 42. Its "
                + "22-bit complement has three disjoint pieces with populations 1, 7, "
                + "and 14, namely the pinhole, collar, and upper sites of the body. The cell and polarity branches total 18, while gates and spatial triples total 24. The six-bit complement of 42 is 21, with 21 = 9 + 12."))));

    private static DocumentBlock.Describe DescribeResult(string name, string title, string prose) =>
        Describe.Lean(DescribeId.Create(name.Replace('_', '-')),
            DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
