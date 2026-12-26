using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ObserverMemory.FeistelCells;

internal sealed class ThreeAxisRecordsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/ObserverMemory/FeistelCells/ThreeAxisRecords.";

    private static Formula Mod3 { get; } = Seq(Mathbb, Grp(F.Id("Z")), Slash, D(3));

    private static Formula Naturals { get; } = Seq(Mathbb, Grp(F.Id("N")));

    private static Formula Tick { get; } = Seq(Operatorname, Grp(F.Id("ringTick")), Underscore, Grp(F.Id("E")));

    private static Formula Output { get; } = Seq(Operatorname, Grp(F.Id("output")));

    private static Formula ThreeStates { get; } = Seq(Operatorname, Grp(F.Id("State")), Open, D(3), Close);

    private static Formula Class { get; } =
        Seq(OpenBrace, F.Id("s"), Apos, Sp, InMacro, Sp, ThreeStates, Sp, Mid, Sp, Operatorname,
            Grp(F.Id("SameRecord")), Underscore, Grp(F.Id("E")), Open, F.Id("s"), Comma, Sp, F.Id("s"), Apos,
            Close, CloseBrace);

    private static Formula Letter { get; } =
        Seq(Open, F.Id("x"), Sp, InMacro, Sp, Operatorname, Grp(F.Id("Unit")), Sp, Mapsto, Sp, Tick, Close);

    private static DocumentBlock.Describe Entry(string id, string name, string title, Formula statement,
        DescribeRole role, AssessedProvenance provenance, params string[] narrative) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.FromAuthor(Disp(statement)), provenance,
            Blocks([.. narrative.Select(text => Paragraph(Text(text)))]), role);

    private static LibraryNoteRef Moore { get; } =
        LibraryNoteRef.Create("D5/L/ProcessReconstruction/moore1956gedanken");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For three axes every class of states with the same record under a constant flux is a single "
        + "state or a pair. The number of different records is 4033, 4066, 4087 or 4096 when the flux has "
        + "zero, one, two or three bits equal to 1.",
        H("The records of the ring cell with three axes"),
        Blocks(
            Entry("feistel-cells-record-count", "recordCount",
                "The four numbers",
                Seq(Begin, Grp(F.Id("gathered")), Operatorname, Grp(F.Id("recordCount")), Open, D(0), Close, Sp,
                    Eq, Sp, D(4, 0, 3, 3), Comma, Sp, Quad, Sp, Operatorname, Grp(F.Id("recordCount")), Open,
                    D(1), Close, Sp, Eq, Sp, D(4, 0, 6, 6), Comma, Sp, Quad, Sp, Operatorname,
                    Grp(F.Id("recordCount")), Open, D(2), Close, Sp, Eq, Sp, D(4, 0, 8, 7), Comma, RowBreak,
                    Grp(), Sp, Forall, Sp, F.Id("j"), Sp, InMacro, Sp, Naturals, Comma, Sp, D(3), Sp, Le, Sp,
                    F.Id("j"), Sp, Implies, Sp, Operatorname, Grp(F.Id("recordCount")), Open, F.Id("j"), Close,
                    Sp, Eq, Sp, D(4, 0, 9, 6), End, Grp(F.Id("gathered"))),
                DescribeRole.Definition, AssessedProvenance.FromRepo(),
                "The argument is the number of axes on which the constant flux has the bit 1. The "
                + "values above 3 are never used."),
            Entry("feistel-cells-three-axis-records", "threeAxis_records",
                "Records of the cell with twelve bits",
                Seq(Begin, Grp(F.Id("gathered")), Forall, Sp, F.Id("E"), Sp, InMacro, Sp, Operatorname,
                    Grp(F.Id("Bits")), Open, D(3), Close, Comma, RowBreak, Grp(), Sp, Open, Forall, Sp,
                    F.Id("s"), Sp, InMacro, Sp, ThreeStates, Comma, Sp, Lvert, Sp, Class, Sp, Rvert, Sp, Eq, Sp,
                    D(1), Sp, Lor, Sp, Lvert, Sp, Class, Sp, Rvert, Sp, Eq, Sp, D(2), Close, Sp, Land, RowBreak,
                    Grp(), Sp, Lvert, Sp, Operatorname, Grp(F.Id("ControlledCompletion")), Open, Letter, Comma,
                    Sp, Output, Close, Sp, Rvert, Sp, Eq, Sp, Operatorname, Grp(F.Id("recordCount")), Open,
                    Lvert, Sp, OpenBrace, F.Id("k"), Sp, InMacro, Sp, Mod3, Sp, Mid, Sp, F.Id("E"), Open,
                    F.Id("k"), Close, Sp, Eq, Sp, D(1), CloseBrace, Sp, Rvert, Close, End,
                    Grp(F.Id("gathered"))),
                DescribeRole.Theorem, AssessedProvenance.FromRepo(Moore),
                "The cell with three axes has 4096 states. Under a constant flux E a state shares its "
                + "public record with at most one other state. The number of different records, which is "
                + "the number of states of the smallest machine with these records, depends only on the "
                + "number of bits 1 of E: it is 4033, 4066, 4087 and 4096 for zero, one, two and three "
                + "such bits. So 63, 30, 9 and 0 pairs of states cannot be separated.",
                "Any two axes of a ring with three axes are adjacent, so at most one axis is ambiguous "
                + "and a class has at most two states. By the theorem on classes the number of records is "
                + "the number of states that carry the code 2 on each of their ambiguous axes. This "
                + "number is obtained by a finite computation over all 4096 states, for each of the eight "
                + "fluxes: sixteen ticks decide whether an axis is ambiguous.",
                "That the count depends only on the number of bits 1 reflects the rotations of the "
                + "ring, which permute the axes of the flux: all words of length three with the same "
                + "number of bits 1 are rotations of each other."),
            Entry("feistel-cells-power-of-two-claim", "claim",
                "The assertion that the number of records is a power of two",
                Seq(Operatorname, Grp(F.Id("claim")), Sp, Iff, Sp, Open, Forall, Sp, F.Id("E"), Sp, InMacro, Sp,
                    Operatorname, Grp(F.Id("Bits")), Open, D(3), Close, Comma, Sp, Exists, Sp, F.Id("k"), Sp,
                    InMacro, Sp, Naturals, Comma, Sp, Lvert, Sp, Operatorname, Grp(F.Id("ControlledCompletion")),
                    Open, Letter, Comma, Sp, Output, Close, Sp, Rvert, Sp, Eq, Sp, D(2), Caret, Grp(F.Id("k")),
                    Close),
                DescribeRole.Definition, AssessedProvenance.FromRepo(),
                "If the public record under a constant flux were determined by explicit linear maps of "
                + "the twelve bits of the state, then the states with equal records would be the cosets "
                + "of a subspace, and the number of records would be a power of two."),
            Entry("feistel-cells-power-of-two-refutation", "result",
                "The number of records is not a power of two",
                Seq(Neg, Sp, Open, Forall, Sp, F.Id("E"), Sp, InMacro, Sp, Operatorname, Grp(F.Id("Bits")), Open,
                    D(3), Close, Comma, Sp, Exists, Sp, F.Id("k"), Sp, InMacro, Sp, Naturals, Comma, Sp, Lvert,
                    Sp, Operatorname, Grp(F.Id("ControlledCompletion")), Open, Letter, Comma, Sp, Output, Close,
                    Sp, Rvert, Sp, Eq, Sp, D(2), Caret, Grp(F.Id("k")), Close),
                DescribeRole.Theorem, AssessedProvenance.FromRepo(),
                "For the flux 000 the number of records is 4033, which is an odd number larger than 1. "
                + "So the partition of the states into classes with equal records is not a partition into "
                + "the cosets of a subspace. Its classes have the sizes one and two."))));
}
