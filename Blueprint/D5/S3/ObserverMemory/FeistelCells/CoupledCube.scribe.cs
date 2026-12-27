using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ObserverMemory.FeistelCells;

internal sealed class CoupledCubeDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/ObserverMemory/FeistelCells/CoupledCube.";

    private static Formula Naturals { get; } = Seq(Mathbb, Grp(F.Id("N")));

    private static Formula Output { get; } = Seq(Operatorname, Grp(F.Id("output")));

    private static Formula Residue(Formula t) => Seq(OpenBracket, t, CloseBracket, Underscore, Grp(D(3)));

    private static Formula ThreeWords { get; } = Seq(Operatorname, Grp(F.Id("Bits")), Open, D(3), Close);

    private static Formula Vertices { get; } = Seq(Operatorname, Grp(F.Id("Fin")), Open, D(8), Close);

    private static Formula Cube { get; } = Seq(Operatorname, Grp(F.Id("Cube")));

    private static Formula Xor(Formula i, Formula j) =>
        Seq(Operatorname, Grp(F.Id("xor")), Open, i, Comma, Sp, j, Close);

    private static Formula Numbers(Formula u) =>
        Seq(Operatorname, Grp(F.Id("cellOfNumbers")), Open, D(0), Comma, Sp, D(2), Comma, Sp, u, Close);

    private static DocumentBlock.Describe Entry(string id, string name, string title, Formula statement,
        DescribeRole role, AssessedProvenance provenance, params string[] narrative) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.FromAuthor(Disp(statement)), provenance,
            Blocks([.. narrative.Select(text => Paragraph(Text(text)))]), role);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Eight ring cells with three axes sit on the vertices of a cube, and each cell receives its "
        + "flux from the public words of its three neighbours. There are 256 states of the cube that "
        + "differ in the private words of all cells and have the same public record of all eight cells "
        + "for ever.",
        H("A coupled cube with a hidden byte"),
        Blocks(
            Entry("feistel-cells-cube", "Cube",
                "States of the cube",
                Seq(Cube, Sp, Eq, Sp, Open, Vertices, Sp, To, Sp, Operatorname, Grp(F.Id("State")), Open, D(3),
                    Close, Close),
                DescribeRole.Definition, AssessedProvenance.FromRepo(),
                "The vertices of a cube are numbered from 0 to 7 by three bits. A state of the cube "
                + "puts one state of the ring cell with three axes on every vertex, which makes 96 bits."),
            Entry("feistel-cells-coupling", "coupling",
                "The coupling of three public words",
                Seq(Forall, Sp, F.Id("x"), Comma, Sp, F.Id("y"), Comma, Sp, F.Id("z"), Sp, InMacro, Sp,
                    ThreeWords, Comma, Sp, Operatorname, Grp(F.Id("coupling")), Open, F.Id("x"), Comma, Sp,
                    F.Id("y"), Comma, Sp, F.Id("z"), Close, Sp, Eq, Sp, Open, F.Id("x"), Underscore, Grp(D(1)),
                    Comma, Sp, F.Id("x"), Underscore, Grp(D(0)), Comma, Sp, F.Id("x"), Underscore, Grp(D(2)),
                    Close, Sp, Plus, Sp, Open, F.Id("y"), Underscore, Grp(D(0)), Comma, Sp, F.Id("y"),
                    Underscore, Grp(D(2)), Comma, Sp, F.Id("y"), Underscore, Grp(D(1)), Close, Sp, Plus, Sp,
                    Open, F.Id("z"), Underscore, Grp(D(2)), Comma, Sp, F.Id("z"), Underscore, Grp(D(0)), Comma,
                    Sp, F.Id("z"), Underscore, Grp(D(1)), Close),
                DescribeRole.Definition, AssessedProvenance.FromRepo(),
                "The first word enters with its axes 0 and 1 exchanged, the second with its axes 1 and "
                + "2 exchanged and the third rotated by one axis. The sum is taken bit by bit."),
            Entry("feistel-cells-cube-flux", "cubeFlux",
                "The flux on a cell of the cube",
                Seq(Forall, Sp, F.Id("W"), Sp, InMacro, Sp, Cube, Comma, Sp, Forall, Sp, F.Id("i"), Sp, InMacro,
                    Sp, Vertices, Comma, Sp, Operatorname, Grp(F.Id("cubeFlux")), Open, F.Id("W"), Close, Open,
                    F.Id("i"), Close, Sp, Eq, Sp, Operatorname, Grp(F.Id("coupling")), Open, F.Id("W"), Open,
                    Xor(F.Id("i"), D(1)), Close, Underscore, Grp(F.Id("n")), Comma, Sp, F.Id("W"), Open,
                    Xor(F.Id("i"), D(2)), Close, Underscore, Grp(F.Id("n")), Comma, Sp, F.Id("W"), Open,
                    Xor(F.Id("i"), D(4)), Close, Underscore, Grp(F.Id("n")), Close),
                DescribeRole.Definition, AssessedProvenance.FromRepo(),
                "The three neighbours of the vertex i are obtained by changing one of its three bits, "
                + "which is the bitwise sum xor with 1, 2 or 4. The flux depends only on the public words "
                + "of the neighbours."),
            Entry("feistel-cells-cube-tick", "cubeTick",
                "One tick of the cube",
                Seq(Forall, Sp, F.Id("W"), Sp, InMacro, Sp, Cube, Comma, Sp, Forall, Sp, F.Id("i"), Sp, InMacro,
                    Sp, Vertices, Comma, Sp, Operatorname, Grp(F.Id("cubeTick")), Open, F.Id("W"), Close, Open,
                    F.Id("i"), Close, Sp, Eq, Sp, Operatorname, Grp(F.Id("ringTick")), Underscore,
                    Grp(Operatorname, Grp(F.Id("cubeFlux")), Open, F.Id("W"), Close, Open, F.Id("i"), Close),
                    Open, F.Id("W"), Open, F.Id("i"), Close, Close),
                DescribeRole.Definition, AssessedProvenance.FromRepo(),
                "All eight cells make their tick at the same time, without masks."),
            Entry("feistel-cells-cell-of-numbers", "cellOfNumbers",
                "A state of one cell given by three numbers",
                Seq(Begin, Grp(F.Id("gathered")), Forall, Sp, F.Id("p"), Comma, Sp, F.Id("n"), Comma, Sp,
                    F.Id("u"), Sp, InMacro, Sp, Naturals, Comma, Sp, Operatorname, Grp(F.Id("cellOfNumbers")),
                    Open, F.Id("p"), Comma, Sp, F.Id("n"), Comma, Sp, F.Id("u"), Close, Sp, Eq, RowBreak, Grp(),
                    Sp, Open, Open, OpenBracket, F.Id("p"), CloseBracket, Underscore, Grp(D(2)), Comma, Sp,
                    OpenBracket, Lfloor, Sp, F.Id("p"), Sp, Slash, Sp, D(2), Sp, Rfloor, CloseBracket,
                    Underscore, Grp(D(2)), Comma, Sp, OpenBracket, Lfloor, Sp, F.Id("p"), Sp, Slash, Sp, D(4),
                    Sp, Rfloor, CloseBracket, Underscore, Grp(D(2)), Close, Comma, Sp, Open, OpenBracket,
                    F.Id("n"), CloseBracket, Underscore, Grp(D(2)), Comma, Sp, OpenBracket, Lfloor, Sp,
                    F.Id("n"), Sp, Slash, Sp, D(2), Sp, Rfloor, CloseBracket, Underscore, Grp(D(2)), Comma, Sp,
                    OpenBracket, Lfloor, Sp, F.Id("n"), Sp, Slash, Sp, D(4), Sp, Rfloor, CloseBracket,
                    Underscore, Grp(D(2)), Close, Comma, Sp, Open, OpenBracket, F.Id("u"), CloseBracket,
                    Underscore, Grp(D(4)), Comma, Sp, OpenBracket, Lfloor, Sp, F.Id("u"), Sp, Slash, Sp, D(4),
                    Sp, Rfloor, CloseBracket, Underscore, Grp(D(4)), Comma, Sp, OpenBracket, Lfloor, Sp,
                    F.Id("u"), Sp, Slash, Sp, D(1, 6), Sp, Rfloor, CloseBracket, Underscore, Grp(D(4)), Close,
                    Close, End, Grp(F.Id("gathered"))),
                DescribeRole.Definition, AssessedProvenance.FromRepo(),
                "The words p and n are written in base two and u in base four, the axis 0 having the "
                + "lowest digit; [x]_m is the remainder of x modulo m. So 2 is the public word 010, the "
                + "number 37 = 1 + 4 + 32 is the private word with the codes 1, 1, 2, and 38 = 2 + 4 + 32 "
                + "is the one with the codes 2, 1, 2."),
            Entry("feistel-cells-twin-worlds", "twinWorlds",
                "The twin states of the cube",
                Seq(Operatorname, Grp(F.Id("twinWorlds")), Sp, Eq, Sp, OpenBrace, F.Id("W"), Sp, InMacro, Sp,
                    Cube, Sp, Mid, Sp, Forall, Sp, F.Id("i"), Sp, InMacro, Sp, Vertices, Comma, Sp, F.Id("W"),
                    Open, F.Id("i"), Close, Sp, Eq, Sp, Numbers(D(3, 7)), Sp, Lor, Sp, F.Id("W"), Open,
                    F.Id("i"), Close, Sp, Eq, Sp, Numbers(D(3, 8)), CloseBrace),
                DescribeRole.Definition, AssessedProvenance.FromRepo(),
                "In a twin state every cell has the public words p = 000 and n = 010 and the codes 1, 2 "
                + "on the axes 1 and 2. On the axis 0 its code is 1 or 2, chosen freely for each of the "
                + "eight cells."),
            Entry("feistel-cells-twin-record", "twinWorlds_record",
                "The common record of the twin states",
                Seq(Begin, Grp(F.Id("gathered")), Lvert, Sp, Operatorname, Grp(F.Id("twinWorlds")), Sp, Rvert,
                    Sp, Eq, Sp, D(2), Caret, Grp(D(8)), Sp, Land, RowBreak, Grp(), Sp, Open, Forall, Sp,
                    F.Id("W"), Sp, InMacro, Sp, Operatorname, Grp(F.Id("twinWorlds")), Comma, Sp, Forall, Sp,
                    F.Id("t"), Sp, InMacro, Sp, Naturals, Comma, Sp, Forall, Sp, F.Id("i"), Sp, InMacro, Sp,
                    Vertices, Comma, RowBreak, Grp(), Sp, Output, Open, Operatorname, Grp(F.Id("cubeTick")),
                    Caret, Grp(F.Id("t")), Open, F.Id("W"), Close, Open, F.Id("i"), Close, Close, Sp, Eq, Sp,
                    Begin, Grp(F.Id("cases")), Open, Open, D(0), Comma, Sp, D(0), Comma, Sp, D(0), Close, Comma,
                    Sp, Open, D(0), Comma, Sp, D(1), Comma, Sp, D(0), Close, Close, Sp, Amp, Sp,
                    Residue(F.Id("t")), Sp, Eq, Sp, D(0), Comma, RowBreak, Grp(), Sp, Open, Open, D(0), Comma,
                    Sp, D(1), Comma, Sp, D(0), Close, Comma, Sp, Open, D(0), Comma, Sp, D(1), Comma, Sp, D(0),
                    Close, Close, Sp, Amp, Sp, Residue(F.Id("t")), Sp, Eq, Sp, D(1), Comma, RowBreak, Grp(), Sp,
                    Open, Open, D(0), Comma, Sp, D(1), Comma, Sp, D(0), Close, Comma, Sp, Open, D(0), Comma, Sp,
                    D(0), Comma, Sp, D(0), Close, Close, Sp, Amp, Sp, Residue(F.Id("t")), Sp, Eq, Sp, D(2), End,
                    Grp(F.Id("cases")), Close, End, Grp(F.Id("gathered"))),
                DescribeRole.Theorem, AssessedProvenance.FromRepo(),
                "There are 256 twin states, and in each of them all eight cells have the public words "
                + "(000, 010), (010, 010), (010, 000) at the times congruent to 0, 1 and 2 modulo three. "
                + "So all twin states have the same public record for ever, and this record has period "
                + "three.",
                "In a twin state all cells show the same public word n, and the fluxes are (n_0 + n_1 + "
                + "n_2, n_2, n_2), which is 100 at the times 0 and 1 and 000 at the time 2. Under these "
                + "fluxes the axis 0 with the code 1 runs through the gates 1, 1 + yz, 0 and reads 1, 1, "
                + "0; with the code 2 it reads the bit of the axis 1, which is 1, 1, 0 as well. The two "
                + "choices give the same readings, and after three ticks the public words and the codes "
                + "return to their start."),
            Entry("feistel-cells-cube-claim", "claim",
                "The assertion that the record shows some private word",
                Seq(Begin, Grp(F.Id("gathered")), Operatorname, Grp(F.Id("claim")), Sp, Iff, Sp, Open, Forall,
                    Sp, F.Id("W"), Comma, Sp, F.Id("W"), Apos, Sp, InMacro, Sp, Cube, Comma, RowBreak, Grp(), Sp,
                    Open, Forall, Sp, F.Id("t"), Sp, InMacro, Sp, Naturals, Comma, Sp, Forall, Sp, F.Id("i"), Sp,
                    InMacro, Sp, Vertices, Comma, Sp, Output, Open, Operatorname, Grp(F.Id("cubeTick")), Caret,
                    Grp(F.Id("t")), Open, F.Id("W"), Close, Open, F.Id("i"), Close, Close, Sp, Eq, Sp, Output,
                    Open, Operatorname, Grp(F.Id("cubeTick")), Caret, Grp(F.Id("t")), Open, F.Id("W"), Apos,
                    Close, Open, F.Id("i"), Close, Close, Close, Sp, Implies, RowBreak, Grp(), Sp, Exists, Sp,
                    F.Id("i"), Sp, InMacro, Sp, Vertices, Comma, Sp, F.Id("W"), Open, F.Id("i"), Close,
                    Underscore, Grp(F.Id("u")), Sp, Eq, Sp, F.Id("W"), Apos, Open, F.Id("i"), Close, Underscore,
                    Grp(F.Id("u")), Close, End, Grp(F.Id("gathered"))),
                DescribeRole.Definition, AssessedProvenance.FromRepo(),
                "The private word of a cell does not enter the flux on its neighbours, but it enters "
                + "their future through the public words. One may ask whether an observer who sees the "
                + "public words of all eight cells for ever can find the private word of at least one "
                + "cell. The assertion says that two states with the same public record have the same "
                + "private word on some cell."),
            Entry("feistel-cells-cube-refutation", "result",
                "The record of the cube need not show any private word",
                Seq(Begin, Grp(F.Id("gathered")), Neg, Sp, Open, Forall, Sp, F.Id("W"), Comma, Sp, F.Id("W"),
                    Apos, Sp, InMacro, Sp, Cube, Comma, RowBreak, Grp(), Sp, Open, Forall, Sp, F.Id("t"), Sp,
                    InMacro, Sp, Naturals, Comma, Sp, Forall, Sp, F.Id("i"), Sp, InMacro, Sp, Vertices, Comma,
                    Sp, Output, Open, Operatorname, Grp(F.Id("cubeTick")), Caret, Grp(F.Id("t")), Open,
                    F.Id("W"), Close, Open, F.Id("i"), Close, Close, Sp, Eq, Sp, Output, Open, Operatorname,
                    Grp(F.Id("cubeTick")), Caret, Grp(F.Id("t")), Open, F.Id("W"), Apos, Close, Open, F.Id("i"),
                    Close, Close, Close, Sp, Implies, RowBreak, Grp(), Sp, Exists, Sp, F.Id("i"), Sp, InMacro,
                    Sp, Vertices, Comma, Sp, F.Id("W"), Open, F.Id("i"), Close, Underscore, Grp(F.Id("u")), Sp,
                    Eq, Sp, F.Id("W"), Apos, Open, F.Id("i"), Close, Underscore, Grp(F.Id("u")), Close, End,
                    Grp(F.Id("gathered"))),
                DescribeRole.Theorem, AssessedProvenance.FromRepo(),
                "The twin state with the private word 37 on all cells and the twin state with the "
                + "private word 38 on all cells have the same public record by the previous theorem, and "
                + "their private words differ on every cell. So the complete public record can leave all "
                + "eight private words undetermined at once."))));
}
