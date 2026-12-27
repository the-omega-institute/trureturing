using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ConceptDynamics.Coding.NestedTowers;

internal sealed class WordTowersDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/ConceptDynamics/Coding/NestedTowers/WordTowers.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A four by four by four block of voxels coded in one 64-bit word gives a concrete tower: eight bit "
        + "tests between consecutive words, exactly two towers with all free bits equal to one, and exact "
        + "counts of stacks and periodic towers.",
        H("Towers of 64-bit words"),
        Blocks(
            Paragraph(
                Text("A cube of "),
                M(D(4), Sp, Times, Sp, D(4), Sp, Times, Sp, D(4)),
                Text(" voxels, each occupied or empty, fits into one 64-bit word: the voxel with coordinates "),
                M(
                    F.Id("x"), Comma, Sp, F.Id("y"), Comma, Sp, F.Id("z"), Sp, InMacro, Sp, OpenBrace, D(0), Comma,
                    Sp, D(1), Comma, Sp, D(2), Comma, Sp, D(3), CloseBrace),
                Text(" is the bit number "),
                M(F.Id("x"), Plus, D(4), F.Id("y"), Plus, D(1, 6), F.Id("z")),
                Text(". The cube consists of eight octants of "),
                M(D(2), Sp, Times, Sp, D(2), Sp, Times, Sp, D(2)),
                Text(" voxels. The last octant of each word is used as a window: its eight voxels say which "
                    + "octants of the word one layer below are completely occupied.")),
            Paragraph(
                Text("A bi-infinite sequence of words that satisfies this rule is a word tower. In the "
                    + "general language of towers of tiles, a tile is a table with eight rows, one for each "
                    + "octant, and the readout of a row is the logical AND. The present page states the "
                    + "results directly for words.")),
            Paragraph(
                Text("The bit number "),
                M(F.Id("i")),
                Text(" of a word "),
                M(F.Id("x")),
                Text(" is written "),
                M(F.Id("x"), OpenBracket, F.Id("i"), CloseBracket),
                Text(" and counted from the least significant bit "),
                M(F.Id("x"), OpenBracket, D(0), CloseBracket),
                Text(". A word is identified with a number between zero and "),
                M(D(2), Caret, Grp(D(6, 4)), Minus, D(1)),
                Text(", and "),
                M(Op("and")),
                Text(" is the bitwise operation. The set "),
                M(Mathbb, Grp(F.Id("B"))),
                Text(" is "),
                M(OpenBrace, D(0), Comma, Sp, D(1), CloseBrace),
                Text(".")),
            Definition("tower-64-bit-words-oct-offset", "octOffset", "Positions of the voxels in the lowest octant",
                OctOffsetFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("If "),
                    M(F.Id("j")),
                    Text(" has the binary digits "),
                    M(F.Id("j"), Eq, F.Id("x"), Plus, D(2), F.Id("y"), Plus, D(4), F.Id("z")),
                    Text(", then "),
                    M(
                        Op("o"), Open, F.Id("j"), Close, Eq, F.Id("x"), Plus, D(4), F.Id("y"), Plus, D(1, 6),
                        F.Id("z")),
                    Text("."))),
            Definition("tower-64-bit-words-oct-mask", "octMask", "The mask of an octant",
                OctMaskFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The number "),
                    M(D(3, 3, 4, 2, 3, 8, 7)),
                    Text(" is "),
                    M(D(3, 3, 0, 0, 3, 3)),
                    Text(" in hexadecimal notation. Its ones are at the eight positions "),
                    M(Op("o"), Open, D(0), Close, Comma, Sp, Dot, Dot, Dot, Comma, Sp, Op("o"), Open, D(7), Close),
                    Text(". Multiplication by the power of two moves the lowest octant to the octant "),
                    M(F.Id("j")),
                    Text("."))),
            Definition("tower-64-bit-words-is-word-tower", "IsWordTower", "Word towers",
                IsWordTowerFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The bits "),
                    M(D(4, 2), Plus, Op("o"), Open, F.Id("j"), Close),
                    Text(" form the last octant. The test on the right says that all eight voxels of the "
                        + "octant "),
                    M(F.Id("j")),
                    Text(" of the layer "),
                    M(F.Id("k")),
                    Text(" are occupied."))),
            Definition("tower-64-bit-words-cell-bit", "cellBit", "The bit of a voxel",
                CellBitFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("This is the bit number of the voxel "),
                    M(F.Id("v")),
                    Text(" of the octant "),
                    M(F.Id("j")),
                    Text("."))),
            Definition("tower-64-bit-words-word-tile", "wordTile", "The tile of a word",
                WordTileFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The row "),
                    M(F.Id("j")),
                    Text(" of the tile lists the voxels of the octant "),
                    M(F.Id("j")),
                    Text("."))),
            Theorem("tower-64-bit-words-word-towers", "word_towers", "The complete description of word towers",
                WordTowersFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("A sequence of tiles "),
                    M(F.Id("t"), Underscore, Grp(F.Id("k"))),
                    Text(" satisfies "),
                    M(Op("Tower"), Underscore, Grp(D(7), Comma, Sp, F.Id("q"))),
                    Text(" if "),
                    M(
                        F.Id("t"), Underscore, Grp(F.Id("k"), Plus, D(1)), Open, D(7), Comma, Sp, F.Id("j"), Close,
                        Eq, F.Id("q"), Open, F.Id("t"), Underscore, Grp(F.Id("k")), Open, F.Id("j"), Comma, Sp, Cdot,
                        Close, Close),
                    Text(" for all "),
                    M(F.Id("k")),
                    Text(" and "),
                    M(F.Id("j")),
                    Text(". The readout "),
                    M(Op("allEq"), Underscore, Grp(D(1))),
                    Text(" is one exactly on the row of eight ones. So word towers are the towers of tiles "
                        + "with eight rows, the marked row "),
                    M(D(7)),
                    Text(" and the readout AND.")),
                Paragraph(
                    Text("The highest bit of a word says whether the word two layers below is completely "
                        + "occupied. The number "),
                    M(F.Id("M")),
                    Text(" has ones at the "),
                    M(D(5, 6)),
                    Text(" positions outside the window; in hexadecimal notation it is "),
                    M(D(3, 3)),
                    Text(" followed by "),
                    M(F.Id("FF")),
                    Text(", "),
                    M(D(3, 3)),
                    Text(" and five times "),
                    M(F.Id("FF")),
                    Text(". Even if all these free bits are one in every layer, two word towers remain: the "
                        + "constant word with "),
                    M(D(6, 4)),
                    Text(" ones, and the constant word in which only the highest bit is zero.")),
                Paragraph(
                    Text("A stack of "),
                    M(F.Id("L")),
                    Text(" consecutive words has "),
                    M(D(5, 6), F.Id("L")),
                    Text(" free bits, and the window of its lowest word contributes eight more. A periodic "
                        + "tower is determined by its "),
                    M(D(5, 6), F.Id("n")),
                    Text(" free bits in one period, except when they are all one, which gives the additional "
                        + "tower.")),
                Paragraph(
                    Text("The positions "),
                    M(Op("bit"), Open, F.Id("j"), Comma, Sp, F.Id("v"), Close),
                    Text(" run through all numbers from zero to "),
                    M(D(6, 3)),
                    Text(" exactly once, because each number has a unique expansion in base four with three "
                        + "digits and each digit is "),
                    M(D(2), F.Id("a"), Plus, F.Id("b")),
                    Text(" with bits "),
                    M(F.Id("a")),
                    Text(" and "),
                    M(F.Id("b")),
                    Text(". This gives the first two parts. The others are the general theorems for the "
                        + "readout AND with eight indices."))))));

    private static DocumentBlock Theorem(
        string id, string name, string title, Formula formula, AssessedProvenance provenance,
        params DocumentBlock[] text) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.FromAuthor(formula), provenance, Blocks(text), DescribeRole.Theorem);

    private static DocumentBlock Definition(
        string id, string name, string title, Formula formula, AssessedProvenance provenance,
        params DocumentBlock[] text) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.FromAuthor(formula), provenance, Blocks(text), DescribeRole.Definition);

    private static Inline M(params Formula[] items) => Math(In(Seq(items)));

    private static Formula Rows(params Formula[] rows) => Disp(new Formula.Aligned([.. rows]));

    private static Formula Row(params Formula[] items) => Seq(Amp, Seq(items));

    private static Formula Op(string name) => Seq(Operatorname, Grp(F.Id(name)));

    private static Formula OctOffsetFormula() => Rows(
        Row(
            Open, Op("o"), Open, D(0), Close, Comma, Sp, Op("o"), Open, D(1), Close, Comma, Sp, Op("o"), Open, D(2),
            Close, Comma, Sp, Op("o"), Open, D(3), Close, Comma, Sp, Op("o"), Open, D(4), Close, Comma, Sp, Op("o"),
            Open, D(5), Close, Comma, Sp, Op("o"), Open, D(6), Close, Comma, Sp, Op("o"), Open, D(7), Close, Close,
            Eq, Open, D(0), Comma, Sp, D(1), Comma, Sp, D(4), Comma, Sp, D(5), Comma, Sp, D(1, 6), Comma, Sp, D(1, 7),
            Comma, Sp, D(2, 0), Comma, Sp, D(2, 1), Close));

    private static Formula OctMaskFormula() => Rows(
        Row(
            Forall, Sp, F.Id("j"), Sp, InMacro, Sp, OpenBrace, D(0), Comma, Sp, D(1), Comma, Sp, Dot, Dot, Dot, Comma,
            Sp, D(7), CloseBrace, Comma, SemiSpace, Op("mask"), Open, F.Id("j"), Close, Eq, D(2), Caret, Grp(D(2),
            Op("o"), Open, F.Id("j"), Close), Sp, Cdot, Sp, D(3, 3, 4, 2, 3, 8, 7)));

    private static Formula IsWordTowerFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("w"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Sp, To, Sp, Op("BitVec"), Open, D(6,
            4), Close, Close, Comma, SemiSpace, Op("WordTower"), Open, F.Id("w"), Close, Sp, Leftrightarrow),
        Row(
            Quad, Sp, Forall, Sp, Open, F.Id("k"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Close, Comma, SemiSpace,
            Forall, Sp, F.Id("j"), Sp, InMacro, Sp, OpenBrace, D(0), Comma, Sp, D(1), Comma, Sp, Dot, Dot, Dot, Comma,
            Sp, D(7), CloseBrace, Comma, SemiSpace, Open, F.Id("w"), Underscore, Grp(F.Id("k"), Plus, D(1)),
            OpenBracket, D(4, 2), Plus, Op("o"), Open, F.Id("j"), Close, CloseBracket, Eq, D(1), Sp, Leftrightarrow,
            Sp, F.Id("w"), Underscore, Grp(F.Id("k")), Sp, Op("and"), Sp, Op("mask"), Open, F.Id("j"), Close, Eq,
            Op("mask"), Open, F.Id("j"), Close, Close));

    private static Formula CellBitFormula() => Rows(
        Row(
            Forall, Sp, F.Id("j"), Sp, InMacro, Sp, OpenBrace, D(0), Comma, Sp, D(1), Comma, Sp, Dot, Dot, Dot, Comma,
            Sp, D(7), CloseBrace, Comma, SemiSpace, Forall, Sp, F.Id("v"), Sp, InMacro, Sp, OpenBrace, D(0), Comma,
            Sp, D(1), Comma, Sp, Dot, Dot, Dot, Comma, Sp, D(7), CloseBrace, Comma, SemiSpace, Op("bit"), Open,
            F.Id("j"), Comma, Sp, F.Id("v"), Close, Eq, D(2), Op("o"), Open, F.Id("j"), Close, Plus, Op("o"), Open,
            F.Id("v"), Close));

    private static Formula WordTileFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("x"), Sp, Colon, Sp, Op("BitVec"), Open, D(6, 4), Close, Close, Comma, SemiSpace,
            Forall, Sp, F.Id("j"), Sp, InMacro, Sp, OpenBrace, D(0), Comma, Sp, D(1), Comma, Sp, Dot, Dot, Dot, Comma,
            Sp, D(7), CloseBrace, Comma, SemiSpace, Forall, Sp, F.Id("v"), Sp, InMacro, Sp, OpenBrace, D(0), Comma,
            Sp, D(1), Comma, Sp, Dot, Dot, Dot, Comma, Sp, D(7), CloseBrace, Comma, SemiSpace, Op("tile"), Open,
            F.Id("x"), Close, Open, F.Id("j"), Comma, Sp, F.Id("v"), Close, Eq, F.Id("x"), OpenBracket, Op("bit"),
            Open, F.Id("j"), Comma, Sp, F.Id("v"), Close, CloseBracket));

    private static Formula WordTowersFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("I"), Sp, Colon, Sp, Op("Type"), Close, Open, F.Id("q"), Sp, Colon, Sp, Open,
            F.Id("I"), Sp, To, Sp, Mathbb, Grp(F.Id("B")), Close, Sp, To, Sp, Mathbb, Grp(F.Id("B")), Close, Open,
            F.Id("M"), Sp, Colon, Sp, Op("BitVec"), Open, D(6, 4), Close, Close, Comma, SemiSpace, F.Id("I"), Eq,
            OpenBrace, D(0), Comma, Sp, D(1), Comma, Sp, Dot, Dot, Dot, Comma, Sp, D(7), CloseBrace, Sp, Rightarrow,
            Sp, F.Id("q"), Eq, Op("allEq"), Underscore, Grp(D(1)), Sp, Rightarrow, Sp, F.Id("M"), Eq, D(2), Caret,
            Grp(D(6, 4)), Minus, D(1), Minus, Sum, Underscore, Grp(F.Id("j"), Eq, D(0)), Caret, Grp(D(7)), Sp, D(2),
            Caret, Grp(D(4, 2), Plus, Op("o"), Open, F.Id("j"), Close), Sp, Rightarrow),
        Row(
            Quad, Sp, Op("Bijective"), Open, Op("tile"), Sp, Colon, Sp, Op("BitVec"), Open, D(6, 4), Close, Sp, To,
            Sp, Open, F.Id("I"), Sp, To, Sp, F.Id("I"), Sp, To, Sp, Mathbb, Grp(F.Id("B")), Close, Close),
        Row(
            Quad, Sp, Land, Sp, Open, Forall, Sp, Open, F.Id("w"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Sp, To, Sp,
            Op("BitVec"), Open, D(6, 4), Close, Close, Comma, SemiSpace, Op("WordTower"), Open, F.Id("w"), Close, Sp,
            Leftrightarrow, Sp, Op("Tower"), Underscore, Grp(D(7), Comma, Sp, F.Id("q")), Open, F.Id("k"), Sp, Mapsto,
            Sp, Op("tile"), Open, F.Id("w"), Underscore, Grp(F.Id("k")), Close, Close, Close),
        Row(
            Quad, Sp, Land, Sp, Open, Forall, Sp, Open, F.Id("w"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Sp, To, Sp,
            Op("BitVec"), Open, D(6, 4), Close, Close, Comma, SemiSpace, Op("WordTower"), Open, F.Id("w"), Close, Sp,
            Rightarrow, Sp, Forall, Sp, Open, F.Id("k"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Close, Comma,
            SemiSpace, Open, F.Id("w"), Underscore, Grp(F.Id("k")), OpenBracket, D(6, 3), CloseBracket, Eq, D(1), Sp,
            Leftrightarrow, Sp, F.Id("w"), Underscore, Grp(F.Id("k"), Minus, D(2)), Eq, D(2), Caret, Grp(D(6, 4)),
            Minus, D(1), Close, Close),
        Row(
            Quad, Sp, Land, Sp, OpenBrace, F.Id("w"), Sp, Mid, Sp, Op("WordTower"), Open, F.Id("w"), Close, Sp, Land,
            Sp, Forall, Sp, Open, F.Id("k"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Close, Comma, SemiSpace,
            F.Id("w"), Underscore, Grp(F.Id("k")), Sp, Op("and"), Sp, F.Id("M"), Eq, F.Id("M"), CloseBrace, Eq,
            OpenBrace, F.Id("k"), Sp, Mapsto, Sp, D(2), Caret, Grp(D(6, 4)), Minus, D(1), Comma, Sp, F.Id("k"), Sp,
            Mapsto, Sp, D(2), Caret, Grp(D(6, 3)), Minus, D(1), CloseBrace),
        Row(
            Quad, Sp, Land, Sp, Open, Forall, Sp, Open, F.Id("L"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close,
            Comma, SemiSpace, D(1), Sp, Leq, Sp, F.Id("L"), Sp, Rightarrow, Sp, Lvert, Sp, OpenBrace, Open, F.Id("w"),
            Underscore, Grp(F.Id("k")), Comma, Sp, F.Id("w"), Underscore, Grp(F.Id("k"), Plus, D(1)), Comma, Sp, Dot,
            Dot, Dot, Comma, Sp, F.Id("w"), Underscore, Grp(F.Id("k"), Plus, F.Id("L"), Minus, D(1)), Close, Sp, Mid,
            Sp, Op("WordTower"), Open, F.Id("w"), Close, Comma, SemiSpace, F.Id("k"), Sp, InMacro, Sp, Mathbb,
            Grp(F.Id("Z")), CloseBrace, Sp, Rvert, Eq, D(2), Caret, Grp(D(5, 6), F.Id("L"), Plus, D(8)), Close),
        Row(
            Quad, Sp, Land, Sp, Forall, Sp, Open, F.Id("n"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Comma,
            SemiSpace, D(1), Sp, Leq, Sp, F.Id("n"), Sp, Rightarrow, Sp, Lvert, Sp, OpenBrace, F.Id("w"), Sp, Mid, Sp,
            Op("WordTower"), Open, F.Id("w"), Close, Sp, Land, Sp, Forall, Sp, Open, F.Id("k"), Sp, Colon, Sp, Mathbb,
            Grp(F.Id("Z")), Close, Comma, SemiSpace, F.Id("w"), Underscore, Grp(F.Id("k"), Plus, F.Id("n")), Eq,
            F.Id("w"), Underscore, Grp(F.Id("k")), CloseBrace, Sp, Rvert, Eq, D(2), Caret, Grp(D(5, 6), F.Id("n")),
            Plus, D(1)));
}
