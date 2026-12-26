using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ObserverMemory.FeistelCells;

internal sealed class ReadingTimeDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/ObserverMemory/FeistelCells/ReadingTime.";

    private static Formula Axes { get; } = Seq(Mathbb, Grp(F.Id("Z")), Slash, F.Id("d"));

    private static Formula Naturals { get; } = Seq(Mathbb, Grp(F.Id("N")));

    private static Formula Bits { get; } = Seq(Operatorname, Grp(F.Id("Bits")), Open, F.Id("d"), Close);

    private static Formula Cell { get; } =
        Seq(Forall, Sp, F.Id("V"), Comma, Sp, F.Id("U"), Comma, Sp, OpenBracket, Operatorname,
            Grp(F.Id("AddCommGroup")), Open, F.Id("V"), Close, CloseBracket, Comma, Sp, Forall, Sp, F.Id("f"),
            Sp, Colon, Sp, F.Id("U"), Sp, To, Sp, F.Id("V"), Sp, To, Sp, F.Id("V"), Comma, Sp, Forall, Sp,
            F.Id("r"), Sp, Colon, Sp, F.Id("U"), Sp, To, Sp, F.Id("U"));

    private static Formula Three { get; } = Seq(Operatorname, Grp(F.Id("Bits")), Open, D(3), Close);

    private static Formula Resolves(Formula strategy, Formula ticks) =>
        Seq(Operatorname, Grp(F.Id("Resolves")), Underscore, Grp(Operatorname, Grp(F.Id("gates")), Comma,
            Operatorname, Grp(F.Id("turn"))), Open, strategy, Comma, Sp, F.Id("p"), Comma, Sp, F.Id("n"), Comma,
            Sp, ticks, Close);

    private static Formula Preset { get; } = Seq(Operatorname, Grp(F.Id("preset")), Open, F.Id("E"), Close);

    private static Formula LeastAdaptive(Formula words, Formula value) =>
        Seq(Operatorname, Grp(F.Id("IsLeast")), Open, OpenBrace, F.Id("L"), Sp, InMacro, Sp, Naturals, Sp, Mid,
            Sp, Exists, Sp, SigmaLower, Sp, Colon, Sp, Operatorname, Grp(F.Id("List")), Open, words, Close, Sp,
            To, Sp, words, Comma, Sp, Resolves(SigmaLower, F.Id("L")), CloseBrace, Comma, Sp, value, Close);

    private static Formula LeastPreset(Formula words, Formula value) =>
        Seq(Operatorname, Grp(F.Id("IsLeast")), Open, OpenBrace, F.Id("L"), Sp, InMacro, Sp, Naturals, Sp, Mid,
            Sp, Exists, Sp, F.Id("E"), Sp, Colon, Sp, Naturals, Sp, To, Sp, words, Comma, Sp, Resolves(Preset,
            F.Id("L")), CloseBrace, Comma, Sp, value, Close);

    private static Formula ThreeOrFour { get; } =
        Seq(Begin, Grp(F.Id("cases")), D(3), Sp, Amp, Sp, F.Id("n"), Sp, Eq, Sp, D(0), Comma, RowBreak, Grp(),
            Sp, D(4), Sp, Amp, Sp, F.Text, Grp(F.Id("otherwise")), End, Grp(F.Id("cases")));

    private static DocumentBlock.Describe Entry(string id, string name, string title, Formula statement,
        DescribeRole role, AssessedProvenance provenance, params string[] narrative) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.FromAuthor(Disp(statement)), provenance,
            Blocks([.. narrative.Select(text => Paragraph(Text(text)))]), role);

    private static LibraryNoteRef Moore { get; } =
        LibraryNoteRef.Create("D5/L/ProcessReconstruction/moore1956gedanken");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An observer who knows the public words and chooses the fluxes wants to determine the private "
        + "word of the ring cell. With feedback four ticks suffice on every ring, and with a preset flux "
        + "word five ticks suffice. For three axes the least number is three at n = 000 and four "
        + "otherwise. For four or more axes the least number with feedback is four and the least preset "
        + "number is four or five.",
        H("How many ticks determine the private word of the ring cell"),
        Blocks(
            Entry("feistel-cells-play", "play",
                "A run whose fluxes are chosen from the public past",
                Seq(Begin, Grp(F.Id("gathered")), Cell, Comma, Sp, Forall, Sp, SigmaLower, Sp, Colon, Sp,
                    Operatorname, Grp(F.Id("List")), Open, F.Id("V"), Close, Sp, To, Sp, F.Id("V"), Comma, Sp,
                    Forall, Sp, F.Id("s"), Sp, InMacro, Sp, F.Id("V"), Sp, Times, Sp, F.Id("V"), Sp, Times, Sp,
                    F.Id("U"), Comma, RowBreak, Grp(), Sp, Operatorname, Grp(F.Id("play")), Underscore,
                    Grp(F.Id("f"), Comma, F.Id("r"), Comma, SigmaLower), Open, F.Id("s"), Close, Open, D(0),
                    Close, Sp, Eq, Sp, Open, OpenBracket, F.Id("s"), Underscore, Grp(F.Id("n")), Comma, Sp,
                    F.Id("s"), Underscore, Grp(F.Id("p")), CloseBracket, Comma, Sp, F.Id("s"), Close, Comma,
                    RowBreak, Grp(), Sp, Forall, Sp, F.Id("t"), Sp, InMacro, Sp, Naturals, Comma, Sp, Forall, Sp,
                    F.Id("h"), Sp, InMacro, Sp, Operatorname, Grp(F.Id("List")), Open, F.Id("V"), Close, Comma,
                    Sp, Forall, Sp, F.Id("x"), Sp, InMacro, Sp, F.Id("V"), Sp, Times, Sp, F.Id("V"), Sp, Times,
                    Sp, F.Id("U"), Comma, Sp, Operatorname, Grp(F.Id("play")), Underscore, Grp(F.Id("f"), Comma,
                    F.Id("r"), Comma, SigmaLower), Open, F.Id("s"), Close, Open, F.Id("t"), Close, Sp, Eq, Sp,
                    Open, F.Id("h"), Comma, Sp, F.Id("x"), Close, Sp, Implies, RowBreak, Grp(), Sp, Operatorname,
                    Grp(F.Id("play")), Underscore, Grp(F.Id("f"), Comma, F.Id("r"), Comma, SigmaLower), Open,
                    F.Id("s"), Close, Open, F.Id("t"), Sp, Plus, Sp, D(1), Close, Sp, Eq, Sp, Open, Open,
                    Operatorname, Grp(F.Id("tick")), Underscore, Grp(F.Id("f"), Comma, F.Id("r")), Open,
                    SigmaLower, Open, F.Id("h"), Close, Close, Open, F.Id("x"), Close, Close, Underscore,
                    Grp(F.Id("n")), Sp, Colon, Colon, Sp, F.Id("h"), Comma, Sp, Operatorname, Grp(F.Id("tick")),
                    Underscore, Grp(F.Id("f"), Comma, F.Id("r")), Open, SigmaLower, Open, F.Id("h"), Close,
                    Close, Open, F.Id("x"), Close, Close, End, Grp(F.Id("gathered"))),
                DescribeRole.Definition, AssessedProvenance.FromRepo(),
                "A run of a Feistel cell is recorded together with the list of the public words seen so "
                + "far, the most recent word first. The list starts as [n, p]. A strategy sigma computes "
                + "the next flux from this list, the cell makes a tick with that flux, and the new public "
                + "word is put in front of the list. The components of a state x are written x_p, x_n and "
                + "x_u."),
            Entry("feistel-cells-preset", "preset",
                "Preset flux words",
                Seq(Forall, Sp, F.Id("V"), Comma, Sp, Forall, Sp, F.Id("E"), Sp, Colon, Sp, Naturals, Sp, To, Sp,
                    F.Id("V"), Comma, Sp, Forall, Sp, F.Id("h"), Sp, InMacro, Sp, Operatorname,
                    Grp(F.Id("List")), Open, F.Id("V"), Close, Comma, Sp, Operatorname, Grp(F.Id("preset")),
                    Open, F.Id("E"), Close, Open, F.Id("h"), Close, Sp, Eq, Sp, F.Id("E"), Open, Operatorname,
                    Grp(F.Id("length")), Open, F.Id("h"), Close, Sp, Minus, Sp, D(2), Close),
                DescribeRole.Definition, AssessedProvenance.FromRepo(),
                "After t ticks the list of public words has t + 2 entries, so this strategy plays E(0), "
                + "E(1), E(2), ... in turn and ignores what it sees. The subtraction is the one of "
                + "natural numbers, with value 0 for lists of fewer than two entries; such lists do not "
                + "occur in a run."),
            Entry("feistel-cells-resolves", "Resolves",
                "Determining the private word in a number of ticks",
                Seq(Begin, Grp(F.Id("gathered")), Cell, Comma, Sp, Forall, Sp, SigmaLower, Sp, Colon, Sp,
                    Operatorname, Grp(F.Id("List")), Open, F.Id("V"), Close, Sp, To, Sp, F.Id("V"), Comma, Sp,
                    Forall, Sp, F.Id("p"), Comma, Sp, F.Id("n"), Sp, InMacro, Sp, F.Id("V"), Comma, Sp, Forall,
                    Sp, F.Id("L"), Sp, InMacro, Sp, Naturals, Comma, RowBreak, Grp(), Sp, Operatorname,
                    Grp(F.Id("Resolves")), Underscore, Grp(F.Id("f"), Comma, F.Id("r")), Open, SigmaLower, Comma,
                    Sp, F.Id("p"), Comma, Sp, F.Id("n"), Comma, Sp, F.Id("L"), Close, Sp, Iff, Sp, Operatorname,
                    Grp(F.Id("Injective")), Open, F.Id("u"), Sp, InMacro, Sp, F.Id("U"), Sp, Mapsto, Sp,
                    Operatorname, Grp(F.Id("fst")), Open, Operatorname, Grp(F.Id("play")), Underscore,
                    Grp(F.Id("f"), Comma, F.Id("r"), Comma, SigmaLower), Open, F.Id("p"), Comma, Sp, F.Id("n"),
                    Comma, Sp, F.Id("u"), Close, Open, F.Id("L"), Close, Close, Close, End,
                    Grp(F.Id("gathered"))),
                DescribeRole.Definition, AssessedProvenance.FromRepo(),
                "The observer knows p and n and plays the strategy sigma. The private word is "
                + "determined in L ticks when different private words give different lists of public "
                + "words after L ticks. The fluxes need not be recorded, because they can be computed "
                + "from the list."),
            Entry("feistel-cells-feedback", "feedback",
                "A strategy with feedback",
                Seq(Begin, Grp(F.Id("gathered")), Forall, Sp, F.Id("d"), Sp, InMacro, Sp, Naturals, Comma, Sp,
                    Forall, Sp, F.Id("a"), Comma, Sp, F.Id("b"), Comma, Sp, F.Id("c"), Comma, Sp, F.Id("x"),
                    Comma, Sp, F.Id("p"), Sp, InMacro, Sp, Bits, Comma, Sp, Forall, Sp, F.Id("h"), Sp, InMacro,
                    Sp, Operatorname, Grp(F.Id("List")), Open, Bits, Close, Comma, RowBreak, Grp(), Sp,
                    Operatorname, Grp(F.Id("feedback")), Open, OpenBracket, F.Id("x"), Comma, Sp, F.Id("p"),
                    CloseBracket, Close, Sp, Eq, Sp, F.Id("p"), Comma, RowBreak, Grp(), Sp, Forall, Sp,
                    F.Id("j"), Sp, InMacro, Sp, Axes, Comma, Sp, Operatorname, Grp(F.Id("feedback")), Open,
                    OpenBracket, F.Id("c"), Comma, Sp, F.Id("b"), Comma, Sp, F.Id("a"), Comma, Sp, F.Id("x"),
                    CloseBracket, Close, Open, F.Id("j"), Close, Sp, Eq, Sp, Begin, Grp(F.Id("cases")), D(0), Sp,
                    Amp, Sp, F.Id("a"), Open, F.Id("j"), Close, Sp, Eq, Sp, D(0), Comma, RowBreak, Grp(), Sp,
                    F.Id("c"), Open, F.Id("j"), Sp, Plus, Sp, D(1), Close, Sp, Amp, Sp, F.Id("a"), Open,
                    F.Id("j"), Close, Sp, Neq, Sp, D(0), Sp, Land, Sp, F.Id("b"), Open, F.Id("j"), Close, Sp, Eq,
                    Sp, D(0), Comma, RowBreak, Grp(), Sp, D(1), Sp, Amp, Sp, F.Text, Grp(F.Id("otherwise")), End,
                    Grp(F.Id("cases")), Comma, RowBreak, Grp(), Sp, Operatorname, Grp(F.Id("length")), Open,
                    F.Id("h"), Close, Sp, Neq, Sp, D(2), Sp, Land, Sp, Operatorname, Grp(F.Id("length")), Open,
                    F.Id("h"), Close, Sp, Neq, Sp, D(4), Sp, Implies, Sp, Operatorname, Grp(F.Id("feedback")),
                    Open, F.Id("h"), Close, Sp, Eq, Sp, D(0), End, Grp(F.Id("gathered"))),
                DescribeRole.Definition, AssessedProvenance.FromRepo(),
                "The strategy plays p at time 0 and the zero word at time 1. At time 2 the list is [c, "
                + "b, a, p] with a = n_0, b = n_1 and c = n_2, and the flux on the axis j depends on the "
                + "bits a(j), b(j) of this axis and on the last bit c(j + 1) of the next axis. Later "
                + "fluxes are zero; the flux of the fourth tick only translates the fourth new public "
                + "word by a known amount."),
            Entry("feistel-cells-upper-bounds", "reading_upper_bounds",
                "Four ticks with feedback, five preset ticks",
                Seq(Begin, Grp(F.Id("gathered")), Forall, Sp, F.Id("d"), Sp, InMacro, Sp, Naturals, Comma, Sp,
                    Forall, Sp, F.Id("p"), Comma, Sp, F.Id("n"), Sp, InMacro, Sp, Bits, Comma, RowBreak, Grp(),
                    Sp, Open, Forall, Sp, F.Id("E"), Sp, Colon, Sp, Naturals, Sp, To, Sp, Bits, Comma, Sp,
                    F.Id("E"), Open, D(0), Close, Sp, Eq, Sp, F.Id("p"), Sp, Implies, Sp, F.Id("E"), Open, D(1),
                    Close, Sp, Eq, Sp, D(0), Sp, Implies, Sp, F.Id("E"), Open, D(2), Close, Sp, Eq, Sp,
                    F.Id("n"), Sp, Implies, Sp, F.Id("E"), Open, D(3), Close, Sp, Eq, Sp, D(0), Sp, Implies, Sp,
                    Resolves(Preset, D(5)), Close, Sp, Land, RowBreak, Grp(), Sp, Resolves(Seq(Operatorname,
                    Grp(F.Id("feedback"))), D(4)), End, Grp(F.Id("gathered"))),
                DescribeRole.Theorem, AssessedProvenance.FromRepo(Moore),
                "The observer knows the public words p and n and wants the private word. On every ring "
                + "the flux word p, 0, n, 0 followed by any flux determines it in five ticks. The "
                + "strategy feedback determines it in four ticks.",
                "If a strategy does not separate two private words within L >= 3 ticks, the two runs "
                + "have the same readings, and by the theorem on two codes with the same readings there "
                + "is an axis k on which one word has the code 2, the axis k + 1 follows a sequence "
                + "wave_a, and the axis k + 2 is zero at the times congruent to a - 1. The chosen fluxes "
                + "make the readings of the axis k + 1 visible: with the fluxes p, 0, n, 0 they are y(1), "
                + "y(2) + y(0), y(3) + y(1) + y(0) and y(4) + y(2) for y = n(k + 1). For each of the "
                + "three phases these values are constant on the first three times, so the axis k + 1 "
                + "carries no cyclic code; it carries the code 2 and shows the bits of the axis k + 2, "
                + "which are then 1 at a time where they should be 0. With feedback the flux of the third "
                + "tick is chosen so that the pattern wave_a breaks at time 3 for every phase."),
            Entry("feistel-cells-reading-three", "readingTime_three",
                "The reading time for three axes",
                Seq(Begin, Grp(F.Id("gathered")), Forall, Sp, F.Id("p"), Comma, Sp, F.Id("n"), Sp, InMacro, Sp,
                    Three, Comma, RowBreak, Grp(), Sp, Open, Forall, Sp, F.Id("E"), Sp, Colon, Sp, Naturals, Sp,
                    To, Sp, Three, Comma, Sp, F.Id("E"), Open, D(0), Close, Sp, Eq, Sp, F.Id("p"), Sp, Implies,
                    Sp, F.Id("E"), Open, D(1), Close, Sp, Eq, Sp, D(0), Sp, Implies, Sp, F.Id("E"), Open, D(2),
                    Close, Sp, Eq, Sp, F.Id("n"), Sp, Implies, Sp, Resolves(Preset, D(4)), Close, Sp, Land,
                    RowBreak, Grp(), Sp, Open, F.Id("n"), Sp, Eq, Sp, D(0), Sp, Implies, Sp, Forall, Sp,
                    F.Id("E"), Sp, Colon, Sp, Naturals, Sp, To, Sp, Three, Comma, Sp, F.Id("E"), Open, D(0),
                    Close, Sp, Eq, Sp, F.Id("p"), Sp, Plus, Sp, D(1), Sp, Implies, Sp, F.Id("E"), Open, D(1),
                    Close, Sp, Eq, Sp, D(1), Sp, Implies, Sp, Resolves(Preset, D(3)), Close, Sp, Land, RowBreak,
                    Grp(), Sp, LeastAdaptive(Three, ThreeOrFour), Sp, Land, RowBreak, Grp(), Sp,
                    LeastPreset(Three, ThreeOrFour), End, Grp(F.Id("gathered"))),
                DescribeRole.Theorem, AssessedProvenance.FromRepo(Moore),
                "Here 1 denotes the public word 111 and 0 the word 000. For three axes the flux word p, "
                + "0, n followed by any flux determines the private word in four ticks. At n = 000 the "
                + "word p + 111, 111 followed by any flux does it in three ticks. These numbers are the "
                + "least possible ones, over all strategies with feedback and over all preset words: "
                + "three ticks for n = 000 and four ticks for the seven other words n, whatever p is. For "
                + "three axes feedback saves nothing.",
                "For the lower bound a strategy of three ticks is fixed. For n different from 000 one "
                + "finds an axis k with n(k + 1) = 1 and n(k + 2) = 0, or n = 111. The codes on the axes "
                + "k + 1 and k + 2 can then be chosen so that these axes show the pattern which hides the "
                + "code 2 on the axis k for three ticks. The choice is possible although the second flux "
                + "may depend on the first answer, because there are always two codes with the same first "
                + "and different second readings. Two ticks never suffice for three axes: of the codes 0, "
                + "1, 2 two have equal first and second readings when the next two bits are 1 and 0 at "
                + "time 1."),
            Entry("feistel-cells-reading-many", "readingTime_of_four_le",
                "The reading time for four or more axes",
                Seq(Begin, Grp(F.Id("gathered")), Forall, Sp, F.Id("d"), Sp, InMacro, Sp, Naturals, Comma, Sp,
                    D(4), Sp, Le, Sp, F.Id("d"), Sp, Implies, Sp, Forall, Sp, F.Id("p"), Comma, Sp, F.Id("n"),
                    Sp, InMacro, Sp, Bits, Comma, RowBreak, Grp(), Sp, LeastAdaptive(Bits, D(4)), Sp, Land,
                    RowBreak, Grp(), Sp, Open, LeastPreset(Bits, D(4)), Sp, Lor, RowBreak, Grp(), Sp,
                    LeastPreset(Bits, D(5)), Close, End, Grp(F.Id("gathered"))),
                DescribeRole.Theorem, AssessedProvenance.FromRepo(Moore),
                "For four or more axes there is no exceptional public word. The least number of ticks "
                + "over all strategies with feedback is four for every p and n. The least length of a "
                + "preset word that determines the private word is four or five.",
                "For n = 0 a hidden code needs the pattern 0, 1, 1 on the axis k + 1 and a zero at time "
                + "2 on the axis k + 2. The bit of the axis k + 3 at time 1 can be set through its own "
                + "code, which needs four different axes; this is where three and four axes differ. For "
                + "three axes k + 3 is the axis k itself.",
                "The two preset values cannot be merged into one. By a finite computation that is not "
                + "part of the formal statement, the least preset length is four for every n when d = 4, "
                + "while for d = 5 it is five for n = 10000. So for some public words of a ring with five "
                + "axes feedback saves a tick.",
                "The two theorems on least numbers of ticks do not cover rings with one or two axes. By a "
                + "finite computation that is not part of the formal statement, the least number of ticks "
                + "for two axes is 3, 4, 4, 2 for n = 00, 01, 10, 11, and for one axis it is 3 and 2 for n "
                + "= 0 and n = 1, whatever p is. Preset words reach the same numbers as strategies with "
                + "feedback there."))));
}
