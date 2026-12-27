using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ObserverMemory.FeistelCells;

internal sealed class ReadingSpectrumDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/ObserverMemory/FeistelCells/ReadingSpectrum.";

    private static Formula Axes { get; } = Seq(Mathbb, Grp(F.Id("Z")), Slash, F.Id("d"));

    private static Formula Naturals { get; } = Seq(Mathbb, Grp(F.Id("N")));

    private static Formula Bits { get; } = Seq(Operatorname, Grp(F.Id("Bits")), Open, F.Id("d"), Close);

    private static Formula Words { get; } = Seq(Operatorname, Grp(F.Id("Word")), Open, F.Id("d"), Close);

    private static Formula States { get; } = Seq(Operatorname, Grp(F.Id("State")), Open, F.Id("d"), Close);

    private static Formula Ring { get; } =
        Seq(Forall, Sp, F.Id("d"), Sp, InMacro, Sp, Naturals, Comma, Sp, OpenBracket, Operatorname,
            Grp(F.Id("NeZero")), Open, F.Id("d"), Close, CloseBracket);

    private static Formula AnyRing { get; } = Seq(Forall, Sp, F.Id("d"), Sp, InMacro, Sp, Naturals);

    private static Formula Blocks10(Formula n) => Seq(Operatorname, Grp(F.Id("blocks")), Open, n, Close);

    private static Formula Count(Formula n, Formula v) =>
        Seq(Operatorname, Grp(F.Id("readingCount")), Open, n, Comma, Sp, v, Close);

    private static Formula Masked(Formula mask, Formula flux) =>
        Seq(Operatorname, Grp(F.Id("maskedTick")), Underscore, Grp(mask, Comma, flux));

    private static Formula StepCount(Formula v) =>
        Seq(Lvert, Sp, OpenBrace, Delta, Sp, InMacro, Sp, Words, Sp, Mid, Sp, Open, Masked(Seq(Delta, Apos),
            Seq(F.Id("E"), Apos)), Open, Masked(Delta, F.Id("E")), Open, F.Id("s"), Close, Close, Close,
            Underscore, Grp(F.Id("n")), Sp, Eq, Sp, v, CloseBrace, Sp, Rvert);

    private static Formula Quarter { get; } = Seq(Operatorname, Grp(F.Id("quarterEntropy")));

    private static Formula StepBits(Formula n) => Seq(Operatorname, Grp(F.Id("stepBits")), Open, n, Close);

    private static DocumentBlock.Describe Entry(string id, string name, string title, Formula statement,
        DescribeRole role, AssessedProvenance provenance, params string[] narrative) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.FromAuthor(Disp(statement)), provenance,
            Blocks([.. narrative.Select(text => Paragraph(Text(text)))]), role);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "One public step of the ring cell adds the reading F(n, u) of the private word to known data. "
        + "The number of private words with a given reading is a product of powers of two and three "
        + "governed by the number b of cyclic blocks 10 of n. For a uniform private word, or for a "
        + "uniform mask in the tick before, the step has d - b(1 - H(1/4)) bits of entropy.",
        H("The distribution of one public step"),
        Blocks(
            Entry("feistel-cells-blocks", "blocks",
                "Cyclic blocks 10",
                Seq(AnyRing, Comma, Sp, Forall, Sp, F.Id("n"), Sp, InMacro, Sp, Bits, Comma, Sp,
                    Blocks10(F.Id("n")), Sp, Eq, Sp, Lvert, Sp, OpenBrace, F.Id("k"), Sp, InMacro, Sp, Axes, Sp,
                    Mid, Sp, F.Id("n"), Open, F.Id("k"), Close, Sp, Eq, Sp, D(1), Sp, Land, Sp, F.Id("n"), Open,
                    F.Id("k"), Sp, Plus, Sp, D(1), Close, Sp, Eq, Sp, D(0), CloseBrace, Sp, Rvert),
                DescribeRole.Definition, AssessedProvenance.FromRepo(),
                "Read the word n around the circle of axes. The number of places where a 1 is followed "
                + "by a 0 is the number of maximal runs of ones, if n is not constant, and 0 if n is "
                + "constant. It is written b below. For d = 0 the axes are the integers and the "
                + "number of elements of an infinite set is read as 0; the results of this page are "
                + "about d >= 1."),
            Entry("feistel-cells-reading-count", "readingCount",
                "The multiplicity of a reading",
                Seq(AnyRing, Comma, Sp, Forall, Sp, F.Id("n"), Comma, Sp, F.Id("v"), Sp, InMacro, Sp, Bits, Comma,
                    Sp, Count(F.Id("n"), F.Id("v")), Sp, Eq, Sp, Lvert, Sp, OpenBrace, F.Id("u"), Sp, InMacro,
                    Sp, Words, Sp, Mid, Sp, Operatorname, Grp(F.Id("gates")), Open, F.Id("u"), Close, Open,
                    F.Id("n"), Close, Sp, Eq, Sp, F.Id("v"), CloseBrace, Sp, Rvert),
                DescribeRole.Definition, AssessedProvenance.FromRepo(),
                "The number of private words u whose reading F(n, u) at the public word n is v."),
            Entry("feistel-cells-masked-tick", "maskedTick",
                "The tick with a mask",
                Seq(Forall, Sp, F.Id("d"), Sp, InMacro, Sp, Naturals, Comma, Sp, Forall, Sp, Delta, Sp, InMacro,
                    Sp, Words, Comma, Sp, Forall, Sp, F.Id("E"), Sp, InMacro, Sp, Bits, Comma, Sp, Masked(Delta,
                    F.Id("E")), Sp, Eq, Sp, Operatorname, Grp(F.Id("tick")), Underscore, Grp(Operatorname,
                    Grp(F.Id("gates")), Comma, F.Id("u"), Sp, Mapsto, Sp, Operatorname, Grp(F.Id("turn")), Open,
                    F.Id("k"), Sp, Mapsto, Sp, Operatorname, Grp(F.Id("xor")), Open, F.Id("u"), Open, F.Id("k"),
                    Close, Comma, Sp, Delta, Open, F.Id("k"), Close, Close, Close), Open, F.Id("E"), Close),
                DescribeRole.Definition, AssessedProvenance.FromRepo(),
                "A mask Delta is a word of codes. Before the rotation it is added to the private word, "
                + "on every axis by the bitwise sum xor of the two bits of the codes. The mask of a tick "
                + "has no influence on the public word made in that tick; it changes the private word "
                + "used in the next one."),
            Entry("feistel-cells-quarter-entropy", "quarterEntropy",
                "The entropy of a biased bit",
                Seq(Quarter, Sp, Eq, Sp, Frac, Grp(Operatorname, Grp(F.Id("binEntropy")), Open, D(1), Sp, Slash,
                    Sp, D(4), Close), Grp(Log, Sp, D(2))),
                DescribeRole.Definition, AssessedProvenance.FromRepo(),
                "The function binEntropy(p) = -p log p - (1 - p) log(1 - p) is the entropy of a bit "
                + "that is 1 with probability p, with natural logarithms. Division by log 2 gives bits. "
                + "The value H(1/4) is about 0.811278."),
            Entry("feistel-cells-step-bits", "stepBits",
                "The number of bits of a public step",
                Seq(AnyRing, Comma, Sp, Forall, Sp, F.Id("n"), Sp, InMacro, Sp, Bits, Comma, Sp,
                    StepBits(F.Id("n")), Sp, Eq, Sp, F.Id("d"), Sp, Minus, Sp, Blocks10(F.Id("n")), Sp, Open,
                    D(1), Sp, Minus, Sp, Quarter, Close),
                DescribeRole.Definition, AssessedProvenance.FromRepo(),
                "A step made at the public word n shows one bit for each axis, reduced by 1 - H(1/4), "
                + "which is about 0.188722, for each cyclic block 10 of n."),
            Entry("feistel-cells-reading-spectrum", "reading_spectrum",
                "The spectrum of the round function",
                Seq(Begin, Grp(F.Id("gathered")), Ring, Comma, Sp, Forall, Sp, F.Id("n"), Sp, InMacro, Sp, Bits,
                    Comma, RowBreak, Grp(), Sp, Open, Forall, Sp, F.Id("v"), Sp, InMacro, Sp, Bits, Comma, Sp,
                    Count(F.Id("n"), F.Id("v")), Sp, Eq, Sp, D(2), Caret, Grp(F.Id("d"), Sp, Minus, Sp,
                    Blocks10(F.Id("n"))), Sp, Cdot, Sp, D(3), Caret, Grp(Blocks10(F.Id("n")), Sp, Minus, Sp,
                    Lvert, Sp, OpenBrace, F.Id("k"), Sp, InMacro, Sp, Axes, Sp, Mid, Sp, F.Id("n"), Open,
                    F.Id("k"), Sp, Plus, Sp, D(1), Close, Sp, Eq, Sp, D(1), Sp, Land, Sp, F.Id("n"), Open,
                    F.Id("k"), Sp, Plus, Sp, D(2), Close, Sp, Eq, Sp, D(0), Sp, Land, Sp, F.Id("v"), Open,
                    F.Id("k"), Close, Sp, Eq, Sp, D(0), CloseBrace, Sp, Rvert), Close, Sp, Land, RowBreak, Grp(),
                    Sp, Open, Forall, Sp, F.Id("i"), Sp, InMacro, Sp, Naturals, Comma, Sp, F.Id("i"), Sp, Le, Sp,
                    Blocks10(F.Id("n")), Sp, Implies, Sp, Lvert, Sp, OpenBrace, F.Id("v"), Sp, InMacro, Sp, Bits,
                    Sp, Mid, Sp, Count(F.Id("n"), F.Id("v")), Sp, Eq, Sp, D(2), Caret, Grp(F.Id("d"), Sp, Minus,
                    Sp, Blocks10(F.Id("n"))), Sp, Cdot, Sp, D(3), Caret, Grp(Blocks10(F.Id("n")), Sp, Minus, Sp,
                    F.Id("i")), CloseBrace, Sp, Rvert, Sp, Eq, RowBreak, Grp(), Sp, D(2), Caret, Grp(F.Id("d"),
                    Sp, Minus, Sp, Blocks10(F.Id("n"))), Sp, Operatorname, Grp(F.Id("choose")), Open,
                    Blocks10(F.Id("n")), Comma, Sp, F.Id("i"), Close, Close, End, Grp(F.Id("gathered"))),
                DescribeRole.Theorem, AssessedProvenance.FromRepo(),
                "Among the 4^d private words exactly 2^(d - b) 3^(b - i) have the reading v at n. Here "
                + "b is the number of cyclic blocks 10 of n and i is the number of axes k with n(k + 1) = "
                + "1, n(k + 2) = 0 and v(k) = 0. For every i from 0 to b exactly 2^(d - b) C(b, i) words "
                + "v have this multiplicity, where C(b, i) is the binomial coefficient.",
                "The axes are independent. On an axis whose two neighbours show (0, 0), (0, 1) or (1, "
                + "1) the four gates 0, 1, y, 1 + yz take the value 1 twice and the value 0 twice. If the "
                + "neighbours show (1, 0), three gates give 1 and one gives 0. The multiplicity of v is "
                + "the product over all axes, and there are b axes of the second kind. Every reading "
                + "occurs, since no factor is zero.",
                "Example. For three axes a word n that is not constant has exactly one cyclic block 10. "
                + "If n is 000 or 111, then b = 0 and each of the eight readings is taken by eight of the "
                + "64 private words. For the six other words n one has b = 1: four readings are taken "
                + "four times and four readings are taken twelve times."),
            Entry("feistel-cells-masked-spectrum", "masked_reading_spectrum",
                "The next public step under masks",
                Seq(Begin, Grp(F.Id("gathered")), Ring, Comma, RowBreak, Grp(), Sp, Open, Forall, Sp, F.Id("u"),
                    Sp, InMacro, Sp, Words, Comma, Sp, Operatorname, Grp(F.Id("Bijective")), Open, Delta, Sp,
                    InMacro, Sp, Words, Sp, Mapsto, Sp, Operatorname, Grp(F.Id("turn")), Open, F.Id("k"), Sp,
                    Mapsto, Sp, Operatorname, Grp(F.Id("xor")), Open, F.Id("u"), Open, F.Id("k"), Close, Comma,
                    Sp, Delta, Open, F.Id("k"), Close, Close, Close, Close, Close, Sp, Land, RowBreak, Grp(), Sp,
                    Open, Forall, Sp, F.Id("s"), Sp, InMacro, Sp, States, Comma, Sp, Forall, Sp, F.Id("E"),
                    Comma, Sp, F.Id("E"), Apos, Sp, InMacro, Sp, Bits, Comma, Sp, Forall, Sp, Delta, Apos, Sp,
                    InMacro, Sp, Words, Comma, Sp, Forall, Sp, F.Id("n"), Apos, Sp, InMacro, Sp, Bits, Comma, Sp,
                    F.Id("n"), Apos, Sp, Eq, Sp, F.Id("s"), Underscore, Grp(F.Id("p")), Sp, Plus, Sp,
                    Operatorname, Grp(F.Id("gates")), Open, F.Id("s"), Underscore, Grp(F.Id("u")), Close, Open,
                    F.Id("s"), Underscore, Grp(F.Id("n")), Close, Sp, Plus, Sp, F.Id("E"), Sp, Implies, RowBreak,
                    Grp(), Sp, Open, Forall, Sp, F.Id("v"), Sp, InMacro, Sp, Bits, Comma, Sp,
                    StepCount(F.Id("v")), Sp, Eq, Sp, Count(Seq(F.Id("n"), Apos), Seq(F.Id("v"), Sp, Minus, Sp,
                    Open, F.Id("s"), Underscore, Grp(F.Id("n")), Sp, Plus, Sp, F.Id("E"), Apos, Close)), Close,
                    Sp, Land, RowBreak, Grp(), Sp, Open, Forall, Sp, F.Id("i"), Sp, InMacro, Sp, Naturals, Comma,
                    Sp, F.Id("i"), Sp, Le, Sp, Blocks10(Seq(F.Id("n"), Apos)), Sp, Implies, RowBreak, Grp(), Sp,
                    Lvert, Sp, OpenBrace, F.Id("v"), Sp, InMacro, Sp, Bits, Sp, Mid, Sp, StepCount(F.Id("v")),
                    Sp, Eq, Sp, D(2), Caret, Grp(F.Id("d"), Sp, Minus, Sp, Blocks10(Seq(F.Id("n"), Apos))), Sp,
                    Cdot, Sp, D(3), Caret, Grp(Blocks10(Seq(F.Id("n"), Apos)), Sp, Minus, Sp, F.Id("i")),
                    CloseBrace, Sp, Rvert, Sp, Eq, RowBreak, Grp(), Sp, D(2), Caret, Grp(F.Id("d"), Sp, Minus,
                    Sp, Blocks10(Seq(F.Id("n"), Apos))), Sp, Operatorname, Grp(F.Id("choose")), Open,
                    Blocks10(Seq(F.Id("n"), Apos)), Comma, Sp, F.Id("i"), Close, Close, Close, End,
                    Grp(F.Id("gathered"))),
                DescribeRole.Theorem, AssessedProvenance.FromRepo(),
                "Fix a state s and make two ticks with masks Delta and Delta' and fluxes E and E'. The "
                + "public word after the first tick is n' = s_p + F(s_n, s_u) + E, whatever the mask is. "
                + "As the mask Delta runs over all 4^d words, the private word after the first tick runs "
                + "over all words exactly once. So the public word after the second tick is v for as many "
                + "masks as there are private words with the reading v - (s_n + E') at n', and its "
                + "distribution has the spectrum of the round function at n'.",
                "A mask of one tick therefore becomes visible only one tick later, and as much of it is "
                + "visible as of a private word chosen at random."),
            Entry("feistel-cells-entropy-reading", "entropy_reading",
                "The entropy of a reading",
                Seq(Begin, Grp(F.Id("gathered")), Ring, Comma, RowBreak, Grp(), Sp, Quarter, Sp, Eq, Sp, D(2),
                    Sp, Minus, Sp, Frac, Grp(D(3)), Grp(D(4)), Sp, Log, Underscore, Grp(D(2)), Sp, D(3), Sp,
                    Land, RowBreak, Grp(), Sp, Open, Forall, Sp, F.Id("n"), Sp, InMacro, Sp, Bits, Comma, Sp,
                    Open, Forall, Sp, F.Id("c"), Sp, InMacro, Sp, Bits, Comma, Sp, Operatorname,
                    Grp(F.Id("shannonEntropy")), Open, F.Id("v"), Sp, InMacro, Sp, Bits, Sp, Mapsto, Sp, Frac,
                    Grp(Count(F.Id("n"), Seq(F.Id("v"), Sp, Minus, Sp, F.Id("c")))), Grp(D(4), Caret,
                    Grp(F.Id("d"))), Close, Sp, Eq, Sp, StepBits(F.Id("n")), Sp, Log, Sp, D(2), Close, Sp, Land,
                    RowBreak, Grp(), Sp, Sum, Underscore, Grp(F.Id("u"), Sp, InMacro, Sp, Words), Sp, Log, Open,
                    Count(F.Id("n"), Seq(Operatorname, Grp(F.Id("gates")), Open, F.Id("u"), Close, Open,
                    F.Id("n"), Close)), Close, Sp, Eq, Sp, D(4), Caret, Grp(F.Id("d")), Sp, Open, D(2), Sp,
                    F.Id("d"), Sp, Log, Sp, D(2), Sp, Minus, Sp, StepBits(F.Id("n")), Sp, Log, Sp, D(2), Close,
                    Close, End, Grp(F.Id("gathered"))),
                DescribeRole.Theorem, AssessedProvenance.FromRepo(),
                "The function shannonEntropy of a weight w is the sum of -w(v) log w(v) with natural "
                + "logarithms. For a uniform private word the reading at n has d - b(1 - H(1/4)) bits of "
                + "entropy, and a translation by a known word c does not change this. The second clause "
                + "gives the mean over all private words of the logarithm of the number of words that "
                + "share the reading: this is the number of nats about u that stay hidden after the "
                + "reading is known, and it adds up with the entropy of the reading to log 4^d = 2 d log "
                + "2.",
                "The reading is a family of independent bits, d - b of them fair and b of them equal to "
                + "1 with probability 3/4. Entropies of independent bits add. The value H(1/4) = 2 - "
                + "(3/4) log_2 3 follows from log 4 = 2 log 2."))));
}
