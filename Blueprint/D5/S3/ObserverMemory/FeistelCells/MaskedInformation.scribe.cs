using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ObserverMemory.FeistelCells;

internal sealed class MaskedInformationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/ObserverMemory/FeistelCells/MaskedInformation.";

    private static Formula Naturals { get; } = Seq(Mathbb, Grp(F.Id("N")));

    private static Formula Reals { get; } = Seq(Mathbb, Grp(F.Id("R")));

    private static Formula Bits { get; } = Seq(Operatorname, Grp(F.Id("Bits")), Open, F.Id("d"), Close);

    private static Formula Words { get; } = Seq(Operatorname, Grp(F.Id("Word")), Open, F.Id("d"), Close);

    private static Formula States { get; } = Seq(Operatorname, Grp(F.Id("State")), Open, F.Id("d"), Close);

    private static Formula Ring { get; } =
        Seq(Forall, Sp, F.Id("d"), Comma, Sp, F.Id("T"), Sp, InMacro, Sp, Naturals, Comma, Sp, OpenBracket,
            Operatorname, Grp(F.Id("NeZero")), Open, F.Id("d"), Close, CloseBracket);

    private static Formula SampleSet { get; } =
        Seq(Operatorname, Grp(F.Id("Sample")), Open, Mathcal, Grp(F.Id("A")), Comma, Sp, F.Id("d"), Comma, Sp,
            F.Id("T"), Close);

    private static Formula SampleWeight { get; } =
        Seq(Operatorname, Grp(F.Id("mass")), Underscore, Grp(Mu, Comma, F.Id("T")));

    private static Formula Law(Formula x) =>
        Seq(Operatorname, Grp(F.Id("pushforward")), Open, x, Comma, Sp, SampleWeight, Close);

    private static Formula Past(Formula t) =>
        Seq(Operatorname, Grp(F.Id("publicPast")), Underscore, Grp(F.Id("g"), Comma, SigmaLower, Comma, t));

    private static Formula Private(Formula t) =>
        Seq(Operatorname, Grp(F.Id("privateWord")), Underscore, Grp(t));

    private static Formula Position(Formula t) =>
        Seq(Operatorname, Grp(F.Id("position")), Underscore, Grp(SigmaLower, Comma, t));

    private static Formula Flux(Formula t) =>
        Seq(Operatorname, Grp(F.Id("flux")), Underscore, Grp(SigmaLower, Comma, t));

    private static Formula Joint(Formula x, Formula y) =>
        Seq(Omega, Apos, Sp, Mapsto, Sp, Open, x, Open, Omega, Apos, Close, Comma, Sp, y, Open, Omega, Apos,
            Close, Close);

    private static Formula Count(Formula n, Formula v) =>
        Seq(Operatorname, Grp(F.Id("readingCount")), Open, n, Comma, Sp, v, Close);

    private static Formula Gates(Formula u, Formula n) =>
        Seq(Operatorname, Grp(F.Id("gates")), Open, u, Close, Open, n, Close);

    private static Formula StepBits(Formula n) => Seq(Operatorname, Grp(F.Id("stepBits")), Open, n, Close);

    private static Formula Strategy { get; } =
        Seq(Operatorname, Grp(F.Id("List")), Open, Bits, Close, Sp, To, Sp, Bits);

    private static Formula Rules { get; } =
        Seq(Forall, Sp, SigmaLower, Sp, Colon, Sp, Mathcal, Grp(F.Id("A")), Sp, To, Sp, Strategy);

    private static Formula Weights { get; } =
        Seq(Forall, Sp, Mu, Sp, Colon, Sp, Mathcal, Grp(F.Id("A")), Sp, Times, Sp, States, Sp, To, Sp, Reals,
            Comma, Sp, Forall, Sp, F.Id("g"), Sp, Colon, Sp, Mathcal, Grp(F.Id("A")), Sp, To, Sp, Mathcal,
            Grp(F.Id("G")), Comma, Sp, Rules);

    private static Formula History { get; } = Seq(Operatorname, Grp(F.Id("privateHistory")));

    private static Formula MeanBits(Formula t) =>
        Seq(Open, Sum, Underscore, Grp(Omega, Sp, InMacro, Sp, SampleSet), Sp, SampleWeight, Open, Omega, Close,
            Sp, StepBits(Seq(Position(t), Open, Omega, Close)), Close);

    private static Formula ResultPlay { get; } =
        Seq(Operatorname, Grp(F.Id("maskedPlay")), Underscore, Grp(SigmaLower, Open, F.Id("a"), Close, Comma,
            Operatorname, Grp(F.Id("masks")), Open, F.Id("w"), Close), Open, F.Id("s"), Close, Open, F.Id("t"),
            Close);

    private static Formula Posterior(Formula u, Formula n, Formula v) =>
        Seq(Begin, Grp(F.Id("cases")), Count(n, Gates(v, n)), Caret, Grp(Minus, D(1)), Sp, Amp, Sp, Gates(u, n),
            Sp, Eq, Sp, Gates(v, n), Comma, RowBreak, Grp(), Sp, D(0), Sp, Amp, Sp, F.Text,
            Grp(F.Id("otherwise")), End, Grp(F.Id("cases")));

    private static DocumentBlock.Describe Entry(string id, string name, string title, Formula statement,
        DescribeRole role, AssessedProvenance provenance, params string[] narrative) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.FromAuthor(Disp(statement)), provenance,
            Blocks([.. narrative.Select(text => Paragraph(Text(text)))]), role);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Independent uniform masks are added to the private word of the ring cell at every tick, and "
        + "the flux may depend on the public past and on auxiliary randomness. Then every private word "
        + "after the start is uniform and independent of the public past, the public step made at n_t "
        + "carries exactly d - b(n_t)(1 - H(1/4)) bits about it, no later record adds anything, and the "
        + "information about different private words adds up.",
        H("What the public record tells about the masked private words"),
        Blocks(
            Entry("feistel-cells-pushforward-mean", "pushforward_mul_sum",
                "The mean of a function of a random variable",
                Seq(Begin, Grp(F.Id("gathered")), Forall, Sp, F.Id("S"), Comma, Sp, F.Id("B"), Comma, Sp,
                    OpenBracket, Operatorname, Grp(F.Id("Fintype")), Open, F.Id("S"), Close, CloseBracket, Comma,
                    Sp, OpenBracket, Operatorname, Grp(F.Id("Fintype")), Open, F.Id("B"), Close, CloseBracket,
                    Comma, Sp, Forall, Sp, F.Id("P"), Sp, Colon, Sp, F.Id("S"), Sp, To, Sp, Reals, Comma, Sp,
                    Forall, Sp, F.Id("X"), Sp, Colon, Sp, F.Id("S"), Sp, To, Sp, F.Id("B"), Comma, Sp, Forall,
                    Sp, Varphi, Sp, Colon, Sp, F.Id("B"), Sp, To, Sp, Reals, Comma, RowBreak, Grp(), Sp, Sum,
                    Underscore, Grp(F.Id("b"), Sp, InMacro, Sp, F.Id("B")), Sp, Operatorname,
                    Grp(F.Id("pushforward")), Open, F.Id("X"), Comma, Sp, F.Id("P"), Close, Open, F.Id("b"),
                    Close, Sp, Varphi, Open, F.Id("b"), Close, Sp, Eq, Sp, Sum, Underscore, Grp(Omega, Sp,
                    InMacro, Sp, F.Id("S")), Sp, F.Id("P"), Open, Omega, Close, Sp, Varphi, Open, F.Id("X"),
                    Open, Omega, Close, Close, End, Grp(F.Id("gathered"))),
                DescribeRole.Theorem, AssessedProvenance.FromRepo(),
                "The weight pushforward(X, P) gives to b the total weight P of the points with X = b; "
                + "it is the law of X when P is a probability weight. Summing a function of the values of "
                + "X against this law gives the weighted sum over the sample space. This is the change of "
                + "variables formula for finite sums: the sample space is split into the sets on which X "
                + "is constant."),
            Entry("feistel-cells-masked-play", "maskedPlay",
                "The run with masks and feedback",
                Seq(Begin, Grp(F.Id("gathered")), Forall, Sp, F.Id("d"), Sp, InMacro, Sp, Naturals, Comma, Sp,
                    Forall, Sp, SigmaLower, Sp, Colon, Sp, Strategy, Comma, Sp, Forall, Sp, Delta, Sp, Colon, Sp,
                    Naturals, Sp, To, Sp, Words, Comma, Sp, Forall, Sp, F.Id("s"), Sp, InMacro, Sp, States,
                    Comma, RowBreak, Grp(), Sp, Operatorname, Grp(F.Id("maskedPlay")), Underscore,
                    Grp(SigmaLower, Comma, Delta), Open, F.Id("s"), Close, Open, D(0), Close, Sp, Eq, Sp, Open,
                    OpenBracket, F.Id("s"), Underscore, Grp(F.Id("n")), Comma, Sp, F.Id("s"), Underscore,
                    Grp(F.Id("p")), CloseBracket, Comma, Sp, F.Id("s"), Close, Comma, RowBreak, Grp(), Sp,
                    Forall, Sp, F.Id("t"), Sp, InMacro, Sp, Naturals, Comma, Sp, Forall, Sp, F.Id("h"), Sp,
                    InMacro, Sp, Operatorname, Grp(F.Id("List")), Open, Bits, Close, Comma, Sp, Forall, Sp,
                    F.Id("x"), Sp, InMacro, Sp, States, Comma, Sp, Operatorname, Grp(F.Id("maskedPlay")),
                    Underscore, Grp(SigmaLower, Comma, Delta), Open, F.Id("s"), Close, Open, F.Id("t"), Close,
                    Sp, Eq, Sp, Open, F.Id("h"), Comma, Sp, F.Id("x"), Close, Sp, Implies, RowBreak, Grp(), Sp,
                    Operatorname, Grp(F.Id("maskedPlay")), Underscore, Grp(SigmaLower, Comma, Delta), Open,
                    F.Id("s"), Close, Open, F.Id("t"), Sp, Plus, Sp, D(1), Close, Sp, Eq, Sp, Open, Open,
                    Operatorname, Grp(F.Id("maskedTick")), Underscore, Grp(Delta, Open, F.Id("t"), Close, Comma,
                    SigmaLower, Open, F.Id("h"), Close), Open, F.Id("x"), Close, Close, Underscore,
                    Grp(F.Id("n")), Sp, Colon, Colon, Sp, F.Id("h"), Comma, Sp, Operatorname,
                    Grp(F.Id("maskedTick")), Underscore, Grp(Delta, Open, F.Id("t"), Close, Comma, SigmaLower,
                    Open, F.Id("h"), Close), Open, F.Id("x"), Close, Close, End, Grp(F.Id("gathered"))),
                DescribeRole.Definition, AssessedProvenance.FromRepo(),
                "The list of public words is kept as in a run without masks, the most recent word "
                + "first. At the tick t the flux is computed from this list by the rule sigma, and the "
                + "mask Delta(t) enters the private update."),
            Entry("feistel-cells-words", "words",
                "The masked private words",
                Seq(Begin, Grp(F.Id("gathered")), Forall, Sp, F.Id("d"), Sp, InMacro, Sp, Naturals, Comma, Sp,
                    Forall, Sp, F.Id("u"), Sp, InMacro, Sp, Words, Comma, Sp, Forall, Sp, Delta, Sp, Colon, Sp,
                    Naturals, Sp, To, Sp, Words, Comma, Sp, Operatorname, Grp(F.Id("words")), Open, F.Id("u"),
                    Comma, Sp, Delta, Close, Open, D(0), Close, Sp, Eq, Sp, F.Id("u"), Sp, Land, RowBreak, Grp(),
                    Sp, Open, Forall, Sp, F.Id("t"), Sp, InMacro, Sp, Naturals, Comma, Sp, Operatorname,
                    Grp(F.Id("words")), Open, F.Id("u"), Comma, Sp, Delta, Close, Open, F.Id("t"), Sp, Plus, Sp,
                    D(1), Close, Sp, Eq, Sp, Operatorname, Grp(F.Id("turn")), Open, F.Id("k"), Sp, Mapsto, Sp,
                    Operatorname, Grp(F.Id("xor")), Open, Operatorname, Grp(F.Id("words")), Open, F.Id("u"),
                    Comma, Sp, Delta, Close, Open, F.Id("t"), Close, Open, F.Id("k"), Close, Comma, Sp, Delta,
                    Open, F.Id("t"), Close, Open, F.Id("k"), Close, Close, Close, Close, End,
                    Grp(F.Id("gathered"))),
                DescribeRole.Definition, AssessedProvenance.FromRepo(),
                "The private words do not depend on the public words or on the fluxes. The word at time "
                + "t is written u_t."),
            Entry("feistel-cells-sample", "Sample",
                "The sample space",
                Seq(Forall, Sp, Mathcal, Grp(F.Id("A")), Comma, Sp, Forall, Sp, F.Id("d"), Comma, Sp, F.Id("T"),
                    Sp, InMacro, Sp, Naturals, Comma, Sp, SampleSet, Sp, Eq, Sp, Open, Mathcal, Grp(F.Id("A")),
                    Sp, Times, Sp, States, Close, Sp, Times, Sp, Open, Operatorname, Grp(F.Id("Fin")), Open,
                    F.Id("T"), Close, Sp, To, Sp, Words, Close),
                DescribeRole.Definition, AssessedProvenance.FromRepo(),
                "A sample ((a, s), w) consists of the auxiliary randomness a, the initial state s and "
                + "the masks w(0), ..., w(T - 1) of the first T ticks. The number T is called the "
                + "horizon."),
            Entry("feistel-cells-masks", "masks",
                "The masks of a sample at all times",
                Seq(Forall, Sp, F.Id("d"), Comma, Sp, F.Id("T"), Sp, InMacro, Sp, Naturals, Comma, Sp, Forall,
                    Sp, F.Id("w"), Sp, Colon, Sp, Operatorname, Grp(F.Id("Fin")), Open, F.Id("T"), Close, Sp, To,
                    Sp, Words, Comma, Sp, Forall, Sp, F.Id("t"), Sp, InMacro, Sp, Naturals, Comma, Sp,
                    Operatorname, Grp(F.Id("masks")), Open, F.Id("w"), Close, Open, F.Id("t"), Close, Sp, Eq, Sp,
                    Begin, Grp(F.Id("cases")), F.Id("w"), Open, F.Id("t"), Close, Sp, Amp, Sp, F.Id("t"), Sp, Lt,
                    Sp, F.Id("T"), Comma, RowBreak, Grp(), Sp, D(0), Sp, Amp, Sp, F.Text, Grp(F.Id("otherwise")),
                    End, Grp(F.Id("cases"))),
                DescribeRole.Definition, AssessedProvenance.FromRepo(),
                "After the horizon the masks are the word with the code 0 on every axis. The public "
                + "words up to time T + 1 depend only on the first T masks."),
            Entry("feistel-cells-private-word", "privateWord",
                "The private word at time t",
                Seq(Forall, Sp, Mathcal, Grp(F.Id("A")), Comma, Sp, Forall, Sp, F.Id("d"), Comma, Sp, F.Id("T"),
                    Comma, Sp, F.Id("t"), Sp, InMacro, Sp, Naturals, Comma, Sp, Forall, Sp, Open, Open,
                    F.Id("a"), Comma, Sp, F.Id("s"), Close, Comma, Sp, F.Id("w"), Close, Sp, InMacro, Sp,
                    SampleSet, Comma, Sp, Private(F.Id("t")), Open, Open, F.Id("a"), Comma, Sp, F.Id("s"), Close,
                    Comma, Sp, F.Id("w"), Close, Sp, Eq, Sp, Operatorname, Grp(F.Id("words")), Open, F.Id("s"),
                    Underscore, Grp(F.Id("u")), Comma, Sp, Operatorname, Grp(F.Id("masks")), Open, F.Id("w"),
                    Close, Close, Open, F.Id("t"), Close),
                DescribeRole.Definition, AssessedProvenance.FromRepo(),
                "This is the random variable u_t."),
            Entry("feistel-cells-position", "position",
                "The public word at time t",
                Seq(Begin, Grp(F.Id("gathered")), Forall, Sp, Mathcal, Grp(F.Id("A")), Comma, Sp, Forall, Sp,
                    F.Id("d"), Comma, Sp, F.Id("T"), Comma, Sp, F.Id("t"), Sp, InMacro, Sp, Naturals, Comma, Sp,
                    Rules, Comma, Sp, Forall, Sp, Open, Open, F.Id("a"), Comma, Sp, F.Id("s"), Close, Comma, Sp,
                    F.Id("w"), Close, Sp, InMacro, Sp, SampleSet, Comma, RowBreak, Grp(), Sp,
                    Position(F.Id("t")), Open, Open, F.Id("a"), Comma, Sp, F.Id("s"), Close, Comma, Sp,
                    F.Id("w"), Close, Sp, Eq, Sp, Open, Operatorname, Grp(F.Id("snd")), Open, ResultPlay, Close,
                    Close, Underscore, Grp(F.Id("n")), End, Grp(F.Id("gathered"))),
                DescribeRole.Definition, AssessedProvenance.FromRepo(),
                "This is the random variable n_t. For every value a of the auxiliary randomness "
                + "sigma(a) is a rule that computes the next flux from the list of public words. With a "
                + "finite horizon this is the most general way to choose fluxes from the public past and "
                + "from randomness."),
            Entry("feistel-cells-flux", "flux",
                "The flux at time t",
                Seq(Begin, Grp(F.Id("gathered")), Forall, Sp, Mathcal, Grp(F.Id("A")), Comma, Sp, Forall, Sp,
                    F.Id("d"), Comma, Sp, F.Id("T"), Comma, Sp, F.Id("t"), Sp, InMacro, Sp, Naturals, Comma, Sp,
                    Rules, Comma, Sp, Forall, Sp, Open, Open, F.Id("a"), Comma, Sp, F.Id("s"), Close, Comma, Sp,
                    F.Id("w"), Close, Sp, InMacro, Sp, SampleSet, Comma, RowBreak, Grp(), Sp, Flux(F.Id("t")),
                    Open, Open, F.Id("a"), Comma, Sp, F.Id("s"), Close, Comma, Sp, F.Id("w"), Close, Sp, Eq, Sp,
                    SigmaLower, Open, F.Id("a"), Close, Open, Operatorname, Grp(F.Id("fst")), Open, ResultPlay,
                    Close, Close, End, Grp(F.Id("gathered"))),
                DescribeRole.Definition, AssessedProvenance.FromRepo(),
                "This is the random variable E_t."),
            Entry("feistel-cells-public-past", "publicPast",
                "What the observer knows before the tick t",
                Seq(Begin, Grp(F.Id("gathered")), Forall, Sp, Mathcal, Grp(F.Id("A")), Comma, Sp, Mathcal,
                    Grp(F.Id("G")), Comma, Sp, Forall, Sp, F.Id("d"), Comma, Sp, F.Id("T"), Comma, Sp, F.Id("t"),
                    Sp, InMacro, Sp, Naturals, Comma, Sp, Forall, Sp, F.Id("g"), Sp, Colon, Sp, Mathcal,
                    Grp(F.Id("A")), Sp, To, Sp, Mathcal, Grp(F.Id("G")), Comma, Sp, Rules, Comma, Sp, Forall, Sp,
                    Open, Open, F.Id("a"), Comma, Sp, F.Id("s"), Close, Comma, Sp, F.Id("w"), Close, Sp, InMacro,
                    Sp, SampleSet, Comma, RowBreak, Grp(), Sp, Past(F.Id("t")), Open, Open, F.Id("a"), Comma, Sp,
                    F.Id("s"), Close, Comma, Sp, F.Id("w"), Close, Sp, Eq, Sp, Open, Open, F.Id("g"), Open,
                    F.Id("a"), Close, Comma, Sp, F.Id("s"), Underscore, Grp(F.Id("p")), Close, Comma, Sp, Open,
                    F.Id("i"), Sp, InMacro, Sp, Operatorname, Grp(F.Id("Fin")), Open, F.Id("t"), Sp, Plus, Sp,
                    D(1), Close, Sp, Mapsto, Sp, Position(F.Id("i")), Open, Open, F.Id("a"), Comma, Sp,
                    F.Id("s"), Close, Comma, Sp, F.Id("w"), Close, Close, Comma, Sp, Open, F.Id("i"), Sp,
                    InMacro, Sp, Operatorname, Grp(F.Id("Fin")), Open, F.Id("t"), Sp, Plus, Sp, D(1), Close, Sp,
                    Mapsto, Sp, Flux(F.Id("i")), Open, Open, F.Id("a"), Comma, Sp, F.Id("s"), Close, Comma, Sp,
                    F.Id("w"), Close, Close, Close, End, Grp(F.Id("gathered"))),
                DescribeRole.Definition, AssessedProvenance.FromRepo(),
                "The observer knows a function g of the auxiliary randomness, the public words p, n_0, "
                + "..., n_t and the fluxes E_0, ..., E_t. If g is constant, the randomness stays hidden; "
                + "if g is the identity, it is known."),
            Entry("feistel-cells-mass", "mass",
                "The weight of a sample",
                Seq(Begin, Grp(F.Id("gathered")), Forall, Sp, Mathcal, Grp(F.Id("A")), Comma, Sp, Forall, Sp,
                    F.Id("d"), Comma, Sp, F.Id("T"), Sp, InMacro, Sp, Naturals, Comma, Sp, Forall, Sp, Mu, Sp,
                    Colon, Sp, Mathcal, Grp(F.Id("A")), Sp, Times, Sp, States, Sp, To, Sp, Reals, Comma, Sp,
                    Forall, Sp, Open, Open, F.Id("a"), Comma, Sp, F.Id("s"), Close, Comma, Sp, F.Id("w"), Close,
                    Sp, InMacro, Sp, SampleSet, Comma, RowBreak, Grp(), Sp, SampleWeight, Open, Open, F.Id("a"),
                    Comma, Sp, F.Id("s"), Close, Comma, Sp, F.Id("w"), Close, Sp, Eq, Sp, Frac, Grp(Mu, Open,
                    F.Id("a"), Comma, Sp, F.Id("s"), Close), Grp(Open, D(4), Caret, Grp(F.Id("d")), Close, Caret,
                    Grp(F.Id("T"))), End, Grp(F.Id("gathered"))),
                DescribeRole.Definition, AssessedProvenance.FromRepo(),
                "The auxiliary randomness and the initial state have an arbitrary joint weight mu. The "
                + "masks are independent of them, independent of each other and uniform on the 4^d words."),
            Entry("feistel-cells-masked-process", "masked_process",
                "The recursion of the masked run",
                Seq(Begin, Grp(F.Id("gathered")), Forall, Sp, Mathcal, Grp(F.Id("A")), Comma, Sp, Forall, Sp,
                    F.Id("d"), Comma, Sp, F.Id("T"), Sp, InMacro, Sp, Naturals, Comma, RowBreak, Grp(), Sp, Open,
                    Forall, Sp, SigmaLower, Sp, Colon, Sp, Strategy, Comma, Sp, Forall, Sp, F.Id("s"), Sp,
                    InMacro, Sp, States, Comma, Sp, Forall, Sp, F.Id("t"), Sp, InMacro, Sp, Naturals, Comma, Sp,
                    Operatorname, Grp(F.Id("maskedPlay")), Underscore, Grp(SigmaLower, Comma, D(0)), Open,
                    F.Id("s"), Close, Open, F.Id("t"), Close, Sp, Eq, Sp, Operatorname, Grp(F.Id("play")),
                    Underscore, Grp(Operatorname, Grp(F.Id("gates")), Comma, Operatorname, Grp(F.Id("turn")),
                    Comma, SigmaLower), Open, F.Id("s"), Close, Open, F.Id("t"), Close, Close, Sp, Land,
                    RowBreak, Grp(), Sp, Open, Rules, Comma, Sp, Forall, Sp, F.Id("t"), Sp, InMacro, Sp,
                    Naturals, Comma, Sp, Forall, Sp, Omega, Sp, InMacro, Sp, SampleSet, Comma, RowBreak, Grp(),
                    Sp, Position(Seq(F.Id("t"), Sp, Plus, Sp, D(2))), Open, Omega, Close, Sp, Eq, Sp,
                    Position(F.Id("t")), Open, Omega, Close, Sp, Plus, Sp, Gates(Seq(Private(Seq(F.Id("t"), Sp,
                    Plus, Sp, D(1))), Open, Omega, Close), Seq(Position(Seq(F.Id("t"), Sp, Plus, Sp, D(1))),
                    Open, Omega, Close)), Sp, Plus, Sp, Flux(Seq(F.Id("t"), Sp, Plus, Sp, D(1))), Open, Omega,
                    Close, Close, End, Grp(F.Id("gathered"))),
                DescribeRole.Theorem, AssessedProvenance.FromRepo(),
                "With zero masks the masked run is the run of the ring cell, for every strategy. In "
                + "general the public words satisfy n_(t+2) = n_t + F(n_(t+1), u_(t+1)) + E_(t+1), where "
                + "u_(t+1) is the masked private word. So the observer, who knows n_t, n_(t+1) and the "
                + "flux, learns from the next public word exactly the reading of u_(t+1)."),
            Entry("feistel-cells-private-history", "privateHistory",
                "The private history",
                Seq(Forall, Sp, Mathcal, Grp(F.Id("A")), Comma, Sp, Forall, Sp, F.Id("d"), Comma, Sp, F.Id("T"),
                    Sp, InMacro, Sp, Naturals, Comma, Sp, Forall, Sp, Omega, Sp, InMacro, Sp, SampleSet, Comma,
                    Sp, Forall, Sp, F.Id("i"), Sp, InMacro, Sp, Operatorname, Grp(F.Id("Fin")), Open, F.Id("T"),
                    Close, Comma, Sp, History, Open, Omega, Close, Open, F.Id("i"), Close, Sp, Eq, Sp,
                    Private(Seq(F.Id("i"), Sp, Plus, Sp, D(1))), Open, Omega, Close),
                DescribeRole.Definition, AssessedProvenance.FromRepo(),
                "The private words u_1, ..., u_T that are produced by the masks. The initial private "
                + "word u_0 is not included, because its law is arbitrary."),
            Entry("feistel-cells-public-step-law", "public_step_law",
                "The law of a public step",
                Seq(Begin, Grp(F.Id("gathered")), Forall, Sp, Mathcal, Grp(F.Id("A")), Comma, Sp, Mathcal,
                    Grp(F.Id("G")), Comma, Sp, OpenBracket, Operatorname, Grp(F.Id("Fintype")), Open, Mathcal,
                    Grp(F.Id("A")), Close, CloseBracket, Comma, Sp, Ring, Comma, Sp, Weights, Comma, RowBreak,
                    Grp(), Sp, Sum, Underscore, Grp(Omega, Sp, InMacro, Sp, SampleSet), Sp, SampleWeight, Open,
                    Omega, Close, Sp, Eq, Sp, Sum, Underscore, Grp(F.Id("x"), Sp, InMacro, Sp, Mathcal,
                    Grp(F.Id("A")), Sp, Times, Sp, States), Sp, Mu, Open, F.Id("x"), Close, Sp, Land, RowBreak,
                    Grp(), Sp, Open, Forall, Sp, F.Id("t"), Sp, InMacro, Sp, Naturals, Comma, Sp, D(1), Sp, Le,
                    Sp, F.Id("t"), Sp, Implies, Sp, F.Id("t"), Sp, Le, Sp, F.Id("T"), Sp, Implies, RowBreak,
                    Grp(), Sp, Open, Forall, Sp, F.Id("x"), Comma, Sp, Forall, Sp, F.Id("u"), Sp, InMacro, Sp,
                    Words, Comma, Sp, Law(Joint(Past(F.Id("t")), Private(F.Id("t")))), Open, F.Id("x"), Comma,
                    Sp, F.Id("u"), Close, Sp, Eq, Sp, Frac, Grp(Law(Past(F.Id("t"))), Open, F.Id("x"), Close),
                    Grp(D(4), Caret, Grp(F.Id("d"))), Close, Sp, Land, RowBreak, Grp(), Sp, Open, Forall, Sp,
                    Omega, Sp, InMacro, Sp, SampleSet, Comma, Sp, Law(Past(F.Id("t"))), Open, Past(F.Id("t")),
                    Open, Omega, Close, Close, Sp, Neq, Sp, D(0), Sp, Implies, RowBreak, Grp(), Sp, Open, Forall,
                    Sp, F.Id("v"), Sp, InMacro, Sp, Bits, Comma, Sp, Operatorname, Grp(F.Id("conditional")),
                    Open, Law(Joint(Past(F.Id("t")), Position(Seq(F.Id("t"), Sp, Plus, Sp, D(1))))), Close, Open,
                    Past(F.Id("t")), Open, Omega, Close, Close, Open, F.Id("v"), Close, Sp, Eq, RowBreak, Grp(),
                    Sp, Frac, Grp(Count(Seq(Position(F.Id("t")), Open, Omega, Close), Seq(F.Id("v"), Sp, Minus,
                    Sp, Open, Position(Seq(F.Id("t"), Sp, Minus, Sp, D(1))), Open, Omega, Close, Sp, Plus, Sp,
                    Flux(F.Id("t")), Open, Omega, Close, Close))), Grp(D(4), Caret, Grp(F.Id("d"))), Close, Sp,
                    Land, RowBreak, Grp(), Sp, Operatorname, Grp(F.Id("shannonEntropy")), Open, Operatorname,
                    Grp(F.Id("conditional")), Open, Law(Joint(Past(F.Id("t")), Position(Seq(F.Id("t"), Sp, Plus,
                    Sp, D(1))))), Close, Open, Past(F.Id("t")), Open, Omega, Close, Close, Close, Sp, Eq,
                    RowBreak, Grp(), Sp, StepBits(Seq(Position(F.Id("t")), Open, Omega, Close)), Sp, Log, Sp,
                    D(2), Close, Close, End, Grp(F.Id("gathered"))),
                DescribeRole.Theorem, AssessedProvenance.FromRepo(),
                "The weights of the samples add up to the total weight of mu. For every time t from 1 "
                + "to T the joint law of the public past and of u_t is the law of the public past times "
                + "the uniform law: the private word is uniform and independent of everything the "
                + "observer knows. Given a value of the public past that has nonzero weight, the next "
                + "public word is v with the conditional weight conditional(J)(x)(v), which is the joint "
                + "weight J(x, v) divided by the total weight of x. The theorem evaluates it as the "
                + "number of private words with the reading v - (n_(t-1) + E_t), divided by 4^d. "
                + "Therefore the next public word has d - b(n_t)(1 - H(1/4)) bits of conditional entropy.",
                "The word u_t is obtained from u_(t-1) by adding the mask of the tick t - 1 and "
                + "rotating. The public past up to n_t and E_t depends on the auxiliary randomness, the "
                + "initial state and the masks before that tick, but not on this mask. As the mask is "
                + "uniform and independent of them, u_t is uniform given the past. The rest is the "
                + "recursion of the masked run and the spectrum of the round function.",
                "The hypothesis that the flux depends only on the public past and on the auxiliary "
                + "randomness is essential. A flux that looks at the private word can cancel its reading."),
            Entry("feistel-cells-posterior", "posterior_privateWords",
                "The posterior law of the private words",
                Seq(Begin, Grp(F.Id("gathered")), Forall, Sp, Mathcal, Grp(F.Id("A")), Comma, Sp, Mathcal,
                    Grp(F.Id("G")), Comma, Sp, OpenBracket, Operatorname, Grp(F.Id("Fintype")), Open, Mathcal,
                    Grp(F.Id("A")), Close, CloseBracket, Comma, Sp, Ring, Comma, Sp, Weights, Comma, RowBreak,
                    Grp(), Sp, Open, Forall, Sp, F.Id("t"), Comma, Sp, F.Id("t"), Apos, Sp, InMacro, Sp,
                    Naturals, Comma, Sp, D(1), Sp, Le, Sp, F.Id("t"), Sp, Implies, Sp, F.Id("t"), Sp, Lt, Sp,
                    F.Id("t"), Apos, Sp, Implies, Sp, F.Id("t"), Apos, Sp, Le, Sp, F.Id("T"), Sp, Plus, Sp, D(1),
                    Sp, Implies, Sp, Forall, Sp, Omega, Sp, InMacro, Sp, SampleSet, Comma, RowBreak, Grp(), Sp,
                    Law(Past(Seq(F.Id("t"), Apos))), Open, Past(Seq(F.Id("t"), Apos)), Open, Omega, Close, Close,
                    Sp, Neq, Sp, D(0), Sp, Implies, Sp, Forall, Sp, F.Id("u"), Sp, InMacro, Sp, Words, Comma,
                    RowBreak, Grp(), Sp, Operatorname, Grp(F.Id("conditional")), Open,
                    Law(Joint(Past(Seq(F.Id("t"), Apos)), Private(F.Id("t")))), Close, Open, Past(Seq(F.Id("t"),
                    Apos)), Open, Omega, Close, Close, Open, F.Id("u"), Close, Sp, Eq, RowBreak, Grp(), Sp,
                    Posterior(F.Id("u"), Seq(Position(F.Id("t")), Open, Omega, Close), Seq(Private(F.Id("t")),
                    Open, Omega, Close)), Close, Sp, Land, RowBreak, Grp(), Sp, Open, Forall, Sp, Omega, Sp,
                    InMacro, Sp, SampleSet, Comma, Sp, Law(Past(Seq(F.Id("T"), Sp, Plus, Sp, D(1)))), Open,
                    Past(Seq(F.Id("T"), Sp, Plus, Sp, D(1))), Open, Omega, Close, Close, Sp, Neq, Sp, D(0), Sp,
                    Implies, Sp, Forall, Sp, F.Id("w"), Sp, Colon, Sp, Operatorname, Grp(F.Id("Fin")), Open,
                    F.Id("T"), Close, Sp, To, Sp, Words, Comma, RowBreak, Grp(), Sp, Operatorname,
                    Grp(F.Id("conditional")), Open, Law(Joint(Past(Seq(F.Id("T"), Sp, Plus, Sp, D(1))),
                    History)), Close, Open, Past(Seq(F.Id("T"), Sp, Plus, Sp, D(1))), Open, Omega, Close, Close,
                    Open, F.Id("w"), Close, Sp, Eq, RowBreak, Grp(), Sp, Prod, Underscore, Grp(F.Id("i"), Sp,
                    InMacro, Sp, Operatorname, Grp(F.Id("Fin")), Open, F.Id("T"), Close), Sp,
                    Posterior(Seq(F.Id("w"), Open, F.Id("i"), Close), Seq(Position(Seq(F.Id("i"), Sp, Plus, Sp,
                    D(1))), Open, Omega, Close), Seq(Private(Seq(F.Id("i"), Sp, Plus, Sp, D(1))), Open, Omega,
                    Close)), Close, End, Grp(F.Id("gathered"))),
                DescribeRole.Theorem, AssessedProvenance.FromRepo(),
                "The observer looks at the public record up to a later time t'. Given this record, the "
                + "private word u_t is uniform on the words whose reading at n_t is the observed one. The "
                + "answer does not depend on t': everything that will ever be known about u_t is known "
                + "one tick after it is used. Given the whole record up to time T + 1, the private words "
                + "u_1, ..., u_T are independent, and each is uniform on the words with its observed "
                + "reading.",
                "For a fixed public record the fluxes and the readings at the times 1, ..., T are "
                + "determined, and a sequence of private words is compatible with the record exactly if "
                + "each word has the right reading. All compatible sequences belong to the same number of "
                + "samples with the same weights, because masks and private words u_1, ..., u_T determine "
                + "each other for a given start."),
            Entry("feistel-cells-information", "information_privateWords",
                "The information about the private words",
                Seq(Begin, Grp(F.Id("gathered")), Forall, Sp, Mathcal, Grp(F.Id("A")), Comma, Sp, Mathcal,
                    Grp(F.Id("G")), Comma, Sp, OpenBracket, Operatorname, Grp(F.Id("Fintype")), Open, Mathcal,
                    Grp(F.Id("A")), Close, CloseBracket, Comma, Sp, OpenBracket, Operatorname,
                    Grp(F.Id("Fintype")), Open, Mathcal, Grp(F.Id("G")), Close, CloseBracket, Comma, Sp, Ring,
                    Comma, Sp, Weights, Comma, RowBreak, Grp(), Sp, Open, Forall, Sp, F.Id("t"), Sp, InMacro, Sp,
                    Naturals, Comma, Sp, D(1), Sp, Le, Sp, F.Id("t"), Sp, Implies, Sp, F.Id("t"), Sp, Le, Sp,
                    F.Id("T"), Sp, Implies, RowBreak, Grp(), Sp, Operatorname, Grp(F.Id("conditionalEntropy")),
                    Open, Law(Joint(Past(F.Id("t")), Position(Seq(F.Id("t"), Sp, Plus, Sp, D(1))))), Close, Sp,
                    Eq, Sp, MeanBits(F.Id("t")), Sp, Log, Sp, D(2), Close, Sp, Land, RowBreak, Grp(), Sp, Open,
                    Open, Forall, Sp, F.Id("x"), Comma, Sp, D(0), Sp, Le, Sp, Mu, Open, F.Id("x"), Close, Close,
                    Sp, Land, Sp, Sum, Underscore, Grp(F.Id("x"), Sp, InMacro, Sp, Mathcal, Grp(F.Id("A")), Sp,
                    Times, Sp, States), Sp, Mu, Open, F.Id("x"), Close, Sp, Eq, Sp, D(1), Sp, Implies, RowBreak,
                    Grp(), Sp, Open, Forall, Sp, F.Id("t"), Comma, Sp, F.Id("t"), Apos, Sp, InMacro, Sp,
                    Naturals, Comma, Sp, D(1), Sp, Le, Sp, F.Id("t"), Sp, Implies, Sp, F.Id("t"), Sp, Lt, Sp,
                    F.Id("t"), Apos, Sp, Implies, Sp, F.Id("t"), Apos, Sp, Le, Sp, F.Id("T"), Sp, Plus, Sp, D(1),
                    Sp, Implies, RowBreak, Grp(), Sp, Operatorname, Grp(F.Id("mutualInformation")), Open,
                    Law(Joint(Past(Seq(F.Id("t"), Apos)), Private(F.Id("t")))), Close, Sp, Eq, Sp,
                    MeanBits(F.Id("t")), Sp, Log, Sp, D(2), Close, Sp, Land, RowBreak, Grp(), Sp, Operatorname,
                    Grp(F.Id("mutualInformation")), Open, Law(Joint(Past(Seq(F.Id("T"), Sp, Plus, Sp, D(1))),
                    History)), Close, Sp, Eq, Sp, Sum, Underscore, Grp(F.Id("t"), Sp, Eq, Sp, D(1)), Caret,
                    Grp(F.Id("T")), Sp, MeanBits(F.Id("t")), Sp, Log, Sp, D(2), Close, End,
                    Grp(F.Id("gathered"))),
                DescribeRole.Theorem, AssessedProvenance.FromRepo(),
                "The entropy of the public step made at time t, conditional on the public past, is the "
                + "mean of d - b(n_t)(1 - H(1/4)) bits. For a probability weight mu this is also the "
                + "mutual information between the public record up to any later time and the private word "
                + "u_t, and the mutual information between the whole record and the private history u_1, "
                + "..., u_T is the sum of these means. Entropies and informations are computed with "
                + "natural logarithms, hence the factor log 2.",
                "The first clause averages the entropy of the conditional law over the public past. For "
                + "the mutual information one compares the posterior law of the previous theorem with the "
                + "uniform prior: the logarithm of the ratio is 2 d log 2 minus the logarithm of the "
                + "multiplicity of the observed reading, and its mean is computed by the entropy of a "
                + "reading. For the history the posterior and the prior are products, so the logarithms "
                + "add."))));
}
