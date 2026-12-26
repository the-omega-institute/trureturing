using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ObserverMemory.FeistelCells;

internal sealed class InformationRateDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/ObserverMemory/FeistelCells/InformationRate.";

    private static Formula Naturals { get; } = Seq(Mathbb, Grp(F.Id("N")));

    private static Formula Reals { get; } = Seq(Mathbb, Grp(F.Id("R")));

    private static Formula Bits { get; } = Seq(Operatorname, Grp(F.Id("Bits")), Open, F.Id("d"), Close);

    private static Formula States { get; } = Seq(Operatorname, Grp(F.Id("State")), Open, F.Id("d"), Close);

    private static Formula Strategy { get; } =
        Seq(Operatorname, Grp(F.Id("List")), Open, Bits, Close, Sp, To, Sp, Bits);

    private static Formula Ring { get; } =
        Seq(Forall, Sp, F.Id("d"), Comma, Sp, F.Id("T"), Sp, InMacro, Sp, Naturals, Comma, Sp, OpenBracket,
            Operatorname, Grp(F.Id("NeZero")), Open, F.Id("d"), Close, CloseBracket);

    private static Formula SumOverSamples { get; } =
        Seq(Sum, Underscore, Grp(Omega, Sp, InMacro, Sp, Operatorname, Grp(F.Id("Sample")), Open, Mathcal,
            Grp(F.Id("A")), Comma, Sp, F.Id("d"), Comma, Sp, F.Id("T"), Close));

    private static Formula SampleWeight { get; } =
        Seq(Operatorname, Grp(F.Id("mass")), Underscore, Grp(Mu, Comma, F.Id("T")));

    private static Formula Position(Formula t) =>
        Seq(Operatorname, Grp(F.Id("position")), Underscore, Grp(SigmaLower, Comma, t));

    private static Formula StepBits(Formula n) => Seq(Operatorname, Grp(F.Id("stepBits")), Open, n, Close);

    private static Formula MeanBits(Formula t) =>
        Seq(SumOverSamples, Sp, SampleWeight, Open, Omega, Close, Sp, StepBits(Seq(Position(t), Open, Omega,
            Close)));

    private static Formula PastWords { get; } =
        Seq(Open, Operatorname, Grp(F.Id("Fin")), Open, F.Id("t"), Sp, Plus, Sp, D(1), Close, Sp, To, Sp, Bits,
            Close);

    private static Formula FullPast { get; } =
        Seq(Operatorname, Grp(F.Id("publicPast")), Underscore, Grp(Operatorname, Grp(F.Id("id")), Comma,
            SigmaLower, Comma, F.Id("t")));

    private static Formula Past(Formula t) =>
        Seq(Operatorname, Grp(F.Id("publicPast")), Underscore, Grp(F.Id("g"), Comma, SigmaLower, Comma, t));

    private static Formula Private(Formula t) =>
        Seq(Operatorname, Grp(F.Id("privateWord")), Underscore, Grp(t));

    private static Formula History { get; } = Seq(Operatorname, Grp(F.Id("privateHistory")));

    private static Formula Information(Formula x, Formula y) =>
        Seq(Operatorname, Grp(F.Id("mutualInformation")), Open, Operatorname, Grp(F.Id("pushforward")), Open,
            Omega, Sp, Mapsto, Sp, Open, x, Open, Omega, Close, Comma, Sp, y, Open, Omega, Close, Close, Comma,
            Sp, SampleWeight, Close, Close);

    private static Formula HistoryInformation { get; } =
        Information(Past(Seq(F.Id("T"), Sp, Plus, Sp, D(1))), History);

    private static Formula Quarter { get; } = Seq(Operatorname, Grp(F.Id("quarterEntropy")));

    private static Formula Rate { get; } =
        Seq(Frac, Grp(F.Id("d"), Sp, Open, D(3), Sp, Plus, Sp, Quarter, Close), Grp(D(4)));

    private static DocumentBlock.Describe Entry(string id, string name, string title, Formula statement,
        DescribeRole role, AssessedProvenance provenance, params string[] narrative) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.FromAuthor(Disp(statement)), provenance,
            Blocks([.. narrative.Select(text => Paragraph(Text(text)))]), role);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "On a ring with at least two axes the public step made at time 2 or later carries d(3 + H(1/4))/4 bits "
        + "on average, exactly and for every flux rule, with or without feedback. Hence the public record shows "
        + "exactly this number of bits of every private word from u_2 on, and the information per tick over T "
        + "ticks differs from it by at most d(1 - H(1/4))/(4T).",
        H("The information per tick"),
        Blocks(
            Entry("feistel-cells-mean-step-bits", "mean_stepBits",
                "The mean information of a public step",
                Seq(Begin, Grp(F.Id("gathered")), Forall, Sp, Mathcal, Grp(F.Id("A")), Comma, Sp, OpenBracket,
                    Operatorname, Grp(F.Id("Fintype")), Open, Mathcal, Grp(F.Id("A")), Close, CloseBracket,
                    Comma, Sp, Ring, Comma, Sp, D(2), Sp, Le, Sp, F.Id("d"), Sp, Implies, Sp, Forall, Sp, Mu,
                    Sp, Colon, Sp, Mathcal, Grp(F.Id("A")), Sp, Times, Sp, States, Sp, To, Sp, Reals, Comma, Sp,
                    Forall, Sp, SigmaLower, Sp, Colon, Sp, Mathcal, Grp(F.Id("A")), Sp, To, Sp, Strategy, Comma,
                    RowBreak, Grp(), Sp, Open, Forall, Sp, F.Id("t"), Sp, InMacro, Sp, Naturals, Comma, Sp,
                    D(2), Sp, Le, Sp, F.Id("t"), Sp, Implies, Sp, F.Id("t"), Sp, Le, Sp, F.Id("T"), Sp, Plus,
                    Sp, D(1), Sp, Implies, RowBreak, Grp(), Sp, MeanBits(F.Id("t")), Sp, Eq, Sp, Open, Sum,
                    Underscore, Grp(F.Id("x"), Sp, InMacro, Sp, Mathcal, Grp(F.Id("A")), Sp, Times, Sp, States),
                    Sp, Mu, Open, F.Id("x"), Close, Close, Sp, Rate, Close, Sp, Land, RowBreak, Grp(), Sp, Open,
                    Forall, Sp, F.Id("t"), Sp, InMacro, Sp, Naturals, Comma, Sp, D(1), Sp, Le, Sp, F.Id("t"),
                    Sp, Implies, Sp, F.Id("t"), Sp, Le, Sp, F.Id("T"), Sp, Implies, RowBreak, Grp(), Sp, Forall,
                    Sp, Varphi, Sp, Colon, Sp, Open, Mathcal, Grp(F.Id("A")), Sp, Times, Sp, Bits, Close, Sp,
                    Times, Sp, PastWords, Sp, Times, Sp, PastWords, Sp, To, Sp, Reals, Comma, RowBreak, Grp(),
                    Sp, SumOverSamples, Sp, SampleWeight, Open, Omega, Close, Sp, Varphi, Open, FullPast, Open,
                    Omega, Close, Close, Sp,
                    StepBits(Seq(Position(Seq(F.Id("t"), Sp, Plus, Sp, D(1))), Open, Omega, Close)), Sp, Eq,
                    RowBreak, Grp(), Sp, Open, SumOverSamples, Sp, SampleWeight, Open, Omega, Close, Sp, Varphi,
                    Open, FullPast, Open, Omega, Close, Close, Close, Sp, Rate, Close, End,
                    Grp(F.Id("gathered"))),
                DescribeRole.Theorem, AssessedProvenance.FromRepo(),
                "The flux at time t may be any function of the public words up to time t and of auxiliary "
                + "randomness. The masks are uniform and independent of each other, of the initial state and of "
                + "the auxiliary randomness, whose joint weight mu is arbitrary. For the times t = 2, ..., T + 1 "
                + "the mean of d - b(n_t)(1 - H(1/4)) is exactly d(3 + H(1/4))/4 times the total weight of mu. "
                + "The second clause says that this holds conditionally on the public past: multiplying by any "
                + "function phi of the public past up to time t and of the auxiliary randomness changes the mean "
                + "at time t + 1 only by the mean of phi. The words n_0 and n_1 are not covered, because no mask "
                + "has acted on them and their law is given by mu.",
                "Fix the public past up to time t. Then n_(t+1) = c + F(n_t, u_t) with the known word c = "
                + "n_(t-1) + E_t, and u_t is uniform. The bit of n_(t+1) on the axis k is 1 with probability 1/2 "
                + "+ e_k, where e_k is 1/4 or -1/4 if n_t(k + 1) = 1 and n_t(k + 2) = 0, and e_k = 0 otherwise. "
                + "If e_k is not zero, then n_t(k + 2) = 0 and therefore e_(k+1) = 0. The axes k and k + 1 are "
                + "different for d >= 2, so their codes are independent, and the axis k starts a block 10 with "
                + "probability (1/2 + e_k)(1/2 - e_(k+1)) = 1/4 + (e_k - e_(k+1))/2. The sum over the ring "
                + "telescopes to d/4. So the mean of b(n_(t+1)) is d/4 for every value of the public past, and "
                + "the flux, which only changes c, has no influence on it.",
                "The hypothesis d >= 2 is needed. A ring with one axis has no block 10, so every step carries "
                + "one bit there, and (3 + H(1/4))/4 is smaller than 1."),
            Entry("feistel-cells-information-per-tick", "information_per_tick",
                "The information per tick about the private words",
                Seq(Begin, Grp(F.Id("gathered")), Forall, Sp, Mathcal, Grp(F.Id("A")), Comma, Sp, Mathcal,
                    Grp(F.Id("G")), Comma, Sp, OpenBracket, Operatorname, Grp(F.Id("Fintype")), Open, Mathcal,
                    Grp(F.Id("A")), Close, CloseBracket, Comma, Sp, OpenBracket, Operatorname,
                    Grp(F.Id("Fintype")), Open, Mathcal, Grp(F.Id("G")), Close, CloseBracket, Comma, Sp, Ring,
                    Comma, Sp, D(2), Sp, Le, Sp, F.Id("d"), Sp, Implies, Sp, Forall, Sp, Mu, Sp, Colon, Sp,
                    Mathcal, Grp(F.Id("A")), Sp, Times, Sp, States, Sp, To, Sp, Reals, Comma, RowBreak, Grp(),
                    Sp, Open, Forall, Sp, F.Id("x"), Comma, Sp, D(0), Sp, Le, Sp, Mu, Open, F.Id("x"), Close,
                    Close, Sp, Land, Sp, Sum, Underscore,
                    Grp(F.Id("x"), Sp, InMacro, Sp, Mathcal, Grp(F.Id("A")), Sp, Times, Sp, States), Sp, Mu,
                    Open, F.Id("x"), Close, Sp, Eq, Sp, D(1), Sp, Implies, RowBreak, Grp(), Sp, Forall, Sp,
                    F.Id("g"), Sp, Colon, Sp, Mathcal, Grp(F.Id("A")), Sp, To, Sp, Mathcal, Grp(F.Id("G")),
                    Comma, Sp, Forall, Sp, SigmaLower, Sp, Colon, Sp, Mathcal, Grp(F.Id("A")), Sp, To, Sp,
                    Strategy, Comma, RowBreak, Grp(), Sp, Open, Forall, Sp, F.Id("t"), Comma, Sp, F.Id("t"),
                    Apos, Sp, InMacro, Sp, Naturals, Comma, Sp, D(2), Sp, Le, Sp, F.Id("t"), Sp, Implies, Sp,
                    F.Id("t"), Sp, Lt, Sp, F.Id("t"), Apos, Sp, Implies, Sp, F.Id("t"), Apos, Sp, Le, Sp,
                    F.Id("T"), Sp, Plus, Sp, D(1), Sp, Implies, RowBreak, Grp(), Sp,
                    Information(Past(Seq(F.Id("t"), Apos)), Private(F.Id("t"))), Sp, Eq, Sp, Rate, Sp, Log, Sp,
                    D(2), Close, Sp, Land, RowBreak, Grp(), Sp, Open, D(1), Sp, Le, Sp, F.Id("T"), Sp, Implies,
                    RowBreak, Grp(), Sp, HistoryInformation, Sp, Eq, Sp, Open, Open, MeanBits(D(1)), Close, Sp,
                    Plus, Sp, Open, F.Id("T"), Sp, Minus, Sp, D(1), Close, Sp, Rate, Close, Sp, Log, Sp, D(2),
                    Sp, Land, RowBreak, Grp(), Sp, Lvert, Sp, Frac, Grp(HistoryInformation),
                    Grp(F.Id("T"), Sp, Log, Sp, D(2)), Sp, Minus, Sp, Rate, Sp, Rvert, Sp, Le, Sp, Frac,
                    Grp(F.Id("d"), Sp, Open, D(1), Sp, Minus, Sp, Quarter, Close), Grp(D(4), Sp, F.Id("T")),
                    Close, End, Grp(F.Id("gathered"))),
                DescribeRole.Theorem, AssessedProvenance.FromRepo(),
                "Let mu be a probability weight and let g be the part of the auxiliary randomness that the "
                + "observer sees. For 2 <= t < t' <= T + 1 the public record up to time t' has exactly d(3 + "
                + "H(1/4))/4 bits of mutual information with the private word u_t. For T >= 1 the record up to "
                + "time T + 1 has the mean of d - b(n_1)(1 - H(1/4)) plus T - 1 times d(3 + H(1/4))/4 bits of "
                + "mutual information with the private history u_1, ..., u_T. Divided by T, this differs from d(3 "
                + "+ H(1/4))/4 by at most d(1 - H(1/4))/(4T). The bound involves neither the flux rule nor mu nor "
                + "g. So the information per tick tends to d(3 + H(1/4))/4 bits as T grows, uniformly in all "
                + "these data, which may also change with T. Mutual informations are computed with natural "
                + "logarithms, hence the factor log 2.",
                "By the theorem on the information about the private words, u_t contributes the mean of d - "
                + "b(n_t)(1 - H(1/4)), and the previous theorem evaluates this mean for t >= 2. For t = 1 one "
                + "uses that the blocks 10 of n_1 are disjoint pairs of adjacent axes. So b(n_1) lies between 0 "
                + "and d/2, and its mean differs from d/4 by at most d/4. The bound is attained when the initial "
                + "data give n_1 = 0 with probability 1.",
                "A private word has 2 d bits. For three axes the record shows 3(3 + H(1/4))/4 = 15/4 - (9/16) "
                + "log_2 3 of the six bits of every private word from u_2 on, which is about 2.858459 bits. A "
                + "flux with feedback can neither raise nor lower this number."))));
}
