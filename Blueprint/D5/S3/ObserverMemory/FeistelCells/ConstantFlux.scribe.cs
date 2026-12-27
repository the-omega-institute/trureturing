using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ObserverMemory.FeistelCells;

internal sealed class ConstantFluxDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/ObserverMemory/FeistelCells/ConstantFlux.";

    private static Formula Axes { get; } = Seq(Mathbb, Grp(F.Id("Z")), Slash, F.Id("d"));

    private static Formula Mod3 { get; } = Seq(Mathbb, Grp(F.Id("Z")), Slash, D(3));

    private static Formula Naturals { get; } = Seq(Mathbb, Grp(F.Id("N")));

    private static Formula Bits { get; } = Seq(Operatorname, Grp(F.Id("Bits")), Open, F.Id("d"), Close);

    private static Formula States { get; } = Seq(Operatorname, Grp(F.Id("State")), Open, F.Id("d"), Close);

    private static Formula Tick { get; } = Seq(Operatorname, Grp(F.Id("ringTick")), Underscore, Grp(F.Id("E")));

    private static Formula Output { get; } = Seq(Operatorname, Grp(F.Id("output")));

    private static Formula Residue(Formula t) => Seq(OpenBracket, t, CloseBracket, Underscore, Grp(D(3)));

    private static Formula Wave(Formula a, Formula t) =>
        Seq(Operatorname, Grp(F.Id("wave")), Underscore, Grp(a), Open, OpenBracket, t, CloseBracket, Underscore,
            Grp(D(3)), Close);

    private static Formula Cyc(Formula a) => Seq(Operatorname, Grp(F.Id("cyc")), Open, a, Close);

    private static Formula OrbitN(Formula s, Formula t, Formula k) =>
        Seq(Open, Operatorname, Grp(F.Id("ringTick")), Underscore, Grp(F.Id("E")), Caret, Grp(t), Open, s, Close,
            Close, Underscore, Grp(F.Id("n")), Open, k, Close);

    private static Formula Setting { get; } =
        Seq(Forall, Sp, F.Id("d"), Sp, InMacro, Sp, Naturals, Comma, Sp, Forall, Sp, F.Id("E"), Sp, InMacro, Sp,
            Bits);

    private static Formula Letter { get; } =
        Seq(Open, F.Id("x"), Sp, InMacro, Sp, Operatorname, Grp(F.Id("Unit")), Sp, Mapsto, Sp, Tick, Close);

    private static Formula Record(Formula s) =>
        Seq(Operatorname, Grp(F.Id("controlledBehavior")), Open, Letter, Comma, Sp, Output, Close, Open, s,
            Close);

    private static Formula Same(Formula s, Formula t) =>
        Seq(Operatorname, Grp(F.Id("SameRecord")), Underscore, Grp(F.Id("E")), Open, s, Comma, Sp, t, Close);

    private static Formula Ambiguous(Formula s, Formula k, Formula a) =>
        Seq(Operatorname, Grp(F.Id("AmbiguousAt")), Underscore, Grp(F.Id("E")), Open, s, Comma, Sp, k, Comma, Sp,
            a, Close);

    private static Formula Axis(Formula s) =>
        Seq(Operatorname, Grp(F.Id("ambiguousAxes")), Underscore, Grp(F.Id("E")), Open, s, Close);

    private static Formula Class(Formula s) =>
        Seq(OpenBrace, F.Id("s"), Apos, Sp, InMacro, Sp, States, Sp, Mid, Sp, Same(s, Seq(F.Id("s"), Apos)),
            CloseBrace);

    private static Formula NextWave { get; } =
        Seq(Open, Forall, Sp, F.Id("t"), Sp, InMacro, Sp, Naturals, Comma, Sp, OrbitN(F.Id("s"), F.Id("t"),
            Seq(F.Id("k"), Sp, Plus, Sp, D(1))), Sp, Eq, Sp, Wave(F.Id("a"), F.Id("t")), Close);

    private static Formula SecondZero { get; } =
        Seq(Open, Forall, Sp, F.Id("t"), Sp, InMacro, Sp, Naturals, Comma, Sp, Residue(F.Id("t")), Sp, Eq, Sp,
            F.Id("a"), Sp, Minus, Sp, D(1), Sp, Implies, Sp, OrbitN(F.Id("s"), F.Id("t"), Seq(F.Id("k"), Sp,
            Plus, Sp, D(2))), Sp, Eq, Sp, D(0), Close);

    private static DocumentBlock.Describe Entry(string id, string name, string title, Formula statement,
        DescribeRole role, AssessedProvenance provenance, params string[] narrative) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.FromAuthor(Disp(statement)), provenance,
            Blocks([.. narrative.Select(text => Paragraph(Text(text)))]), role);

    private static LibraryNoteRef Moore { get; } =
        LibraryNoteRef.Create("D5/L/ProcessReconstruction/moore1956gedanken");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Under a constant flux the ring cell runs without any choice, and different private words can "
        + "stay hidden for ever. This happens only by exchanging the code 2 with one cyclic code on "
        + "ambiguous axes. Ambiguity of an axis can be read off the public orbit, no two adjacent axes "
        + "are ambiguous, and the states with a given record are indexed by the subsets of the ambiguous "
        + "axes.",
        H("Constant flux: which states have the same public record"),
        Blocks(
            Entry("feistel-cells-same-record", "SameRecord",
                "States with the same record",
                Seq(Setting, Comma, Sp, Forall, Sp, F.Id("s"), Comma, Sp, F.Id("s"), Apos, Sp, InMacro, Sp,
                    States, Comma, Sp, Same(F.Id("s"), Seq(F.Id("s"), Apos)), Sp, Iff, Sp, Record(F.Id("s")), Sp,
                    Eq, Sp, Record(Seq(F.Id("s"), Apos))),
                DescribeRole.Definition, AssessedProvenance.FromRepo(),
                "Under a constant flux E the cell is a machine with a single input letter, so an input "
                + "word is only a number of ticks. Two states have the same record when their public "
                + "words agree after every number of ticks."),
            Entry("feistel-cells-ambiguous-at", "AmbiguousAt",
                "An ambiguous axis",
                Seq(Begin, Grp(F.Id("gathered")), Setting, Comma, Sp, Forall, Sp, F.Id("s"), Sp, InMacro, Sp,
                    States, Comma, Sp, Forall, Sp, F.Id("k"), Sp, InMacro, Sp, Axes, Comma, Sp, Forall, Sp,
                    F.Id("a"), Sp, InMacro, Sp, Mod3, Comma, RowBreak, Grp(), Sp, Ambiguous(F.Id("s"), F.Id("k"),
                    F.Id("a")), Sp, Iff, Sp, NextWave, Sp, Land, RowBreak, Grp(), Sp, SecondZero, Sp, Land,
                    RowBreak, Grp(), Sp, Open, F.Id("s"), Underscore, Grp(F.Id("u")), Open, F.Id("k"), Close, Sp,
                    Eq, Sp, D(2), Sp, Lor, Sp, F.Id("s"), Underscore, Grp(F.Id("u")), Open, F.Id("k"), Close, Sp,
                    Eq, Sp, Cyc(F.Id("a")), Close, End, Grp(F.Id("gathered"))),
                DescribeRole.Definition, AssessedProvenance.FromRepo(),
                "The axis k of the state s is ambiguous with phase a when three conditions hold along "
                + "the orbit of s: the public bit of the axis k + 1 is the sequence wave_a, the public "
                + "bit of the axis k + 2 is 0 at all times congruent to a - 1 modulo three, and the code "
                + "on the axis k is 2 or cyc(a). Under the first two conditions the codes 2 and cyc(a) "
                + "give the same readings for ever."),
            Entry("feistel-cells-ambiguous-axes", "ambiguousAxes",
                "The set of ambiguous axes",
                Seq(Setting, Comma, Sp, Forall, Sp, F.Id("s"), Sp, InMacro, Sp, States, Comma, Sp,
                    Axis(F.Id("s")), Sp, Eq, Sp, OpenBrace, F.Id("k"), Sp, InMacro, Sp, Axes, Sp, Mid, Sp,
                    Exists, Sp, F.Id("a"), Sp, InMacro, Sp, Mod3, Comma, Sp, Ambiguous(F.Id("s"), F.Id("k"),
                    F.Id("a")), CloseBrace),
                DescribeRole.Definition, AssessedProvenance.FromRepo(),
                "The phase of an ambiguous axis is unique, because it is the residue at which the next "
                + "axis shows a zero."),
            Entry("feistel-cells-same-record-iff", "sameRecord_iff",
                "Equal records mean exchanged codes",
                Seq(Begin, Grp(F.Id("gathered")), Setting, Comma, Sp, Forall, Sp, F.Id("s"), Comma, Sp,
                    F.Id("s"), Apos, Sp, InMacro, Sp, States, Comma, Sp, Same(F.Id("s"), Seq(F.Id("s"), Apos)),
                    Sp, Iff, Sp, Output, Open, F.Id("s"), Close, Sp, Eq, Sp, Output, Open, F.Id("s"), Apos,
                    Close, Sp, Land, RowBreak, Grp(), Sp, Open, Forall, Sp, F.Id("k"), Sp, InMacro, Sp, Axes,
                    Comma, Sp, F.Id("s"), Apos, Underscore, Grp(F.Id("u")), Open, F.Id("k"), Close, Sp, Eq, Sp,
                    F.Id("s"), Underscore, Grp(F.Id("u")), Open, F.Id("k"), Close, Sp, Lor, Sp, Exists, Sp,
                    F.Id("a"), Sp, InMacro, Sp, Mod3, Comma, Sp, Ambiguous(F.Id("s"), F.Id("k"), F.Id("a")), Sp,
                    Land, RowBreak, Grp(), Sp, Open, Open, F.Id("s"), Underscore, Grp(F.Id("u")), Open,
                    F.Id("k"), Close, Sp, Eq, Sp, D(2), Sp, Land, Sp, F.Id("s"), Apos, Underscore,
                    Grp(F.Id("u")), Open, F.Id("k"), Close, Sp, Eq, Sp, Cyc(F.Id("a")), Close, Sp, Lor, Sp, Open,
                    F.Id("s"), Underscore, Grp(F.Id("u")), Open, F.Id("k"), Close, Sp, Eq, Sp, Cyc(F.Id("a")),
                    Sp, Land, Sp, F.Id("s"), Apos, Underscore, Grp(F.Id("u")), Open, F.Id("k"), Close, Sp, Eq,
                    Sp, D(2), Close, Close, Close, End, Grp(F.Id("gathered"))),
                DescribeRole.Theorem, AssessedProvenance.FromRepo(Moore),
                "Two states have the same public record under the flux E exactly if their public words "
                + "agree at the start and on every axis the codes are equal, or the axis is ambiguous for "
                + "the first state and the codes are 2 and the cyclic code of its phase, in either order.",
                "Equal records mean equal readings at all times along the same public orbit, axis by "
                + "axis. The theorem on two codes with the same readings, applied to all natural times, "
                + "gives the description. Conversely such an exchange does not change any reading, so by "
                + "induction on time it does not change the public orbit."),
            Entry("feistel-cells-phase", "phase",
                "The phase read from two public words",
                Seq(Setting, Comma, Sp, Forall, Sp, F.Id("s"), Sp, InMacro, Sp, States, Comma, Sp, Forall, Sp,
                    F.Id("k"), Sp, InMacro, Sp, Axes, Comma, Sp, Operatorname, Grp(F.Id("phase")), Underscore,
                    Grp(F.Id("E")), Open, F.Id("s"), Comma, Sp, F.Id("k"), Close, Sp, Eq, Sp, Begin,
                    Grp(F.Id("cases")), D(0), Sp, Amp, Sp, F.Id("s"), Underscore, Grp(F.Id("n")), Open,
                    F.Id("k"), Sp, Plus, Sp, D(1), Close, Sp, Eq, Sp, D(0), Comma, RowBreak, Grp(), Sp, D(1), Sp,
                    Amp, Sp, F.Id("s"), Underscore, Grp(F.Id("n")), Open, F.Id("k"), Sp, Plus, Sp, D(1), Close,
                    Sp, Neq, Sp, D(0), Sp, Land, Sp, Open, Tick, Open, F.Id("s"), Close, Close, Underscore,
                    Grp(F.Id("n")), Open, F.Id("k"), Sp, Plus, Sp, D(1), Close, Sp, Eq, Sp, D(0), Comma,
                    RowBreak, Grp(), Sp, D(2), Sp, Amp, Sp, F.Text, Grp(F.Id("otherwise")), End,
                    Grp(F.Id("cases"))),
                DescribeRole.Definition, AssessedProvenance.FromRepo(),
                "On an ambiguous axis the next axis is zero at exactly one residue of time modulo "
                + "three. This function finds it from the public bits at the times 0 and 1. For other "
                + "axes the value has no meaning."),
            Entry("feistel-cells-exchange", "exchange",
                "Exchanging the codes on a set of axes",
                Seq(Begin, Grp(F.Id("gathered")), Setting, Comma, Sp, Forall, Sp, F.Id("s"), Sp, InMacro, Sp,
                    States, Comma, Sp, Forall, Sp, F.Id("B"), Sp, Subseteq, Sp, Axes, Comma, RowBreak, Grp(), Sp,
                    Operatorname, Grp(F.Id("exchange")), Underscore, Grp(F.Id("E")), Open, F.Id("s"), Comma, Sp,
                    F.Id("B"), Close, Sp, Eq, Sp, Open, F.Id("s"), Underscore, Grp(F.Id("p")), Comma, Sp,
                    F.Id("s"), Underscore, Grp(F.Id("n")), Comma, Sp, F.Id("k"), Sp, Mapsto, Sp, Begin,
                    Grp(F.Id("cases")), Sp, Cyc(Seq(Operatorname, Grp(F.Id("phase")), Underscore, Grp(F.Id("E")),
                    Open, F.Id("s"), Comma, Sp, F.Id("k"), Close)), Sp, Amp, Sp, F.Id("k"), Sp, InMacro, Sp,
                    F.Id("B"), Sp, Land, Sp, F.Id("s"), Underscore, Grp(F.Id("u")), Open, F.Id("k"), Close, Sp,
                    Eq, Sp, D(2), Comma, RowBreak, Grp(), Sp, D(2), Sp, Amp, Sp, F.Id("k"), Sp, InMacro, Sp,
                    F.Id("B"), Sp, Land, Sp, F.Id("s"), Underscore, Grp(F.Id("u")), Open, F.Id("k"), Close, Sp,
                    Neq, Sp, D(2), Comma, RowBreak, Grp(), Sp, F.Id("s"), Underscore, Grp(F.Id("u")), Open,
                    F.Id("k"), Close, Sp, Amp, Sp, Neg, Sp, Open, F.Id("k"), Sp, InMacro, Sp, F.Id("B"), Close,
                    End, Grp(F.Id("cases")), Close, End, Grp(F.Id("gathered"))),
                DescribeRole.Definition, AssessedProvenance.FromRepo(),
                "The public words are kept. On the axes of B the code 2 is replaced by the cyclic code "
                + "of the phase and every other code is replaced by 2. On the other axes nothing changes."),
            Entry("feistel-cells-class-size", "ncard_sameRecord",
                "The number of states with a given record",
                Seq(Begin, Grp(F.Id("gathered")), Forall, Sp, F.Id("d"), Sp, InMacro, Sp, Naturals, Comma, Sp,
                    OpenBracket, Operatorname, Grp(F.Id("NeZero")), Open, F.Id("d"), Close, CloseBracket, Comma,
                    Sp, Forall, Sp, F.Id("E"), Sp, InMacro, Sp, Bits, Comma, Sp, Forall, Sp, F.Id("s"), Sp,
                    InMacro, Sp, States, Comma, RowBreak, Grp(), Sp, Lvert, Sp, Class(F.Id("s")), Sp, Rvert, Sp,
                    Eq, Sp, D(2), Caret, Grp(Lvert, Sp, Axis(F.Id("s")), Sp, Rvert), End,
                    Grp(F.Id("gathered"))),
                DescribeRole.Theorem, AssessedProvenance.FromRepo(Moore),
                "For a ring with at least one axis the number of states with the record of s is a power "
                + "of two, and the exponent is the number of ambiguous axes of s. The observer of a "
                + "constant flux therefore misses exactly one bit for each ambiguous axis. The count "
                + "follows from the bijection of the theorem on the classes below."),
            Entry("feistel-cells-ambiguous-public", "ambiguousAt_iff",
                "Ambiguity can be read off the public orbit",
                Seq(Begin, Grp(F.Id("gathered")), Setting, Comma, Sp, Forall, Sp, F.Id("s"), Sp, InMacro, Sp,
                    States, Comma, Sp, Forall, Sp, F.Id("k"), Sp, InMacro, Sp, Axes, Comma, Sp, Forall, Sp,
                    F.Id("a"), Sp, InMacro, Sp, Mod3, Comma, RowBreak, Grp(), Sp, Ambiguous(F.Id("s"), F.Id("k"),
                    F.Id("a")), Sp, Iff, Sp, NextWave, Sp, Land, RowBreak, Grp(), Sp, SecondZero, Sp, Land,
                    RowBreak, Grp(), Sp, Open, Forall, Sp, F.Id("t"), Sp, InMacro, Sp, Naturals, Comma, Sp,
                    OrbitN(F.Id("s"), Seq(F.Id("t"), Sp, Plus, Sp, D(1)), F.Id("k")), Sp, Plus, Sp, Open, Tick,
                    Caret, Grp(F.Id("t")), Open, F.Id("s"), Close, Close, Underscore, Grp(F.Id("p")), Open,
                    F.Id("k"), Close, Sp, Eq, Sp, Wave(F.Id("a"), F.Id("t")), Sp, Plus, Sp, F.Id("E"), Open,
                    F.Id("k"), Close, Close, End, Grp(F.Id("gathered"))),
                DescribeRole.Theorem, AssessedProvenance.FromRepo(),
                "The definition of an ambiguous axis mentions the private code. Given the two "
                + "conditions on the neighbouring axes, that condition is equivalent to a recursion for "
                + "the public bit of the axis k itself: the bit after the tick t plus the bit before it "
                + "is wave_a(t) plus the bit E(k) of the flux. So an observer who sees the whole public "
                + "orbit knows which axes are ambiguous and with which phase.",
                "By the rule of the cell the left side is the reading of the axis k plus E(k). The code "
                + "2 and the code cyc(a) both read wave_a(t). A cyclic code with another phase differs "
                + "from wave_a at one of the times 0, 1, 2, whatever the bits of the second neighbour "
                + "are.",
                "The condition on the bit of the axis k cannot be dropped, as a finite computation "
                + "outside the formal statement shows: for d = 3, E = 000, p = 101, n = 011 and the codes "
                + "(0, 1, 3) the first two conditions hold on all three axes, and no other state has the "
                + "same record."),
            Entry("feistel-cells-classes", "sameRecord_classes",
                "The classes of states with the same record",
                Seq(Begin, Grp(F.Id("gathered")), Setting, Comma, RowBreak, Grp(), Sp, Open, Forall, Sp,
                    F.Id("s"), Sp, InMacro, Sp, States, Comma, Sp, Operatorname, Grp(F.Id("BijOn")), Open,
                    F.Id("B"), Sp, Mapsto, Sp, Operatorname, Grp(F.Id("exchange")), Underscore, Grp(F.Id("E")),
                    Open, F.Id("s"), Comma, Sp, F.Id("B"), Close, Comma, Sp, Mathcal, Grp(F.Id("P")), Open,
                    Axis(F.Id("s")), Close, Comma, Sp, Class(F.Id("s")), Close, Close, Sp, Land, RowBreak, Grp(),
                    Sp, Open, Forall, Sp, F.Id("s"), Comma, Sp, F.Id("s"), Apos, Sp, InMacro, Sp, States, Comma,
                    Sp, Same(F.Id("s"), Seq(F.Id("s"), Apos)), Sp, Implies, Sp, Axis(F.Id("s")), Sp, Eq, Sp,
                    Axis(Seq(F.Id("s"), Apos)), Close, Sp, Land, RowBreak, Grp(), Sp, Open, Forall, Sp,
                    F.Id("s"), Sp, InMacro, Sp, States, Comma, Sp, Forall, Sp, F.Id("k"), Sp, InMacro, Sp, Axes,
                    Comma, Sp, F.Id("k"), Sp, InMacro, Sp, Axis(F.Id("s")), Sp, Implies, Sp, Neg, Sp, Open,
                    F.Id("k"), Sp, Plus, Sp, D(1), Sp, InMacro, Sp, Axis(F.Id("s")), Close, Close, Sp, Land,
                    RowBreak, Grp(), Sp, Lvert, Sp, Operatorname, Grp(F.Id("ControlledCompletion")), Open,
                    Letter, Comma, Sp, Output, Close, Sp, Rvert, Sp, Eq, Sp, Lvert, Sp, OpenBrace, F.Id("s"), Sp,
                    InMacro, Sp, States, Sp, Mid, Sp, Forall, Sp, F.Id("k"), Sp, InMacro, Sp, Axis(F.Id("s")),
                    Comma, Sp, F.Id("s"), Underscore, Grp(F.Id("u")), Open, F.Id("k"), Close, Sp, Eq, Sp, D(2),
                    CloseBrace, Sp, Rvert, End, Grp(F.Id("gathered"))),
                DescribeRole.Theorem, AssessedProvenance.FromRepo(Moore),
                "The classes of the relation of equal records are described completely. The states with "
                + "the record of s arise from s by exchanging the codes on a set B of ambiguous axes, and "
                + "different sets give different states. All states of a class have the same ambiguous "
                + "axes. Two cyclically adjacent axes are never both ambiguous, so the ambiguous axes "
                + "form an independent set of the cycle. The last clause counts the classes: each class "
                + "contains exactly one state with the code 2 on all its ambiguous axes. The set "
                + "ControlledCompletion consists of the states modulo equal records and is the state set "
                + "of the smallest machine with the same records.",
                "If the axis k is ambiguous with phase a, the axis k + 1 follows wave_a. The sum of "
                + "wave_a over three consecutive times is 0, so the recursion of the cell gives the "
                + "reading wave_a(t) + E(k + 1) on the axis k + 1. If this axis were ambiguous with phase "
                + "b, its reading would be the bit wave_b(t) of the axis k + 2. This forces b = a, and "
                + "then the axis k + 2 is 1 at the times congruent to a - 1, where the ambiguity of k "
                + "requires 0.",
                "The bound on the number of ambiguous axes is reached for small rings by a finite "
                + "computation outside the formal statement: for d = 4 and E = 0000 there are records "
                + "shared by four states."),
            Entry("feistel-cells-commuting", "exists_commuting_iff",
                "Hidden symmetries of one tick",
                Seq(Begin, Grp(F.Id("gathered")), Forall, Sp, F.Id("d"), Sp, InMacro, Sp, Naturals, Comma, Sp,
                    OpenBracket, Operatorname, Grp(F.Id("NeZero")), Open, F.Id("d"), Close, CloseBracket, Comma,
                    Sp, Forall, Sp, F.Id("E"), Sp, InMacro, Sp, Bits, Comma, RowBreak, Grp(), Sp, Open, Exists,
                    Sp, Alpha, Sp, Colon, Sp, States, Sp, To, Sp, States, Comma, Sp, Alpha, Sp, Neq, Sp,
                    Operatorname, Grp(F.Id("id")), Sp, Land, Sp, Open, Forall, Sp, F.Id("s"), Sp, InMacro, Sp,
                    States, Comma, Sp, Output, Open, Alpha, Open, F.Id("s"), Close, Close, Sp, Eq, Sp, Output,
                    Open, F.Id("s"), Close, Close, Sp, Land, RowBreak, Grp(), Sp, Open, Forall, Sp, F.Id("s"),
                    Sp, InMacro, Sp, States, Comma, Sp, Alpha, Open, Tick, Open, F.Id("s"), Close, Close, Sp, Eq,
                    Sp, Tick, Open, Alpha, Open, F.Id("s"), Close, Close, Close, Close, Sp, Iff, RowBreak, Grp(),
                    Sp, Open, Exists, Sp, F.Id("s"), Comma, Sp, F.Id("s"), Apos, Sp, InMacro, Sp, States, Comma,
                    Sp, F.Id("s"), Sp, Neq, Sp, F.Id("s"), Apos, Sp, Land, Sp, Same(F.Id("s"), Seq(F.Id("s"),
                    Apos)), Close, End, Grp(F.Id("gathered"))),
                DescribeRole.Theorem, AssessedProvenance.FromRepo(),
                "A map of the states that keeps the public words and commutes with the tick of the one "
                + "flux E is a symmetry that an observer of this flux cannot notice. Such a map different "
                + "from the identity exists exactly if two different states have the same record. The map "
                + "is not assumed to be bijective.",
                "A state and its image under such a map have the same record, which gives one "
                + "direction. For the other direction one exchanges the codes on all ambiguous axes of "
                + "every state. The tick is a bijection of a finite set, so every orbit returns to its "
                + "start, and ambiguity at the next state implies ambiguity at the present one. Hence the "
                + "set of ambiguous axes is constant along an orbit, and the exchange commutes with the "
                + "tick."))));
}
