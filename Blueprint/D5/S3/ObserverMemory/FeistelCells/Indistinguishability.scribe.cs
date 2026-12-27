using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ObserverMemory.FeistelCells;

internal sealed class IndistinguishabilityDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/ObserverMemory/FeistelCells/Indistinguishability.";

    private static Formula Axes { get; } = Seq(Mathbb, Grp(F.Id("Z")), Slash, F.Id("d"));

    private static Formula Bit { get; } = Seq(Mathbb, Grp(F.Id("Z")), Slash, D(2));

    private static Formula Mod3 { get; } = Seq(Mathbb, Grp(F.Id("Z")), Slash, D(3));

    private static Formula Codes { get; } =
        Seq(OpenBrace, D(0), Comma, Sp, D(1), Comma, Sp, D(2), Comma, Sp, D(3), CloseBrace);

    private static Formula Naturals { get; } = Seq(Mathbb, Grp(F.Id("N")));

    private static Formula Bits { get; } = Seq(Operatorname, Grp(F.Id("Bits")), Open, F.Id("d"), Close);

    private static Formula Words { get; } = Seq(Operatorname, Grp(F.Id("Word")), Open, F.Id("d"), Close);

    private static Formula States { get; } = Seq(Operatorname, Grp(F.Id("State")), Open, F.Id("d"), Close);

    private static Formula Tick { get; } = Seq(Operatorname, Grp(F.Id("ringTick")), Underscore, Grp(F.Id("E")));

    private static Formula Output { get; } = Seq(Operatorname, Grp(F.Id("output")));

    private static Formula Residue(Formula t) => Seq(OpenBracket, t, CloseBracket, Underscore, Grp(D(3)));

    private static Formula Wave(Formula a, Formula t) =>
        Seq(Operatorname, Grp(F.Id("wave")), Underscore, Grp(a), Open, OpenBracket, t, CloseBracket, Underscore,
            Grp(D(3)), Close);

    private static Formula Cyc(Formula a) => Seq(Operatorname, Grp(F.Id("cyc")), Open, a, Close);

    private static Formula Rot(Formula t, Formula m) =>
        Seq(Operatorname, Grp(F.Id("rot")), Caret, Grp(t), Open, m, Close);

    private static Formula Behaviour(Formula s) =>
        Seq(Operatorname, Grp(F.Id("controlledBehavior")), Open, Operatorname, Grp(F.Id("tick")), Underscore,
            Grp(F.Id("f"), Comma, F.Id("r")), Comma, Output, Close, Open, s, Close);

    private static Formula Cell { get; } =
        Seq(Forall, Sp, F.Id("V"), Comma, Sp, F.Id("U"), Comma, Sp, OpenBracket, Operatorname,
            Grp(F.Id("AddCommGroup")), Open, F.Id("V"), Close, CloseBracket, Comma, Sp, Forall, Sp, F.Id("f"),
            Sp, Colon, Sp, F.Id("U"), Sp, To, Sp, F.Id("V"), Sp, To, Sp, F.Id("V"), Comma, Sp, Forall, Sp,
            F.Id("r"), Sp, Colon, Sp, F.Id("U"), Sp, To, Sp, F.Id("U"));

    private static Formula Reading(Formula m, Formula t) =>
        Seq(Operatorname, Grp(F.Id("gate")), Open, Rot(t, m), Close, Open, F.Id("y"), Open, t, Close, Comma, Sp,
            F.Id("z"), Open, t, Close, Close);

    private static DocumentBlock.Describe Entry(string id, string name, string title, Formula statement,
        DescribeRole role, AssessedProvenance provenance, params string[] narrative) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.FromAuthor(Disp(statement)), provenance,
            Blocks([.. narrative.Select(text => Paragraph(Text(text)))]), role);

    private static LibraryNoteRef Moore { get; } =
        LibraryNoteRef.Create("D5/L/ProcessReconstruction/moore1956gedanken");

    private static LibraryNoteRef LubyRackoff { get; } =
        LibraryNoteRef.Create("D5/L/Computability/lubyrackoff1988pseudorandom");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A Feistel cell shows two words of a group and keeps a private word that selects its round "
        + "function. When every flux can be played, two states give the same readouts for ever exactly if "
        + "the shown words agree, the round functions agree at the current word, and they agree as "
        + "functions at every later time. The ring cell with the gates 0, 1, y and 1 + yz separates any "
        + "two different states by at most two fluxes.",
        H("Distinguishability of the states of a Feistel cell"),
        Blocks(
            Entry("feistel-cells-tick", "tick",
                "One tick of a Feistel cell",
                Seq(Begin, Grp(F.Id("gathered")), Cell, Comma, Sp, Forall, Sp, F.Id("E"), Comma, Sp, F.Id("p"),
                    Comma, Sp, F.Id("n"), Sp, InMacro, Sp, F.Id("V"), Comma, Sp, Forall, Sp, F.Id("u"), Sp,
                    InMacro, Sp, F.Id("U"), Comma, RowBreak, Grp(), Sp, Operatorname, Grp(F.Id("tick")),
                    Underscore, Grp(F.Id("f"), Comma, F.Id("r")), Open, F.Id("E"), Close, Open, F.Id("p"), Comma,
                    Sp, F.Id("n"), Comma, Sp, F.Id("u"), Close, Sp, Eq, Sp, Open, F.Id("n"), Comma, Sp,
                    F.Id("p"), Sp, Plus, Sp, F.Id("f"), Open, F.Id("u"), Close, Open, F.Id("n"), Close, Sp, Plus,
                    Sp, F.Id("E"), Comma, Sp, F.Id("r"), Open, F.Id("u"), Close, Close, End,
                    Grp(F.Id("gathered"))),
                DescribeRole.Definition, AssessedProvenance.FromRepo(LubyRackoff),
                "A state (p, n, u) of the cell consists of two public words p and n in an abelian group "
                + "V and a private word u in a set U. The private word selects a round function f(u) from "
                + "V to V. A tick with flux E moves n to the place of p, puts p + f(u)(n) + E in the "
                + "place of n, and replaces u by r(u).",
                "For a vector space over the field with two elements this is the round (L, R) to (R, L "
                + "+ F(R)) of a Feistel permutation, with an input letter E added and a round function "
                + "that changes with the private word. For a fixed private word the pair (p, n) can be "
                + "recovered from the next pair, whatever the round functions are."),
            Entry("feistel-cells-output", "output",
                "The public part of a state",
                Seq(Forall, Sp, F.Id("V"), Comma, Sp, F.Id("U"), Comma, Sp, Forall, Sp, F.Id("p"), Comma, Sp,
                    F.Id("n"), Sp, InMacro, Sp, F.Id("V"), Comma, Sp, Forall, Sp, F.Id("u"), Sp, InMacro, Sp,
                    F.Id("U"), Comma, Sp, Output, Open, F.Id("p"), Comma, Sp, F.Id("n"), Comma, Sp, F.Id("u"),
                    Close, Sp, Eq, Sp, Open, F.Id("p"), Comma, Sp, F.Id("n"), Close),
                DescribeRole.Definition, AssessedProvenance.FromRepo(),
                "The readout of a state consists of its two public words. After t ticks the readout is "
                + "the pair of the last two words of the public sequence p, n_0, n_1, ..., n_t, where n_0 "
                + "= n."),
            Entry("feistel-cells-indistinguishable", "controlledBehavior_eq_iff",
                "The indistinguishable states of a Feistel cell",
                Seq(Begin, Grp(F.Id("gathered")), Cell, Comma, RowBreak, Grp(), Sp, Forall, Sp, Open, F.Id("p"),
                    Comma, Sp, F.Id("n"), Comma, Sp, F.Id("u"), Close, Comma, Sp, Open, F.Id("p"), Apos, Comma,
                    Sp, F.Id("n"), Apos, Comma, Sp, F.Id("u"), Apos, Close, Sp, InMacro, Sp, F.Id("V"), Sp,
                    Times, Sp, F.Id("V"), Sp, Times, Sp, F.Id("U"), Comma, RowBreak, Grp(), Sp,
                    Behaviour(Seq(F.Id("p"), Comma, Sp, F.Id("n"), Comma, Sp, F.Id("u"))), Sp, Eq, Sp,
                    Behaviour(Seq(F.Id("p"), Apos, Comma, Sp, F.Id("n"), Apos, Comma, Sp, F.Id("u"), Apos)), Sp,
                    Iff, RowBreak, Grp(), Sp, Open, F.Id("p"), Comma, Sp, F.Id("n"), Close, Sp, Eq, Sp, Open,
                    F.Id("p"), Apos, Comma, Sp, F.Id("n"), Apos, Close, Sp, Land, Sp, F.Id("f"), Open, F.Id("u"),
                    Close, Open, F.Id("n"), Close, Sp, Eq, Sp, F.Id("f"), Open, F.Id("u"), Apos, Close, Open,
                    F.Id("n"), Apos, Close, Sp, Land, Sp, Open, Forall, Sp, F.Id("t"), Sp, InMacro, Sp, Naturals,
                    Comma, Sp, D(1), Sp, Le, Sp, F.Id("t"), Sp, Implies, Sp, F.Id("f"), Open, F.Id("r"), Caret,
                    Grp(F.Id("t")), Open, F.Id("u"), Close, Close, Sp, Eq, Sp, F.Id("f"), Open, F.Id("r"), Caret,
                    Grp(F.Id("t")), Open, F.Id("u"), Apos, Close, Close, Close, End, Grp(F.Id("gathered"))),
                DescribeRole.Theorem, AssessedProvenance.FromRepo(Moore),
                "The function controlledBehavior(tick, output)(s) assigns to every finite word of "
                + "fluxes the readout that the state s shows after it. Two states with the same function "
                + "cannot be told apart by any experiment that chooses fluxes and looks at the public "
                + "words. The theorem describes this relation for all abelian groups V, all sets U, all "
                + "round functions f and all private updates r: the public words agree, the two round "
                + "functions have the same value at the current word n, and from the first tick on they "
                + "are equal as functions on V.",
                "If the three conditions hold, induction on the length of the flux word shows that both "
                + "runs have the same public words. For the converse, the readout after no tick and after "
                + "one tick gives the first two conditions. For t >= 1 let x be any element of V. The "
                + "flux of the tick before time t can be chosen so that the public word at time t is x in "
                + "the first run; the second run has the same public words so far, so it is at x as well. "
                + "The next readout then compares f(r^t(u))(x) with f(r^t(u'))(x). The current word n is "
                + "given and cannot be chosen, which is why the condition at time 0 concerns one value "
                + "and the later conditions concern the whole function."),
            Entry("feistel-cells-minimal", "injective_controlledBehavior_iff",
                "Minimal Feistel cells",
                Seq(Begin, Grp(F.Id("gathered")), Cell, Comma, RowBreak, Grp(), Sp, Operatorname,
                    Grp(F.Id("Injective")), Open, F.Id("r"), Close, Sp, Implies, Sp, Open, Operatorname,
                    Grp(F.Id("Injective")), Open, Operatorname, Grp(F.Id("controlledBehavior")), Open,
                    Operatorname, Grp(F.Id("tick")), Underscore, Grp(F.Id("f"), Comma, F.Id("r")), Comma, Output,
                    Close, Close, Sp, Iff, RowBreak, Grp(), Sp, Operatorname, Grp(F.Id("Injective")), Open,
                    F.Id("u"), Sp, Mapsto, Sp, Open, F.Id("t"), Sp, InMacro, Sp, Naturals, Sp, Mapsto, Sp,
                    F.Id("f"), Open, F.Id("r"), Caret, Grp(F.Id("t")), Open, F.Id("u"), Close, Close, Close,
                    Close, Close, End, Grp(F.Id("gathered"))),
                DescribeRole.Theorem, AssessedProvenance.FromRepo(Moore),
                "A machine is minimal, or reduced, when different states have different behaviours. For "
                + "an injective private update the Feistel cell is minimal exactly if the sequence f(u), "
                + "f(r(u)), f(r^2(u)), ... of round functions determines u. Neither V nor U needs to be "
                + "finite.",
                "If two different private words have equal sequences, the states (0, 0, u) and (0, 0, "
                + "u') have the same behaviour. Conversely let the sequences determine the word and let "
                + "two states have the same behaviour. Then the public words agree and the round "
                + "functions of u and u' agree from time 1 on. Hence the sequences of r(u) and r(u') "
                + "agree from time 0 on, so r(u) = r(u'), and u = u' because r is injective.",
                "The criterion for two states compares the round functions at time 0 only at the present "
                + "word n, and as functions only from time 1 on. The injectivity of r carries agreement "
                + "from time 1 on back to time 0, and it cannot be dropped. Take one public bit, two "
                + "private words with f_0 = 0 and f_1(n) = n, and let r send both words to 0. The sequence "
                + "determines the private word, but at n = 0 the two private words have the same behaviour."),
            Entry("feistel-cells-bits", "Bits",
                "Public words of the ring cell",
                Seq(Forall, Sp, F.Id("d"), Sp, InMacro, Sp, Naturals, Comma, Sp, Bits, Sp, Eq, Sp, Open, Axes,
                    Sp, To, Sp, Bit, Close),
                DescribeRole.Definition, AssessedProvenance.FromRepo(),
                "The axes of the ring cell are the residues k modulo d, arranged in a circle. A public "
                + "word has one bit on every axis, and public words are added bitwise."),
            Entry("feistel-cells-word", "Word",
                "Private words of the ring cell",
                Seq(Forall, Sp, F.Id("d"), Sp, InMacro, Sp, Naturals, Comma, Sp, Words, Sp, Eq, Sp, Open, Axes,
                    Sp, To, Sp, Codes, Close),
                DescribeRole.Definition, AssessedProvenance.FromRepo(),
                "A private word has one of the four codes 0, 1, 2, 3 on every axis."),
            Entry("feistel-cells-state", "State",
                "States of the ring cell",
                Seq(Forall, Sp, F.Id("d"), Sp, InMacro, Sp, Naturals, Comma, Sp, States, Sp, Eq, Sp, Bits, Sp,
                    Times, Sp, Bits, Sp, Times, Sp, Words),
                DescribeRole.Definition, AssessedProvenance.FromRepo(),
                "A state s is a triple (p, n, u) of two public words and a private word. Its components "
                + "are written s_p, s_n and s_u below. There are 16^d states for d >= 1. For d = 3 these "
                + "are the 4096 states of a cell with twelve bits."),
            Entry("feistel-cells-gate", "gate",
                "The four gates",
                Seq(Forall, Sp, F.Id("m"), Sp, InMacro, Sp, Codes, Comma, Sp, Forall, Sp, F.Id("y"), Comma, Sp,
                    F.Id("z"), Sp, InMacro, Sp, Bit, Comma, Sp, Operatorname, Grp(F.Id("gate")), Open, F.Id("m"),
                    Close, Open, F.Id("y"), Comma, Sp, F.Id("z"), Close, Sp, Eq, Sp, Begin, Grp(F.Id("cases")),
                    D(0), Sp, Amp, Sp, F.Id("m"), Sp, Eq, Sp, D(0), Comma, RowBreak, Grp(), Sp, D(1), Sp, Amp,
                    Sp, F.Id("m"), Sp, Eq, Sp, D(1), Comma, RowBreak, Grp(), Sp, F.Id("y"), Sp, Amp, Sp,
                    F.Id("m"), Sp, Eq, Sp, D(2), Comma, RowBreak, Grp(), Sp, D(1), Sp, Plus, Sp, F.Id("y"), Sp,
                    F.Id("z"), Sp, Amp, Sp, F.Id("m"), Sp, Eq, Sp, D(3), End, Grp(F.Id("cases"))),
                DescribeRole.Definition, AssessedProvenance.FromRepo(),
                "A code selects a function of two bits y and z: the constants 0 and 1, the first bit, "
                + "or the negated product. The four functions are different."),
            Entry("feistel-cells-rot", "rot",
                "The rotation of the codes",
                Seq(Operatorname, Grp(F.Id("rot")), Open, D(0), Close, Sp, Eq, Sp, D(1), Comma, Sp, Quad, Sp,
                    Operatorname, Grp(F.Id("rot")), Open, D(1), Close, Sp, Eq, Sp, D(3), Comma, Sp, Quad, Sp,
                    Operatorname, Grp(F.Id("rot")), Open, D(2), Close, Sp, Eq, Sp, D(2), Comma, Sp, Quad, Sp,
                    Operatorname, Grp(F.Id("rot")), Open, D(3), Close, Sp, Eq, Sp, D(0)),
                DescribeRole.Definition, AssessedProvenance.FromRepo(),
                "The rotation moves the codes 0, 1, 3 in a cycle of length three and fixes the code 2. "
                + "An axis with the code 2 always shows its neighbour; an axis with another code runs "
                + "through the gates 0, 1 and 1 + yz."),
            Entry("feistel-cells-gates", "gates",
                "The round function of the ring cell",
                Seq(Forall, Sp, F.Id("d"), Sp, InMacro, Sp, Naturals, Comma, Sp, Forall, Sp, F.Id("u"), Sp,
                    InMacro, Sp, Words, Comma, Sp, Forall, Sp, F.Id("n"), Sp, InMacro, Sp, Bits, Comma, Sp,
                    Forall, Sp, F.Id("k"), Sp, InMacro, Sp, Axes, Comma, Sp, Operatorname, Grp(F.Id("gates")),
                    Open, F.Id("u"), Close, Open, F.Id("n"), Close, Open, F.Id("k"), Close, Sp, Eq, Sp,
                    Operatorname, Grp(F.Id("gate")), Open, F.Id("u"), Open, F.Id("k"), Close, Close, Open,
                    F.Id("n"), Open, F.Id("k"), Sp, Plus, Sp, D(1), Close, Comma, Sp, F.Id("n"), Open, F.Id("k"),
                    Sp, Plus, Sp, D(2), Close, Close),
                DescribeRole.Definition, AssessedProvenance.FromRepo(),
                "On the axis k the gate with the code u(k) reads the bits of the next two axes. The "
                + "value gates(u)(n) is written F(n, u) and is called the reading of the private word u "
                + "at n."),
            Entry("feistel-cells-turn", "turn",
                "The private update of the ring cell",
                Seq(Forall, Sp, F.Id("d"), Sp, InMacro, Sp, Naturals, Comma, Sp, Forall, Sp, F.Id("u"), Sp,
                    InMacro, Sp, Words, Comma, Sp, Forall, Sp, F.Id("k"), Sp, InMacro, Sp, Axes, Comma, Sp,
                    Operatorname, Grp(F.Id("turn")), Open, F.Id("u"), Close, Open, F.Id("k"), Close, Sp, Eq, Sp,
                    Operatorname, Grp(F.Id("rot")), Open, F.Id("u"), Open, F.Id("k"), Close, Close),
                DescribeRole.Definition, AssessedProvenance.FromRepo(),
                "Every code is rotated at every tick. The third iterate of this map is the identity."),
            Entry("feistel-cells-ring-tick", "ringTick",
                "The tick of the ring cell",
                Seq(Forall, Sp, F.Id("d"), Sp, InMacro, Sp, Naturals, Comma, Sp, Forall, Sp, F.Id("E"), Sp,
                    InMacro, Sp, Bits, Comma, Sp, Tick, Sp, Eq, Sp, Operatorname, Grp(F.Id("tick")), Underscore,
                    Grp(Operatorname, Grp(F.Id("gates")), Comma, Operatorname, Grp(F.Id("turn"))), Open,
                    F.Id("E"), Close, Sp, Colon, Sp, States, Sp, To, Sp, States),
                DescribeRole.Definition, AssessedProvenance.FromRepo(),
                "With flux E the state (p, n, u) goes to (n, p + F(n, u) + E, turn(u)). The public "
                + "words of a run therefore satisfy n_(t+1) = n_(t-1) + F(n_t, u_t) + E_t with n_(-1) = "
                + "p."),
            Entry("feistel-cells-ring-observable", "ringCell_observable",
                "The ring cell is observable",
                Seq(Begin, Grp(F.Id("gathered")), Forall, Sp, F.Id("d"), Sp, InMacro, Sp, Naturals, Comma,
                    RowBreak, Grp(), Sp, Open, Forall, Sp, F.Id("s"), Comma, Sp, F.Id("s"), Apos, Sp, InMacro,
                    Sp, States, Comma, Sp, F.Id("s"), Sp, Neq, Sp, F.Id("s"), Apos, Sp, Implies, Sp, Exists, Sp,
                    Ell, Sp, InMacro, Sp, Naturals, Comma, Sp, Ell, Sp, Le, Sp, D(2), Sp, Land, Sp, Operatorname,
                    Grp(F.Id("distinguishesAtDepth")), Open, Operatorname, Grp(F.Id("ringTick")), Comma, Sp,
                    Output, Comma, Sp, Open, F.Id("s"), Comma, Sp, F.Id("s"), Apos, Close, Comma, Sp, Ell, Close,
                    Close, Sp, Land, RowBreak, Grp(), Sp, Operatorname, Grp(F.Id("Injective")), Open,
                    Operatorname, Grp(F.Id("controlledBehavior")), Open, Operatorname, Grp(F.Id("ringTick")),
                    Comma, Sp, Output, Close, Close, Sp, Land, RowBreak, Grp(), Sp, Open, Forall, Sp, Alpha, Sp,
                    Colon, Sp, States, Sp, To, Sp, States, Comma, Sp, Open, Forall, Sp, F.Id("s"), Sp, InMacro,
                    Sp, States, Comma, Sp, Output, Open, Alpha, Open, F.Id("s"), Close, Close, Sp, Eq, Sp,
                    Output, Open, F.Id("s"), Close, Close, Sp, Implies, RowBreak, Grp(), Sp, Open, Forall, Sp,
                    F.Id("E"), Sp, InMacro, Sp, Bits, Comma, Sp, Forall, Sp, F.Id("s"), Sp, InMacro, Sp, States,
                    Comma, Sp, Alpha, Open, Tick, Open, F.Id("s"), Close, Close, Sp, Eq, Sp, Tick, Open, Alpha,
                    Open, F.Id("s"), Close, Close, Close, Sp, Implies, Sp, Alpha, Sp, Eq, Sp, Operatorname,
                    Grp(F.Id("id")), Close, End, Grp(F.Id("gathered"))),
                DescribeRole.Theorem, AssessedProvenance.FromRepo(Moore),
                "The relation distinguishesAtDepth(F, q, (s, s'), l) says that some input word of "
                + "length l leads the two states to different readouts. The theorem has three clauses, "
                + "for every number d of axes. Two different states are separated by a flux word of "
                + "length at most two. Hence different states have different behaviours and the cell is "
                + "minimal. Finally, a map of the states to themselves that keeps the public words and "
                + "commutes with the tick of every flux is the identity; the map is not assumed to be "
                + "bijective.",
                "The gates 0, 1, y, 1 + yz are four different functions of two bits, and the bits y, z "
                + "of an axis can take all values, so a private word is determined by its round function; "
                + "for d = 1 both bits are the same bit y, and 0, 1, y, 1 + y are still different. If two "
                + "states show the same words and have different private words, the rotated words differ "
                + "as well, because the rotation is a bijection. Then a first flux moves the public word "
                + "to a place where the two round functions differ, and the second tick shows the "
                + "difference. For the last clause, a state and its image under such a map have the same "
                + "behaviour, so they are equal.",
                "For d = 0 the residues modulo d are the integers, and the statement concerns an "
                + "infinite chain of axes."),
            Entry("feistel-cells-wave", "wave",
                "The sequence of period three",
                Seq(Forall, Sp, F.Id("a"), Comma, Sp, F.Id("t"), Sp, InMacro, Sp, Mod3, Comma, Sp, Operatorname,
                    Grp(F.Id("wave")), Underscore, Grp(F.Id("a")), Open, F.Id("t"), Close, Sp, Eq, Sp, Begin,
                    Grp(F.Id("cases")), D(0), Sp, Amp, Sp, F.Id("t"), Sp, Eq, Sp, F.Id("a"), Comma, RowBreak,
                    Grp(), Sp, D(1), Sp, Amp, Sp, F.Text, Grp(F.Id("otherwise")), End, Grp(F.Id("cases"))),
                DescribeRole.Definition, AssessedProvenance.FromRepo(),
                "As a function of time modulo three the sequence is 0 at the phase a and 1 at the two "
                + "other residues. The class of a natural number t modulo three is written [t]_3 below."),
            Entry("feistel-cells-cyc", "cyc",
                "The three cyclic codes",
                Seq(Cyc(D(0)), Sp, Eq, Sp, D(0), Comma, Sp, Quad, Sp, Cyc(D(1)), Sp, Eq, Sp, D(3), Comma, Sp,
                    Quad, Sp, Cyc(D(2)), Sp, Eq, Sp, D(1)),
                DescribeRole.Definition, AssessedProvenance.FromRepo(),
                "The code cyc(a) is the code at time 0 of the axis whose rotating code is 0 at the "
                + "times congruent to a, 1 at the times congruent to a + 1 and 3 at the times congruent "
                + "to a + 2 modulo three."),
            Entry("feistel-cells-code-orbits", "code_orbits",
                "The orbits of the codes",
                Seq(Begin, Grp(F.Id("gathered")), Open, Forall, Sp, F.Id("t"), Sp, InMacro, Sp, Naturals, Comma,
                    Sp, Rot(F.Id("t"), D(2)), Sp, Eq, Sp, D(2), Close, Sp, Land, Sp, Open, Forall, Sp, F.Id("a"),
                    Sp, InMacro, Sp, Mod3, Comma, Sp, Forall, Sp, F.Id("t"), Sp, InMacro, Sp, Naturals, Comma,
                    Sp, Rot(F.Id("t"), Cyc(F.Id("a"))), Sp, Eq, Sp, Cyc(Seq(F.Id("a"), Sp, Minus, Sp,
                    Residue(F.Id("t")))), Close, Sp, Land, RowBreak, Grp(), Sp, Open, Forall, Sp, F.Id("m"), Sp,
                    InMacro, Sp, Codes, Comma, Sp, F.Id("m"), Sp, Eq, Sp, D(2), Sp, Lor, Sp, Exists, Sp,
                    F.Id("a"), Sp, InMacro, Sp, Mod3, Comma, Sp, F.Id("m"), Sp, Eq, Sp, Cyc(F.Id("a")), Close,
                    Sp, Land, Sp, Open, Forall, Sp, F.Id("a"), Sp, InMacro, Sp, Mod3, Comma, Sp, Cyc(F.Id("a")),
                    Sp, Neq, Sp, D(2), Close, Sp, Land, RowBreak, Grp(), Sp, Open, Forall, Sp, F.Id("d"), Sp,
                    InMacro, Sp, Naturals, Comma, Sp, Forall, Sp, F.Id("E"), Sp, InMacro, Sp, Bits, Comma, Sp,
                    Forall, Sp, F.Id("s"), Sp, InMacro, Sp, States, Comma, Sp, Forall, Sp, F.Id("t"), Sp,
                    InMacro, Sp, Naturals, Comma, Sp, Forall, Sp, F.Id("k"), Sp, InMacro, Sp, Axes, Comma, Sp,
                    Open, Tick, Caret, Grp(F.Id("t")), Open, F.Id("s"), Close, Close, Underscore, Grp(F.Id("u")),
                    Open, F.Id("k"), Close, Sp, Eq, Sp, Rot(F.Id("t"), Seq(F.Id("s"), Underscore, Grp(F.Id("u")),
                    Open, F.Id("k"), Close)), Close, End, Grp(F.Id("gathered"))),
                DescribeRole.Theorem, AssessedProvenance.FromRepo(),
                "The rotation fixes the code 2 and lowers the phase of a cyclic code by one at each "
                + "step. Every code is 2 or one of the three cyclic codes, and these are different from "
                + "2. The last clause says that the private codes of the ring cell do not depend on the "
                + "public words: under a constant flux the code on the axis k after t ticks is the t-fold "
                + "rotation of the code at the start.",
                "The first four clauses are checked on the four codes and the three phases, using that "
                + "the rotation has period three. The last one is an induction on t."),
            Entry("feistel-cells-two-wave", "two_wave_iff",
                "Two codes with the same readings",
                Seq(Begin, Grp(F.Id("gathered")), Forall, Sp, F.Id("W"), Sp, Subseteq, Sp, Naturals, Comma, Sp,
                    Open, Forall, Sp, F.Id("i"), Sp, InMacro, Sp, Naturals, Comma, Sp, F.Id("i"), Sp, Lt, Sp,
                    D(3), Sp, Implies, Sp, F.Id("i"), Sp, InMacro, Sp, F.Id("W"), Close, Sp, Implies, RowBreak,
                    Grp(), Sp, Forall, Sp, F.Id("y"), Comma, Sp, F.Id("z"), Sp, Colon, Sp, Naturals, Sp, To, Sp,
                    Bit, Comma, Sp, Forall, Sp, F.Id("m"), Comma, Sp, F.Id("m"), Apos, Sp, InMacro, Sp, Codes,
                    Comma, Sp, F.Id("m"), Sp, Neq, Sp, F.Id("m"), Apos, Sp, Implies, RowBreak, Grp(), Sp, Open,
                    Open, Forall, Sp, F.Id("t"), Sp, InMacro, Sp, F.Id("W"), Comma, Sp, Reading(F.Id("m"),
                    F.Id("t")), Sp, Eq, Sp, Reading(Seq(F.Id("m"), Apos), F.Id("t")), Close, Sp, Iff, RowBreak,
                    Grp(), Sp, Exists, Sp, F.Id("a"), Sp, InMacro, Sp, Mod3, Comma, Sp, Open, Forall, Sp,
                    F.Id("t"), Sp, InMacro, Sp, F.Id("W"), Comma, Sp, F.Id("y"), Open, F.Id("t"), Close, Sp, Eq,
                    Sp, Wave(F.Id("a"), F.Id("t")), Close, Sp, Land, Sp, Open, Forall, Sp, F.Id("t"), Sp,
                    InMacro, Sp, F.Id("W"), Comma, Sp, Residue(F.Id("t")), Sp, Eq, Sp, F.Id("a"), Sp, Minus, Sp,
                    D(1), Sp, Implies, Sp, F.Id("z"), Open, F.Id("t"), Close, Sp, Eq, Sp, D(0), Close, Sp, Land,
                    RowBreak, Grp(), Sp, Open, Open, F.Id("m"), Sp, Eq, Sp, D(2), Sp, Land, Sp, F.Id("m"), Apos,
                    Sp, Eq, Sp, Cyc(F.Id("a")), Close, Sp, Lor, Sp, Open, F.Id("m"), Sp, Eq, Sp, Cyc(F.Id("a")),
                    Sp, Land, Sp, F.Id("m"), Apos, Sp, Eq, Sp, D(2), Close, Close, Close, End,
                    Grp(F.Id("gathered"))),
                DescribeRole.Theorem, AssessedProvenance.FromRepo(),
                "Let y(t) and z(t) be the bits that an axis sees on the next two axes at time t, and "
                + "let two different codes m and m' be given at time 0. Both codes rotate. The theorem "
                + "describes when they give equal readings at all times of a set W that contains 0, 1 and "
                + "2: one of them is the code 2, the other is a cyclic code cyc(a), the first neighbour "
                + "follows the sequence wave_a on W, and the second neighbour is 0 at the times of W "
                + "congruent to a - 1.",
                "Two different cyclic codes read 0 and 1 at one of three consecutive times, so they are "
                + "separated. The code 2 reads y(t), and cyc(a) reads 0, 1 and 1 + y(t)z(t) at the times "
                + "congruent to a, a + 1 and a + 2. Equality at the third kind of time says y(t) = 1 + "
                + "y(t)z(t), which means y(t) = 1 and z(t) = 0. This is the only way in which a run can "
                + "hide a code, and the results on reading times and on constant fluxes start from it."))));
}
