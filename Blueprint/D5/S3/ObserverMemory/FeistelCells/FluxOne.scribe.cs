using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ObserverMemory.FeistelCells;

internal sealed class FluxOneDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/ObserverMemory/FeistelCells/FluxOne.";

    private static Formula Naturals { get; } = Seq(Mathbb, Grp(F.Id("N")));

    private static Formula Bits { get; } = Seq(Operatorname, Grp(F.Id("Bits")), Open, F.Id("d"), Close);

    private static Formula States { get; } = Seq(Operatorname, Grp(F.Id("State")), Open, F.Id("d"), Close);

    private static Formula Tick { get; } = Seq(Operatorname, Grp(F.Id("ringTick")), Underscore, Grp(F.Id("E")));

    private static Formula Output { get; } = Seq(Operatorname, Grp(F.Id("output")));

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
        "Under the constant flux with the bit 1 on every axis no axis of any state is ambiguous. For "
        + "two or more axes a constant flux separates all states of the ring cell exactly when it is this "
        + "flux, and every other constant flux has a hidden symmetry.",
        H("The constant flux that shows every state"),
        Blocks(
            Entry("feistel-cells-flux-one-unambiguous", "ambiguousAxes_one",
                "No ambiguity under the flux 1",
                Seq(Forall, Sp, F.Id("d"), Sp, InMacro, Sp, Naturals, Comma, Sp, OpenBracket, Operatorname,
                    Grp(F.Id("NeZero")), Open, F.Id("d"), Close, CloseBracket, Comma, Sp, Forall, Sp, F.Id("s"),
                    Sp, InMacro, Sp, States, Comma, Sp, Operatorname, Grp(F.Id("ambiguousAxes")), Underscore,
                    Grp(D(1)), Open, F.Id("s"), Close, Sp, Eq, Sp, Emptyset),
                DescribeRole.Theorem, AssessedProvenance.FromRepo(),
                "The word 1 has the bit 1 on every axis. If the ring cell is driven with this constant "
                + "flux, no axis of any state is ambiguous, for every ring with at least one axis. "
                + "Ambiguous means that the next axis shows the sequence wave_a, the axis after it is 0 "
                + "at the times congruent to a - 1 modulo three, and the code is 2 or the cyclic code of "
                + "phase a.",
                "Write x_j(t) for the public bit of the axis k + j at time t and T for the shift of "
                + "time. The rule of the cell is x_j(t + 2) + x_j(t) = g_j(t + 1) + 1, where g_j is the "
                + "reading of the axis k + j. The filter K = 1 + T^2 + T^4 satisfies K(1 + T^2) = 1 + T^6 "
                + "over the field with two elements, and it maps every sequence wave_a to zero. Call a "
                + "sequence good if it has a period 3 * 2^m with m >= 1 and no iterate of K makes it "
                + "constant on a residue class of times modulo three.",
                "If the axis k is ambiguous, then x_0 satisfies x_0(t + 2) + x_0(t) = wave_a(t + 1) + "
                + "1, which makes x_0 good. If x_(j+1) is good and x_(j+2) has a period 3 * 2^m, then x_j "
                + "is good: when the code is 2, the reading of the axis is x_(j+1) itself; when the code "
                + "is cyclic, the filter acts invertibly on the part of the reading that lives on one "
                + "residue class, because T^6 - 1 is nilpotent on sequences of period 3 * 2^m. Going once "
                + "around the ring from x_d = x_0 one arrives at x_2, which would be good. But the "
                + "ambiguity of the axis k says that x_2 is zero on the class of a - 1."),
            Entry("feistel-cells-flux-one-observable", "constantFlux_observable_iff",
                "Observability under a constant flux",
                Seq(Begin, Grp(F.Id("gathered")), Forall, Sp, F.Id("d"), Sp, InMacro, Sp, Naturals, Comma, Sp,
                    D(2), Sp, Le, Sp, F.Id("d"), Sp, Implies, Sp, Forall, Sp, F.Id("E"), Sp, InMacro, Sp, Bits,
                    Comma, RowBreak, Grp(), Sp, Open, Operatorname, Grp(F.Id("Injective")), Open, Operatorname,
                    Grp(F.Id("controlledBehavior")), Open, Letter, Comma, Sp, Output, Close, Close, Sp, Iff, Sp,
                    F.Id("E"), Sp, Eq, Sp, D(1), Close, Sp, Land, RowBreak, Grp(), Sp, Open, Open, Exists, Sp,
                    Alpha, Sp, Colon, Sp, States, Sp, To, Sp, States, Comma, Sp, Alpha, Sp, Neq, Sp,
                    Operatorname, Grp(F.Id("id")), Sp, Land, Sp, Open, Forall, Sp, F.Id("s"), Sp, InMacro, Sp,
                    States, Comma, Sp, Output, Open, Alpha, Open, F.Id("s"), Close, Close, Sp, Eq, Sp, Output,
                    Open, F.Id("s"), Close, Close, Sp, Land, RowBreak, Grp(), Sp, Open, Forall, Sp, F.Id("s"),
                    Sp, InMacro, Sp, States, Comma, Sp, Alpha, Open, Tick, Open, F.Id("s"), Close, Close, Sp, Eq,
                    Sp, Tick, Open, Alpha, Open, F.Id("s"), Close, Close, Close, Close, Sp, Iff, Sp, F.Id("E"),
                    Sp, Neq, Sp, D(1), Close, End, Grp(F.Id("gathered"))),
                DescribeRole.Theorem, AssessedProvenance.FromRepo(Moore),
                "Let the ring have at least two axes and let the same flux E be played at every tick. "
                + "The public record determines the whole state, including the private word, exactly if E "
                + "has the bit 1 on every axis. For every other constant flux there is a map of the "
                + "states, different from the identity, that keeps the public words and commutes with the "
                + "tick; the record cannot distinguish a state from its image.",
                "For E = 1 the previous theorem applies, because equal records mean an exchange of "
                + "codes on ambiguous axes. If E(k) = 0 for some axis k, a hidden code is written down "
                + "explicitly. Let the axis k + 1 follow wave_0 and let all other axes follow 1 + wave_0. "
                + "On an axis j other than k use the code 2 if E(j) = 1 and the cyclic code of phase 0 if "
                + "E(j) = 0. On the axis k both the code 2 and the cyclic code of phase 0 fit. This is an "
                + "orbit of period three, and the two choices on the axis k give two states with the same "
                + "record.",
                "The bound d >= 2 is needed for the second direction: for d = 1 the axes k and k + 1 "
                + "are the same."))));
}
