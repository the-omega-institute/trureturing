using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ObserverMemory.CellNetworks;

internal sealed class ReversalDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/ObserverMemory/CellNetworks/Reversal.";
    private static readonly LibraryNoteRef InvertibleAutomata =
        LibraryNoteRef.Create("D5/L/Computability/toffolimargolus1990invertible");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Running a network of cells backwards is the same as turning the private digits the other way. With "
        + "the original direction of turning and controls that are constant in time, some public histories "
        + "cannot be run backwards by any world.",
        H("Reversing time in a network of cells"),
        Blocks(
            Paragraph(
                Text("The axes of a cell are numbered by "),
                M(F.Id("k"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("Z")), Slash, F.Id("d")),
                Text(". For "),
                M(F.Id("d"), Sp, Geq, Sp, D(1)),
                Text(" there are "),
                M(F.Id("d")),
                Text(" axes, and for "),
                M(F.Id("d"), Eq, D(0)),
                Text(" there is one for every integer. The cell carries two public words "),
                M(F.Id("p")),
                Text(" and "),
                M(F.Id("n")),
                Text(", the previous one and the present one, with one bit on every axis, and a private word "),
                M(F.Id("u")),
                Text(" with one digit from "),
                M(OpenBrace, D(0), Comma, Sp, D(1), Comma, Sp, D(2), Comma, Sp, D(3), CloseBrace),
                Text(" on every axis. Bits are added modulo two, and digits are added bit by bit in binary, "
                    + "that is, by exclusive or.")),
            Paragraph(
                Text("In one tick of a cell the state "),
                M(Open, F.Id("p"), Comma, Sp, F.Id("n"), Comma, Sp, F.Id("u"), Close),
                Text(" becomes "),
                M(
                    Open, F.Id("n"), Comma, SemiSpace, F.Id("p"), Plus, Op("F"), Open, F.Id("n"), Comma, Sp,
                    F.Id("u"), Close, Plus, F.Id("E"), Comma, SemiSpace, Op("R"), Open, F.Id("u"), Plus, F.Id("c"),
                    Close, Close),
                Text(". Here "),
                M(Op("F"), Open, F.Id("n"), Comma, Sp, F.Id("u"), Close),
                Text(" is the output that the digits select from the present word, "),
                M(F.Id("E")),
                Text(" is the field, that is, the sum of the public words of the neighbours read through the "
                    + "couplings, "),
                M(F.Id("c")),
                Text(" is a control word, and "),
                M(Op("R")),
                Text(" turns every digit by "),
                M(D(0), Sp, Mapsto, Sp, D(1), Sp, Mapsto, Sp, D(3), Sp, Mapsto, Sp, D(0)),
                Text(", "),
                M(D(2), Sp, Mapsto, Sp, D(2)),
                Text(". All this is defined in "),
                Ref("D5/S3/ObserverMemory/CellNetworks/Symmetries"),
                Text(". The set of networks with the cells "),
                M(F.Id("V")),
                Text(" is written "),
                M(Op("Net"), Underscore, Grp(F.Id("d")), Open, F.Id("V"), Close),
                Text("; a network "),
                M(F.Id("N"), Eq, Open, F.Id("G"), Comma, Sp, F.Id("s"), Close),
                Text(" consists of a graph "),
                M(F.Id("G")),
                Text(" on "),
                M(F.Id("V")),
                Text(" and of the couplings "),
                M(F.Id("s"), Underscore, Grp(F.Id("ij"))),
                Text(" for neighbours "),
                M(F.Id("i"), Sp, Sim, Sp, F.Id("j")),
                Text(". A relabelling "),
                M(F.Id("g"), Eq, Open, Pi, Comma, Sp, Tau, Close),
                Text(" in "),
                M(Op("Rel"), Underscore, Grp(F.Id("d")), Open, F.Id("V"), Close),
                Text(" permutes the cells by "),
                M(Pi),
                Text(" and, at every cell "),
                M(F.Id("i")),
                Text(", the axes by "),
                M(Tau, Underscore, Grp(F.Id("i"))),
                Text(".")),
            Paragraph(
                Text("For a network "),
                M(F.Id("N")),
                Text(" and a public word "),
                M(Nu, Underscore, Grp(F.Id("j"))),
                Text(" at every cell "),
                M(F.Id("j")),
                Text(", the field at the cell "),
                M(F.Id("i")),
                Text(" is written "),
                M(Op("E"), Underscore, Grp(F.Id("N"), Comma, Sp, F.Id("i")), Open, Nu, Close),
                Text(". A world "),
                M(F.Id("W")),
                Text(" is a state for every cell. With a control word "),
                M(F.Id("c"), Underscore, Grp(F.Id("i"))),
                Text(" for every cell, one tick of the network is a map of worlds. It is written "),
                M(Op("tick"), Underscore, Grp(F.Id("N"), Comma, Sp, F.Id("S"), Comma, Sp, F.Id("c"))),
                Text(" if the private words turn by the permutation "),
                M(F.Id("S")),
                Text(", and "),
                M(Psi, Underscore, Grp(F.Id("N"), Comma, Sp, F.Id("c"))),
                Text(" if they turn by "),
                M(Op("R")),
                Text(" as above. A relabelling "),
                M(F.Id("g"), Eq, Open, Pi, Comma, Sp, Tau, Close),
                Text(" acts on public words by "),
                M(
                    Open, F.Id("g"), Nu, Close, Underscore, Grp(Pi, Open, F.Id("i"), Close), Eq, Tau, Underscore,
                    Grp(F.Id("i")), Nu, Underscore, Grp(F.Id("i"))),
                Text(", where "),
                M(Tau, Underscore, Grp(F.Id("i"))),
                Text(" moves the entry on the axis "),
                M(F.Id("k")),
                Text(" to the axis "),
                M(Tau, Underscore, Grp(F.Id("i")), Open, F.Id("k"), Close),
                Text(".")),
            Paragraph(
                Text("The tick can be undone. The first theorem says what the undone dynamics looks like. "
                    + "The remaining theorems ask whether an observer who sees only the public words can tell "
                    + "the direction of time.")),
            Definition("mirror", "The mirror map", MirrorFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The previous public word is replaced by the word that will follow the present one. "
                        + "In mechanics one reverses the velocities; here one exchanges the past and the "
                        + "future neighbour of the present word."))),
            Theorem("time_reversal", "Time reversal is the opposite turn", TimeReversalFormula(), AssessedProvenance.FromRepo(InvertibleAutomata),
                Paragraph(
                    Text("The word "),
                    M(Mathbf, Grp(D(1))),
                    Text(" has the digit "),
                    M(D(1)),
                    Text(" on every axis. The theorem holds for every graph, all couplings and all controls. "
                        + "After the mirror map, one tick backwards is one tick forwards of the same network "
                        + "in which the digits turn by the inverse permutation "),
                    M(D(0), Sp, Mapsto, Sp, D(3), Sp, Mapsto, Sp, D(1), Sp, Mapsto, Sp, D(0)),
                    Text(", "),
                    M(D(2), Sp, Mapsto, Sp, D(2)),
                    Text(", with transformed controls.")),
                Paragraph(
                    Text("Toffoli and Margolus call a bijection "),
                    M(Varphi),
                    Text(" of the states of an invertible system "),
                    M(F.Id("T")),
                    Text(" a time-reversal operator if "),
                    M(F.Id("T"), Caret, Grp(Minus, D(1)), Eq, Varphi, Caret, Grp(Minus, D(1)), F.Id("T"), Varphi),
                    Text(". The mirror map has this form, except that the system on the right side is "
                        + "another one: its digits turn the other way.")),
                Paragraph(
                    Text("The identity behind the controls is "),
                    M(
                        Op("rot"), Caret, Grp(Minus, D(1)), Open, F.Id("a"), Close, Plus, F.Id("b"), Eq, Op("rot"),
                        Caret, Grp(Minus, D(1)), Open, F.Id("a"), Plus, Op("rot"), Open, F.Id("b"), Close, Plus, D(1),
                        Close),
                    Text(" for digits "),
                    M(F.Id("a")),
                    Text(" and "),
                    M(F.Id("b")),
                    Text(". It holds because the turn is an affine map over "),
                    M(Mathbb, Grp(F.Id("Z")), Slash, D(2)),
                    Text("."))),
            Paragraph(
                Text("So the only trace of the direction of time is the direction in which the private "
                    + "digits turn. Can the public words alone show it?")),
            Definition("history", "Public histories", HistoryFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The control is constant in time, and "),
                    M(Op("n"), Open, F.Id("p"), Comma, Sp, F.Id("n"), Comma, Sp, F.Id("u"), Close, Eq, F.Id("n")),
                    Text(" is the present public word. The history records the present words of all cells at "
                        + "all times "),
                    M(F.Id("t"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("Z"))),
                    Text("."))),
            Definition("turnBy", "The turn under a control", TurnByFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("This is what happens to the private word in one tick."))),
            Theorem("reversed_history_iff", "The fields drop out", ReversedHistoryIffFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The reversed history of "),
                    M(F.Id("W")),
                    Text(" is the history of some world under the controls "),
                    M(F.Id("c"), Apos),
                    Text(" exactly if every cell has a private word "),
                    M(F.Id("v")),
                    Text(" that produces the same outputs while it turns against the original one. The "
                        + "fields do not occur in this condition, so it can be checked cell by cell once the "
                        + "history is known.")),
                Paragraph(
                    Text("The reason is the symmetry of the rule in past and future: "),
                    M(
                        Op("h"), Open, F.Id("t"), Plus, D(1), Close, Plus, Op("h"), Open, F.Id("t"), Minus, D(1),
                        Close),
                    Text(" is the sum of the output and the field at the time "),
                    M(F.Id("t")),
                    Text(", and the field depends only on "),
                    M(Op("h"), Open, F.Id("t"), Close),
                    Text("."))),
            Definition("zeroWorld", "The all-zero world", ZeroWorldFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("All bits and all digits are zero."))),
            Theorem("no_reversed_history", "A history that cannot be reversed", NoReversedHistoryFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("Take the all-zero world of "),
                    M(F.Id("N")),
                    Text(" under the control zero and play its public history backwards. No world of "),
                    M(F.Id("N")),
                    Text(" shows this, under any control that is constant in time. It does not help to "
                        + "permute the cells and, at every cell, the axes arbitrarily, and it does not help "
                        + "to let another network "),
                    M(F.Id("N"), Apos),
                    Text(" on the same cells try.")),
                Paragraph(
                    Text("The proof looks at a cell "),
                    M(F.Id("i")),
                    Text(", at its image "),
                    M(F.Id("i"), Apos, Eq, Pi, Open, F.Id("i"), Close),
                    Text(" and at one axis. The public words of the all-zero world are the same on all axes. "
                        + "At the times "),
                    M(Minus, D(1), Comma, Sp, D(0), Comma, Sp, D(1)),
                    Text(" they are zero, at the times "),
                    M(Minus, D(2)),
                    Text(" and "),
                    M(D(2)),
                    Text(" all bits are one, and at the times "),
                    M(D(3)),
                    Text(" and "),
                    M(Minus, D(3)),
                    Text(" they are the parity of the number of neighbours and its complement. Let "),
                    M(F.Id("a"), Underscore, Grp(F.Id("s"))),
                    Text(" be the digit of a supposed world at "),
                    M(F.Id("i"), Apos),
                    Text(" and at the time "),
                    M(F.Id("s")),
                    Text(". For every "),
                    M(F.Id("s")),
                    Text(" the output of "),
                    M(F.Id("a"), Underscore, Grp(Minus, F.Id("s"))),
                    Text(" on the word at the time "),
                    M(F.Id("s")),
                    Text(", plus the field that "),
                    M(F.Id("i"), Apos),
                    Text(" sees, has to equal the output and the field in the original world.")),
                Paragraph(
                    Text("At the times "),
                    M(Minus, D(1), Comma, Sp, D(0), Comma, Sp, D(1)),
                    Text(" all fields vanish, and the outputs leave only "),
                    M(
                        Open, F.Id("a"), Underscore, Grp(Minus, D(1)), Comma, Sp, F.Id("a"), Underscore, Grp(D(0)),
                        Comma, Sp, F.Id("a"), Underscore, Grp(D(1)), Close, Eq, Open, D(3), Comma, Sp, D(0), Comma,
                        Sp, D(1), Close),
                    Text(" and "),
                    M(Open, D(1), Comma, Sp, D(2), Comma, Sp, D(3), Close),
                    Text(". Let "),
                    M(F.Id("x")),
                    Text(" be the parity of the number of neighbours of "),
                    M(F.Id("i")),
                    Text(" in "),
                    M(F.Id("N")),
                    Text(" and "),
                    M(F.Id("y")),
                    Text(" that of "),
                    M(F.Id("i"), Apos),
                    Text(" in "),
                    M(F.Id("N"), Apos),
                    Text(". In the first case the time "),
                    M(D(2)),
                    Text(" requires "),
                    M(F.Id("x"), Sp, Neq, Sp, F.Id("y")),
                    Text(", while the times "),
                    M(D(3)),
                    Text(" and "),
                    M(Minus, D(3)),
                    Text(" together require "),
                    M(F.Id("x"), Eq, F.Id("y")),
                    Text(". In the second case it is the other way round. So there is no such digit."))),
            Paragraph(
                Text("The constant control matters. If the control may change from tick to tick and may be "
                    + "adapted to the history, there is no obstruction at all.")),
            Theorem("exists_controls", "Varying controls produce every sequence", ExistsControlsFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("Every sequence of public words, in particular every reversed history, is the "
                        + "public side of some trajectory. The digits "),
                    M(D(0)),
                    Text(" and "),
                    M(D(1)),
                    Text(" give the constant outputs "),
                    M(D(0)),
                    Text(" and "),
                    M(D(1)),
                    Text(", so a private word of these digits produces any required output, and the control "
                        + "can set the next private word freely."))),
            Paragraph(
                Text("The controls in the last theorem depend on the sequence. One schedule of controls that "
                    + "serves all worlds does not exist.")),
            Theorem("no_uniform_reversal", "No schedule of controls reverses all worlds", NoUniformReversalFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("Fix a schedule "),
                    M(F.Id("c")),
                    Text(" of controls for the forward direction, a schedule "),
                    M(F.Id("c"), Apos),
                    Text(" that is meant to show the reversed histories, and any relabelling "),
                    M(F.Id("g")),
                    Text(" of the cells and axes. Then some trajectory of "),
                    M(F.Id("N")),
                    Text(" under "),
                    M(F.Id("c")),
                    Text(" has a reversed public history that no trajectory of "),
                    M(F.Id("N")),
                    Text(" under "),
                    M(F.Id("c"), Apos),
                    Text(" shows, and no trajectory of any other network "),
                    M(F.Id("N"), Apos),
                    Text(" on the same cells either.")),
                Paragraph(
                    Text("The proof looks at one axis of one cell. At the time "),
                    M(D(0)),
                    Text(" all present words consist of zeros and all previous words of ones, and the "
                        + "private digit is left open. The words at the times from "),
                    M(Minus, D(2)),
                    Text(" to "),
                    M(D(1)),
                    Text(" then have to satisfy a small system of equations. For every choice of the two "
                        + "control digits that occur and of the parities of the two numbers of neighbours, "
                        + "some private digit violates it."))))));

    private static DocumentBlock Theorem(
        string name, string title, Formula formula, AssessedProvenance provenance, params DocumentBlock[] text) =>
        Describe.Lean(DescribeId.Create(Slug(name)), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.FromAuthor(formula), provenance, Blocks(text), DescribeRole.Theorem);

    private static DocumentBlock Definition(
        string name, string title, Formula formula, AssessedProvenance provenance, params DocumentBlock[] text) =>
        Describe.Lean(DescribeId.Create(Slug(name)), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.FromAuthor(formula), provenance, Blocks(text), DescribeRole.Definition);

    private static Inline M(params Formula[] items) => Math(In(Seq(items)));

    private static Formula Rows(params Formula[] rows) => Disp(new Formula.Aligned([.. rows]));

    private static Formula Row(params Formula[] items) => Seq(Amp, Seq(items));

    private static Formula Op(string name) => Seq(Operatorname, Grp(F.Id(name)));

    private static string Slug(string name) =>
        "cell-network-reversal-" + name.Replace('_', '-').Replace('.', '-').ToLowerInvariant();

    private static Formula MirrorFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("d"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Open, F.Id("V"), Sp, Colon, Sp,
            Op("Type"), Close, Open, F.Id("N"), Sp, Colon, Sp, Op("Net"), Underscore, Grp(F.Id("d")), Open, F.Id("V"),
            Close, Close, Open, F.Id("p"), Comma, Sp, F.Id("n"), Sp, Colon, Sp, F.Id("V"), Sp, To, Sp, Op("Bits"),
            Underscore, Grp(F.Id("d")), Close, Open, F.Id("u"), Sp, Colon, Sp, F.Id("V"), Sp, To, Sp, Op("Word"),
            Underscore, Grp(F.Id("d")), Close, Open, F.Id("i"), Sp, Colon, Sp, F.Id("V"), Close, Comma),
        Row(
            Quad, Sp, Op("M"), Open, Open, F.Id("p"), Underscore, Grp(F.Id("j")), Comma, Sp, F.Id("n"), Underscore,
            Grp(F.Id("j")), Comma, Sp, F.Id("u"), Underscore, Grp(F.Id("j")), Close, Underscore, Grp(F.Id("j"), Sp,
            InMacro, Sp, F.Id("V")), Close, Underscore, Grp(F.Id("i")), Eq, Open, F.Id("p"), Underscore,
            Grp(F.Id("i")), Plus, Op("F"), Open, F.Id("n"), Underscore, Grp(F.Id("i")), Comma, Sp, F.Id("u"),
            Underscore, Grp(F.Id("i")), Close, Plus, Op("E"), Underscore, Grp(F.Id("N"), Comma, Sp, F.Id("i")), Open,
            F.Id("n"), Close, Comma, SemiSpace, F.Id("n"), Underscore, Grp(F.Id("i")), Comma, SemiSpace, F.Id("u"),
            Underscore, Grp(F.Id("i")), Close));

    private static Formula TimeReversalFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("d"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Open, F.Id("V"), Sp, Colon, Sp,
            Op("Type"), Close, Open, F.Id("N"), Sp, Colon, Sp, Op("Net"), Underscore, Grp(F.Id("d")), Open, F.Id("V"),
            Close, Close, Open, F.Id("c"), Sp, Colon, Sp, F.Id("V"), Sp, To, Sp, Op("Word"), Underscore,
            Grp(F.Id("d")), Close, Comma),
        Row(
            Quad, Sp, Open, Forall, Sp, Open, F.Id("W"), Sp, Colon, Sp, F.Id("V"), Sp, To, Sp, Op("Cell"), Underscore,
            Grp(F.Id("d")), Close, Comma, SemiSpace, Op("M"), Open, Op("M"), Open, F.Id("W"), Close, Close, Eq,
            F.Id("W"), Close),
        Row(
            Quad, Sp, Land, Sp, Forall, Sp, Open, F.Id("W"), Sp, Colon, Sp, F.Id("V"), Sp, To, Sp, Op("Cell"),
            Underscore, Grp(F.Id("d")), Close, Comma, SemiSpace, Op("M"), Open, Psi, Underscore, Grp(F.Id("N"), Comma,
            Sp, F.Id("c")), Caret, Grp(Minus, D(1)), Open, Op("M"), Open, F.Id("W"), Close, Close, Close, Eq,
            Op("tick"), Underscore, Grp(F.Id("N"), Comma, Sp, Op("R"), Caret, Grp(Minus, D(1)), Comma, Sp, F.Id("c"),
            Caret, Grp(Star)), Open, F.Id("W"), Close),
        Row(
            Quad, Sp, Quad, Sp, Op("where"), SemiSpace, Forall, Sp, Open, F.Id("i"), Sp, Colon, Sp, F.Id("V"), Close,
            Comma, SemiSpace, F.Id("c"), Underscore, Grp(F.Id("i")), Caret, Grp(Star), Eq, Op("R"), Open, F.Id("c"),
            Underscore, Grp(F.Id("i")), Close, Plus, Mathbf, Grp(D(1))));

    private static Formula HistoryFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("d"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Open, F.Id("V"), Sp, Colon, Sp,
            Op("Type"), Close, Open, F.Id("N"), Sp, Colon, Sp, Op("Net"), Underscore, Grp(F.Id("d")), Open, F.Id("V"),
            Close, Close, Open, F.Id("c"), Sp, Colon, Sp, F.Id("V"), Sp, To, Sp, Op("Word"), Underscore,
            Grp(F.Id("d")), Close, Open, F.Id("W"), Sp, Colon, Sp, F.Id("V"), Sp, To, Sp, Op("Cell"), Underscore,
            Grp(F.Id("d")), Close, Open, F.Id("t"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Close, Open, F.Id("i"), Sp,
            Colon, Sp, F.Id("V"), Close, Comma),
        Row(
            Quad, Sp, Op("h"), Underscore, Grp(F.Id("N"), Comma, Sp, F.Id("c"), Comma, Sp, F.Id("W")), Open,
            F.Id("t"), Close, Underscore, Grp(F.Id("i")), Eq, Op("n"), Open, Psi, Underscore, Grp(F.Id("N"), Comma,
            Sp, F.Id("c")), Caret, Grp(F.Id("t")), Open, F.Id("W"), Close, Underscore, Grp(F.Id("i")), Close));

    private static Formula TurnByFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("d"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Open, Delta, Comma, Sp,
            F.Id("u"), Sp, Colon, Sp, Op("Word"), Underscore, Grp(F.Id("d")), Close, Comma, SemiSpace, Op("R"),
            Underscore, Grp(Delta), Open, F.Id("u"), Close, Eq, Op("R"), Open, F.Id("u"), Plus, Delta, Close));

    private static Formula ReversedHistoryIffFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("d"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Open, F.Id("V"), Sp, Colon, Sp,
            Op("Type"), Close, Open, F.Id("N"), Sp, Colon, Sp, Op("Net"), Underscore, Grp(F.Id("d")), Open, F.Id("V"),
            Close, Close, Open, F.Id("c"), Comma, Sp, F.Id("c"), Apos, Sp, Colon, Sp, F.Id("V"), Sp, To, Sp,
            Op("Word"), Underscore, Grp(F.Id("d")), Close, Open, F.Id("W"), Sp, Colon, Sp, F.Id("V"), Sp, To, Sp,
            Op("Cell"), Underscore, Grp(F.Id("d")), Close, Comma),
        Row(
            Quad, Sp, Open, Open, Exists, Sp, Open, F.Id("W"), Apos, Sp, Colon, Sp, F.Id("V"), Sp, To, Sp, Op("Cell"),
            Underscore, Grp(F.Id("d")), Close, Comma, SemiSpace, Forall, Sp, Open, F.Id("t"), Sp, Colon, Sp, Mathbb,
            Grp(F.Id("Z")), Close, Comma, SemiSpace, Op("h"), Underscore, Grp(F.Id("N"), Comma, Sp, F.Id("c"), Apos,
            Comma, Sp, F.Id("W"), Apos), Open, F.Id("t"), Close, Eq, Op("h"), Underscore, Grp(F.Id("N"), Comma, Sp,
            F.Id("c"), Comma, Sp, F.Id("W")), Open, Minus, F.Id("t"), Close, Close, Sp, Leftrightarrow),
        Row(
            Quad, Sp, Forall, Sp, Open, F.Id("i"), Sp, Colon, Sp, F.Id("V"), Close, Comma, SemiSpace, Exists, Sp,
            Open, F.Id("v"), Sp, Colon, Sp, Op("Word"), Underscore, Grp(F.Id("d")), Close, Comma, SemiSpace, Forall,
            Sp, Open, F.Id("s"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Close, Comma),
        Row(
            Quad, Sp, Quad, Sp, Op("F"), Open, Op("h"), Underscore, Grp(F.Id("N"), Comma, Sp, F.Id("c"), Comma, Sp,
            F.Id("W")), Open, F.Id("s"), Close, Underscore, Grp(F.Id("i")), Comma, Sp, Op("R"), Underscore,
            Grp(F.Id("c"), Underscore, Grp(F.Id("i")), Apos), Caret, Grp(Minus, F.Id("s")), Open, F.Id("v"), Close,
            Close, Eq, Op("F"), Open, Op("h"), Underscore, Grp(F.Id("N"), Comma, Sp, F.Id("c"), Comma, Sp, F.Id("W")),
            Open, F.Id("s"), Close, Underscore, Grp(F.Id("i")), Comma, Sp, Op("R"), Underscore, Grp(F.Id("c"),
            Underscore, Grp(F.Id("i"))), Caret, Grp(F.Id("s")), Open, Op("u"), Open, F.Id("W"), Underscore,
            Grp(F.Id("i")), Close, Close, Close, Close));

    private static Formula ZeroWorldFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("d"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Open, F.Id("V"), Sp, Colon, Sp,
            Op("Type"), Close, Open, F.Id("i"), Sp, Colon, Sp, F.Id("V"), Close, Comma, SemiSpace, Open, F.Id("W"),
            Underscore, Grp(D(0)), Close, Underscore, Grp(F.Id("i")), Eq, Open, D(0), Comma, Sp, D(0), Comma, Sp,
            D(0), Close));

    private static Formula NoReversedHistoryFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("d"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Open, F.Id("V"), Sp, Colon, Sp,
            Op("Type"), Close, Open, F.Id("N"), Comma, Sp, F.Id("N"), Apos, Sp, Colon, Sp, Op("Net"), Underscore,
            Grp(F.Id("d")), Open, F.Id("V"), Close, Close, Comma, SemiSpace, F.Id("V"), Sp, Neq, Sp, Varnothing, Sp,
            Rightarrow),
        Row(
            Quad, Sp, Forall, Sp, Open, F.Id("g"), Sp, Colon, Sp, Op("Rel"), Underscore, Grp(F.Id("d")), Open,
            F.Id("V"), Close, Close, Open, F.Id("c"), Sp, Colon, Sp, F.Id("V"), Sp, To, Sp, Op("Word"), Underscore,
            Grp(F.Id("d")), Close, Open, F.Id("W"), Sp, Colon, Sp, F.Id("V"), Sp, To, Sp, Op("Cell"), Underscore,
            Grp(F.Id("d")), Close, Comma),
        Row(
            Quad, Sp, Quad, Sp, Exists, Sp, Open, F.Id("t"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Close, Comma,
            SemiSpace, Op("h"), Underscore, Grp(F.Id("N"), Apos, Comma, Sp, F.Id("c"), Comma, Sp, F.Id("W")), Open,
            F.Id("t"), Close, Sp, Neq, Sp, F.Id("g"), Sp, Op("h"), Underscore, Grp(F.Id("N"), Comma, Sp, D(0), Comma,
            Sp, F.Id("W"), Underscore, Grp(D(0))), Open, Minus, F.Id("t"), Close));

    private static Formula ExistsControlsFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("d"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Open, F.Id("V"), Sp, Colon, Sp,
            Op("Type"), Close, Open, F.Id("N"), Sp, Colon, Sp, Op("Net"), Underscore, Grp(F.Id("d")), Open, F.Id("V"),
            Close, Close, Open, Nu, Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Sp, To, Sp, F.Id("V"), Sp, To, Sp,
            Op("Bits"), Underscore, Grp(F.Id("d")), Close, Comma),
        Row(
            Quad, Sp, Exists, Sp, Open, F.Id("c"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Sp, To, Sp, F.Id("V"), Sp,
            To, Sp, Op("Word"), Underscore, Grp(F.Id("d")), Close, Open, F.Id("X"), Sp, Colon, Sp, Mathbb,
            Grp(F.Id("Z")), Sp, To, Sp, F.Id("V"), Sp, To, Sp, Op("Cell"), Underscore, Grp(F.Id("d")), Close, Comma),
        Row(
            Quad, Sp, Quad, Sp, Open, Forall, Sp, Open, F.Id("t"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Close,
            Comma, SemiSpace, F.Id("X"), Open, F.Id("t"), Plus, D(1), Close, Eq, Psi, Underscore, Grp(F.Id("N"),
            Comma, Sp, F.Id("c"), Open, F.Id("t"), Close), Open, F.Id("X"), Open, F.Id("t"), Close, Close, Close, Sp,
            Land, Sp, Forall, Sp, Open, F.Id("t"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Close, Open, F.Id("i"), Sp,
            Colon, Sp, F.Id("V"), Close, Comma, SemiSpace, Op("n"), Open, F.Id("X"), Open, F.Id("t"), Close,
            Underscore, Grp(F.Id("i")), Close, Eq, Nu, Open, F.Id("t"), Close, Underscore, Grp(F.Id("i"))));

    private static Formula NoUniformReversalFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("d"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Open, F.Id("V"), Sp, Colon, Sp,
            Op("Type"), Close, Open, F.Id("N"), Comma, Sp, F.Id("N"), Apos, Sp, Colon, Sp, Op("Net"), Underscore,
            Grp(F.Id("d")), Open, F.Id("V"), Close, Close, Comma, SemiSpace, F.Id("V"), Sp, Neq, Sp, Varnothing, Sp,
            Rightarrow, Sp, Forall, Sp, Open, F.Id("g"), Sp, Colon, Sp, Op("Rel"), Underscore, Grp(F.Id("d")), Open,
            F.Id("V"), Close, Close, Open, F.Id("c"), Comma, Sp, F.Id("c"), Apos, Sp, Colon, Sp, Mathbb,
            Grp(F.Id("Z")), Sp, To, Sp, F.Id("V"), Sp, To, Sp, Op("Word"), Underscore, Grp(F.Id("d")), Close, Comma),
        Row(
            Quad, Sp, Exists, Sp, Open, F.Id("X"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Sp, To, Sp, F.Id("V"), Sp,
            To, Sp, Op("Cell"), Underscore, Grp(F.Id("d")), Close, Comma, SemiSpace, Open, Forall, Sp, Open,
            F.Id("t"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Close, Comma, SemiSpace, F.Id("X"), Open, F.Id("t"),
            Plus, D(1), Close, Eq, Psi, Underscore, Grp(F.Id("N"), Comma, Sp, F.Id("c"), Open, F.Id("t"), Close),
            Open, F.Id("X"), Open, F.Id("t"), Close, Close, Close),
        Row(
            Quad, Sp, Land, Sp, Forall, Sp, Open, F.Id("Y"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Sp, To, Sp,
            F.Id("V"), Sp, To, Sp, Op("Cell"), Underscore, Grp(F.Id("d")), Close, Comma, SemiSpace, Open, Forall, Sp,
            Open, F.Id("t"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Close, Comma, SemiSpace, F.Id("Y"), Open,
            F.Id("t"), Plus, D(1), Close, Eq, Psi, Underscore, Grp(F.Id("N"), Apos, Comma, Sp, F.Id("c"), Apos, Open,
            F.Id("t"), Close), Open, F.Id("Y"), Open, F.Id("t"), Close, Close, Close, Sp, Rightarrow),
        Row(
            Quad, Sp, Quad, Sp, Exists, Sp, Open, F.Id("t"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Close, Comma,
            SemiSpace, Op("n"), Open, F.Id("Y"), Open, F.Id("t"), Close, Close, Sp, Neq, Sp, F.Id("g"), Sp, Op("n"),
            Open, F.Id("X"), Open, Minus, F.Id("t"), Close, Close));
}
