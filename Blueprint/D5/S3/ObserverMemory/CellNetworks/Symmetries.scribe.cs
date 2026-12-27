using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ObserverMemory.CellNetworks;

internal sealed class SymmetriesDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/ObserverMemory/CellNetworks/Symmetries.";
    private static readonly LibraryNoteRef InvertibleAutomata =
        LibraryNoteRef.Create("D5/L/Computability/toffolimargolus1990invertible");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A network of reversible cells is preserved by a relabelling of cells and axes exactly if the axes "
        + "are turned cyclically, neighbours stay neighbours and all couplings are matched. Isomorphic "
        + "networks have corresponding symmetries.",
        H("Networks of reversible cells and their relabellings"),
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
                Text("In one tick the present public word becomes the previous one. The new present word is "
                    + "the old previous word, plus an output that the private digits select from the present "
                    + "word, plus a field from outside. The private word turns by a fixed permutation of the "
                    + "digits after a control word has been added to it.")),
            Paragraph(
                Text("Rules of the form \"next equals a function of the present minus the previous\" are "
                    + "invertible for every function. This is the standard construction of invertible "
                    + "second-order cellular automata, described by Toffoli and Margolus. Here the function "
                    + "changes from tick to tick, because the private word turns.")),
            Paragraph(
                Text("In a network the cells are the vertices of a graph. A cell reads the present public "
                    + "words of its neighbours, each through a permutation of the axes that belongs to the "
                    + "pair of cells, and adds them up. This sum is its field.")),
            Paragraph(
                Text("The question is which changes of names leave the dynamics unchanged. A relabelling may "
                    + "permute the cells and may, at every cell separately, permute the axes. The first "
                    + "theorem of this page answers the question for every network. The second one says that "
                    + "the answer does not depend on the names of the cells.")),
            Definition("Bits", "Public words", BitsFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("One bit on every axis. For "),
                    M(F.Id("d"), Eq, D(3)),
                    Text(" there are the three axes "),
                    M(D(0)),
                    Text(", "),
                    M(D(1)),
                    Text(", "),
                    M(D(2)),
                    Text(". The value "),
                    M(F.Id("d"), Eq, D(0)),
                    Text(" gives one axis for every integer."))),
            Definition("Digit", "Private digits", DigitFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The pair "),
                    M(Open, F.Id("a"), Comma, Sp, F.Id("b"), Close),
                    Text(" stands for the digit "),
                    M(F.Id("a"), Plus, D(2), F.Id("b")),
                    Text(". Addition of pairs is the exclusive or of the digits."))),
            Definition("Word", "Private words", WordFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("One digit on every axis."))),
            Definition("door", "The door of a digit", DoorFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("Each digit selects one function of two bits: the constants "),
                    M(D(0)),
                    Text(" and "),
                    M(D(1)),
                    Text(", the first bit, and the NAND of the two bits."))),
            Definition("rot", "The turn of a digit", RotFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("Three digits are moved in a cycle and the digit "),
                    M(D(2)),
                    Text(" is fixed."))),
            Definition("doors", "The output of a cell", DoorsFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The axis "),
                    M(F.Id("k")),
                    Text(" applies the door of its own digit to the bits on the next two axes. The axes "
                        + "therefore are not interchangeable: the output depends on their cyclic order."))),
            Definition("turn", "The turn of a private word", TurnFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("All digits are turned at once."))),
            Definition("Cell", "The states of a cell", CellStateFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("A state is a triple "),
                    M(Open, F.Id("p"), Comma, Sp, F.Id("n"), Comma, Sp, F.Id("u"), Close),
                    Text(" of the previous public word, the present public word and the private word."))),
            Definition("cell", "One tick of a cell", CellFormula(), AssessedProvenance.FromRepo(InvertibleAutomata),
                Paragraph(
                    Text("The permutation "),
                    M(F.Id("S")),
                    Text(" is the turn "),
                    M(Op("R")),
                    Text(" in the networks below. Leaving it open makes it possible to speak of the network "
                        + "whose digits turn the other way. The map is a bijection of the states: from the "
                        + "new state one reads off "),
                    M(F.Id("n")),
                    Text(", then "),
                    M(F.Id("u")),
                    Text(", and then "),
                    M(F.Id("p")),
                    Text("."))),
            Definition("permute", "Moving the axes", PermuteFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The entry on the axis "),
                    M(F.Id("k")),
                    Text(" moves to the axis "),
                    M(Tau, Open, F.Id("k"), Close),
                    Text(". This applies to words of bits and to words of digits."))),
            Definition("permuteCell", "Moving the axes of a state", PermuteCellFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The three words are moved together."))),
            Definition("rotation", "Cyclic rotations of the axes", RotationFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("These permutations keep the cyclic order of the axes."))),
            Definition("Network", "Networks", NetworkFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("A network consists of a simple graph "),
                    M(F.Id("G")),
                    Text(" on the set "),
                    M(F.Id("V")),
                    Text(" of cells, in which every cell has finitely many neighbours, and of couplings: for "
                        + "every ordered pair of neighbours "),
                    M(Open, F.Id("i"), Comma, Sp, F.Id("j"), Close),
                    Text(" a permutation "),
                    M(F.Id("s"), Underscore, Grp(F.Id("ij"))),
                    Text(" of the axes. The cell "),
                    M(F.Id("i")),
                    Text(" reads the public word of the cell "),
                    M(F.Id("j")),
                    Text(" through "),
                    M(F.Id("s"), Underscore, Grp(F.Id("ij"))),
                    Text(". The permutations "),
                    M(F.Id("s"), Underscore, Grp(F.Id("ij"))),
                    Text(" and "),
                    M(F.Id("s"), Underscore, Grp(F.Id("ji"))),
                    Text(" may be unrelated. The set "),
                    M(F.Id("V")),
                    Text(" may be infinite. The values "),
                    M(F.Id("s"), Underscore, Grp(F.Id("ij"))),
                    Text(" for cells that are not neighbours are never used."))),
            Paragraph(
                Text("The field at the cell "),
                M(F.Id("i")),
                Text(" is the following sum over the neighbours "),
                M(F.Id("j")),
                Text(" of "),
                M(F.Id("i")),
                Text(". Every public word is read through its coupling, and the sum is taken modulo two on "
                    + "every axis.")),
            new DocumentBlock.DisplayFormula(Rows(
                Row(
                    Forall, Sp, Open, F.Id("d"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Open, F.Id("V"), Sp,
                    Colon, Sp, Op("Type"), Close, Open, F.Id("N"), Sp, Colon, Sp, Op("Net"), Underscore,
                    Grp(F.Id("d")), Open, F.Id("V"), Close, Close, Open, Nu, Sp, Colon, Sp, F.Id("V"), Sp, To, Sp,
                    Op("Bits"), Underscore, Grp(F.Id("d")), Close, Open, F.Id("i"), Sp, Colon, Sp, F.Id("V"), Close,
                    Comma, SemiSpace, Op("E"), Underscore, Grp(F.Id("N"), Comma, Sp, F.Id("i")), Open, Nu, Close, Eq,
                    Sum, Underscore, Grp(F.Id("j"), Sp, Sim, Sp, F.Id("i")), Sp, F.Id("s"), Underscore,
                    Grp(F.Id("ij")), Sp, Nu, Underscore, Grp(F.Id("j"))))),
            Paragraph(
                Text("A world "),
                M(F.Id("W")),
                Text(" is a state "),
                M(F.Id("W"), Underscore, Grp(F.Id("i"))),
                Text(" for every cell. Its entries are written "),
                M(Op("p"), Open, F.Id("W"), Underscore, Grp(F.Id("i")), Close),
                Text(", "),
                M(Op("n"), Open, F.Id("W"), Underscore, Grp(F.Id("i")), Close),
                Text(" and "),
                M(Op("u"), Open, F.Id("W"), Underscore, Grp(F.Id("i")), Close),
                Text(". The control "),
                M(F.Id("c")),
                Text(" assigns a control word to every cell. In one tick of the network all cells act at the "
                    + "same time and use the present public words of their neighbours.")),
            new DocumentBlock.DisplayFormula(Rows(
                Row(
                    Forall, Sp, Open, F.Id("d"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Open, F.Id("V"), Sp,
                    Colon, Sp, Op("Type"), Close, Open, F.Id("N"), Sp, Colon, Sp, Op("Net"), Underscore,
                    Grp(F.Id("d")), Open, F.Id("V"), Close, Close, Open, F.Id("S"), Sp, Colon, Sp, Op("Perm"), Open,
                    Op("Word"), Underscore, Grp(F.Id("d")), Close, Close, Open, F.Id("c"), Sp, Colon, Sp, F.Id("V"),
                    Sp, To, Sp, Op("Word"), Underscore, Grp(F.Id("d")), Close, Comma),
                Row(
                    Forall, Sp, Open, F.Id("W"), Sp, Colon, Sp, F.Id("V"), Sp, To, Sp, Op("Cell"), Underscore,
                    Grp(F.Id("d")), Close, Open, Nu, Sp, Colon, Sp, F.Id("V"), Sp, To, Sp, Op("Bits"), Underscore,
                    Grp(F.Id("d")), Close, Comma),
                Row(
                    Quad, Sp, Open, Forall, Sp, Open, F.Id("j"), Sp, Colon, Sp, F.Id("V"), Close, Comma, SemiSpace,
                    Nu, Underscore, Grp(F.Id("j")), Eq, Op("n"), Open, F.Id("W"), Underscore, Grp(F.Id("j")), Close,
                    Close, Sp, Rightarrow, Sp, Forall, Sp, Open, F.Id("i"), Sp, Colon, Sp, F.Id("V"), Close, Comma,
                    SemiSpace, Op("tick"), Underscore, Grp(F.Id("N"), Comma, Sp, F.Id("S"), Comma, Sp, F.Id("c")),
                    Open, F.Id("W"), Close, Underscore, Grp(F.Id("i")), Eq, Phi, Underscore, Grp(F.Id("S"), Comma, Sp,
                    Op("E"), Underscore, Grp(F.Id("N"), Comma, Sp, F.Id("i")), Open, Nu, Close, Comma, Sp, F.Id("c"),
                    Underscore, Grp(F.Id("i"))), Open, F.Id("W"), Underscore, Grp(F.Id("i")), Close))),
            Paragraph(
                Text("The tick is a bijection of the worlds, because the present words that enter the field "
                    + "are still visible after the tick, as the previous words.")),
            Paragraph(
                Text("With the ordinary turn "),
                M(Op("R")),
                Text(" of the digits this is the dynamics of the network under the controls "),
                M(F.Id("c")),
                Text(".")),
            new DocumentBlock.DisplayFormula(Rows(
                Row(
                    Forall, Sp, Open, F.Id("d"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Open, F.Id("V"), Sp,
                    Colon, Sp, Op("Type"), Close, Open, F.Id("N"), Sp, Colon, Sp, Op("Net"), Underscore,
                    Grp(F.Id("d")), Open, F.Id("V"), Close, Close, Open, F.Id("c"), Sp, Colon, Sp, F.Id("V"), Sp, To,
                    Sp, Op("Word"), Underscore, Grp(F.Id("d")), Close, Comma, SemiSpace, Psi, Underscore,
                    Grp(F.Id("N"), Comma, Sp, F.Id("c")), Eq, Op("tick"), Underscore, Grp(F.Id("N"), Comma, Sp,
                    Op("R"), Comma, Sp, F.Id("c"))))),
            Definition("Relabelling", "Relabellings", RelabellingFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("A relabelling moves the cell "),
                    M(F.Id("i")),
                    Text(" to the place "),
                    M(Pi, Open, F.Id("i"), Close),
                    Text(" and permutes its axes by "),
                    M(Tau, Underscore, Grp(F.Id("i"))),
                    Text(". Relabellings are composed one after the other, "),
                    M(
                        Open, Pi, Comma, Sp, Tau, Close, Open, Pi, Apos, Comma, Sp, Tau, Apos, Close, Eq, Open, Pi,
                        Pi, Apos, Comma, Sp, F.Id("i"), Sp, Mapsto, Sp, Tau, Underscore, Grp(Pi, Apos, Open,
                        F.Id("i"), Close), Tau, Underscore, Grp(F.Id("i")), Apos, Close),
                    Text(", and form a group."))),
            Paragraph(
                Text("A relabelling acts on worlds. The state of the cell "),
                M(F.Id("i")),
                Text(" appears at the place "),
                M(Pi, Open, F.Id("i"), Close),
                Text(" with its axes permuted.")),
            new DocumentBlock.DisplayFormula(Rows(
                Row(
                    Forall, Sp, Open, F.Id("d"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Open, F.Id("V"), Sp,
                    Colon, Sp, Op("Type"), Close, Open, F.Id("g"), Eq, Open, Pi, Comma, Sp, Tau, Close, Sp, Colon, Sp,
                    Op("Rel"), Underscore, Grp(F.Id("d")), Open, F.Id("V"), Close, Close, Open, F.Id("W"), Sp, Colon,
                    Sp, F.Id("V"), Sp, To, Sp, Op("Cell"), Underscore, Grp(F.Id("d")), Close, Open, F.Id("i"), Sp,
                    Colon, Sp, F.Id("V"), Close, Comma, SemiSpace, Open, F.Id("gW"), Close, Underscore, Grp(Pi, Open,
                    F.Id("i"), Close), Eq, Tau, Underscore, Grp(F.Id("i")), Sp, F.Id("W"), Underscore, Grp(F.Id("i"))))),
            Paragraph(
                Text("Controls, and public words of all cells, are relabelled in the same way.")),
            new DocumentBlock.DisplayFormula(Rows(
                Row(
                    Forall, Sp, Open, F.Id("d"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Open, F.Id("V"), Sp,
                    Colon, Sp, Op("Type"), Close, Open, F.Id("g"), Eq, Open, Pi, Comma, Sp, Tau, Close, Sp, Colon, Sp,
                    Op("Rel"), Underscore, Grp(F.Id("d")), Open, F.Id("V"), Close, Close, Open, F.Id("A"), Sp, Colon,
                    Sp, Op("Type"), Close, Open, F.Id("c"), Sp, Colon, Sp, F.Id("V"), Sp, To, Sp, Mathbb,
                    Grp(F.Id("Z")), Slash, F.Id("d"), Sp, To, Sp, F.Id("A"), Close, Open, F.Id("i"), Sp, Colon, Sp,
                    F.Id("V"), Close, Comma),
                Row(
                    Quad, Sp, Open, F.Id("gc"), Close, Underscore, Grp(Pi, Open, F.Id("i"), Close), Eq, Tau,
                    Underscore, Grp(F.Id("i")), Sp, F.Id("c"), Underscore, Grp(F.Id("i"))))),
            Paragraph(
                Text("A symmetry of a network is a relabelling that commutes with the tick, for all controls "
                    + "and all worlds, if the controls are relabelled along with the worlds. The symmetries "
                    + "form a subgroup of the relabellings.")),
            new DocumentBlock.DisplayFormula(Rows(
                Row(
                    Forall, Sp, Open, F.Id("d"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Open, F.Id("V"), Sp,
                    Colon, Sp, Op("Type"), Close, Open, F.Id("N"), Sp, Colon, Sp, Op("Net"), Underscore,
                    Grp(F.Id("d")), Open, F.Id("V"), Close, Close, Open, F.Id("g"), Sp, Colon, Sp, Op("Rel"),
                    Underscore, Grp(F.Id("d")), Open, F.Id("V"), Close, Close, Comma, SemiSpace, F.Id("g"), Sp,
                    InMacro, Sp, Op("Sym"), Open, F.Id("N"), Close, Sp, Leftrightarrow),
                Row(
                    Quad, Sp, Forall, Sp, Open, F.Id("c"), Sp, Colon, Sp, F.Id("V"), Sp, To, Sp, Op("Word"),
                    Underscore, Grp(F.Id("d")), Close, Open, F.Id("W"), Sp, Colon, Sp, F.Id("V"), Sp, To, Sp,
                    Op("Cell"), Underscore, Grp(F.Id("d")), Close, Comma, SemiSpace, F.Id("g"), Sp, Psi, Underscore,
                    Grp(F.Id("N"), Comma, Sp, F.Id("c")), Open, F.Id("W"), Close, Eq, Psi, Underscore, Grp(F.Id("N"),
                    Comma, Sp, F.Id("gc")), Open, F.Id("gW"), Close))),
            Theorem("mem_symmetries_iff", "Which relabellings are symmetries", MemSymmetriesIffFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("A relabelling is a symmetry exactly if three conditions hold. At every cell the "
                        + "axes are turned cyclically. The permutation of the cells is an automorphism of the "
                        + "graph. Every coupling is carried to the coupling of the image pair.")),
                Paragraph(
                    Text("The second part says that nothing is lost by the definition. If a relabelling "
                        + "carries the dynamics under one single choice of controls to the dynamics under "
                        + "some other choice, then it is a symmetry, and the other controls are the "
                        + "relabelled ones. So no relabelling works for some controls only.")),
                Paragraph(
                    Text("The proof tests the equation on special worlds. The private words determine "),
                    M(F.Id("c"), Apos),
                    Text(". A single cell with the digit "),
                    M(D(2)),
                    Text(" on every axis reports the bit on the next axis, so its axes can only be turned "
                        + "cyclically. If all doors are closed, the public words at two neighbouring cells "
                        + "reveal the adjacency and the coupling.")),
                Paragraph(
                    Text("Exchanging two axes at a cell with three axes is never a symmetry, even if the "
                        + "network has only one cell. For couplings by transpositions, however, neighbouring "
                        + "cells may have to turn in opposite directions; see "),
                    Ref("D5/S3/ObserverMemory/CellNetworks/HiddenRotations.exists_hidden_symmetry_iff"),
                    Text("."))),
            Definition("transport", "Carrying relabellings over", TransportFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("A bijection "),
                    M(Varphi),
                    Text(" between two sets of cells turns a relabelling of the first into one of the "
                        + "second. This is an isomorphism of the groups of relabellings."))),
            Theorem("transport_mem_symmetries_iff", "Isomorphic networks have corresponding symmetries", TransportMemSymmetriesIffFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("Suppose that "),
                    M(Varphi),
                    Text(" carries neighbours to neighbours, in both directions, and every coupling to the "
                        + "coupling of the image pair. Then "),
                    M(F.Id("g"), Sp, Mapsto, Sp, Varphi, Underscore, Grp(Star), Open, F.Id("g"), Close),
                    Text(" carries the symmetries of "),
                    M(F.Id("N")),
                    Text(" exactly onto those of "),
                    M(F.Id("N"), Apos),
                    Text(", since the three conditions of "),
                    Ref("D5/S3/ObserverMemory/CellNetworks/Symmetries.mem_symmetries_iff"),
                    Text(" are the same for "),
                    M(F.Id("g")),
                    Text(" in "),
                    M(F.Id("N")),
                    Text(" and for "),
                    M(Varphi, Underscore, Grp(Star), Open, F.Id("g"), Close),
                    Text(" in "),
                    M(F.Id("N"), Apos),
                    Text(". The set of cells may be infinite.")),
                Paragraph(
                    Text("This is used in "),
                    Ref("D5/S3/ObserverMemory/CellNetworks/SymmetryCounts.card_symmetries"),
                    Text(", where a network is replaced by an isomorphic one that is easier to count."))))));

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
        "cell-network-symmetries-" + (name == "Cell" ? "cell-state" : name).Replace('_', '-').Replace('.', '-').ToLowerInvariant();

    private static Formula BitsFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("d"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Comma, SemiSpace, Op("Bits"),
            Underscore, Grp(F.Id("d")), Eq, Open, Mathbb, Grp(F.Id("Z")), Slash, D(2), Close, Caret, Grp(Mathbb,
            Grp(F.Id("Z")), Slash, F.Id("d"))));

    private static Formula DigitFormula() => Rows(
        Row(
            Op("Digit"), Eq, Mathbb, Grp(F.Id("Z")), Slash, D(2), Sp, Times, Sp, Mathbb, Grp(F.Id("Z")), Slash, D(2)));

    private static Formula WordFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("d"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Comma, SemiSpace, Op("Word"),
            Underscore, Grp(F.Id("d")), Eq, Op("Digit"), Caret, Grp(Mathbb, Grp(F.Id("Z")), Slash, F.Id("d"))));

    private static Formula DoorFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("x"), Comma, Sp, F.Id("y"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Slash, D(2),
            Close, Comma, SemiSpace, Op("door"), Underscore, Grp(D(0)), Open, F.Id("x"), Comma, Sp, F.Id("y"), Close,
            Eq, D(0), Sp, Land, Sp, Op("door"), Underscore, Grp(D(1)), Open, F.Id("x"), Comma, Sp, F.Id("y"), Close,
            Eq, D(1)),
        Row(
            Quad, Sp, Land, Sp, Op("door"), Underscore, Grp(D(2)), Open, F.Id("x"), Comma, Sp, F.Id("y"), Close, Eq,
            F.Id("x"), Sp, Land, Sp, Op("door"), Underscore, Grp(D(3)), Open, F.Id("x"), Comma, Sp, F.Id("y"), Close,
            Eq, D(1), Minus, F.Id("xy")));

    private static Formula RotFormula() => Rows(
        Row(
            Op("rot"), Open, D(0), Close, Eq, D(1), Sp, Land, Sp, Op("rot"), Open, D(1), Close, Eq, D(3), Sp, Land,
            Sp, Op("rot"), Open, D(3), Close, Eq, D(0), Sp, Land, Sp, Op("rot"), Open, D(2), Close, Eq, D(2)));

    private static Formula DoorsFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("d"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Open, F.Id("n"), Sp, Colon, Sp,
            Op("Bits"), Underscore, Grp(F.Id("d")), Close, Open, F.Id("u"), Sp, Colon, Sp, Op("Word"), Underscore,
            Grp(F.Id("d")), Close, Open, F.Id("k"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Slash, F.Id("d"), Close,
            Comma, SemiSpace, Op("F"), Open, F.Id("n"), Comma, Sp, F.Id("u"), Close, Underscore, Grp(F.Id("k")), Eq,
            Op("door"), Underscore, Grp(F.Id("u"), Underscore, Grp(F.Id("k"))), Open, F.Id("n"), Underscore,
            Grp(F.Id("k"), Plus, D(1)), Comma, Sp, F.Id("n"), Underscore, Grp(F.Id("k"), Plus, D(2)), Close));

    private static Formula TurnFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("d"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Open, F.Id("u"), Sp, Colon, Sp,
            Op("Word"), Underscore, Grp(F.Id("d")), Close, Open, F.Id("k"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")),
            Slash, F.Id("d"), Close, Comma, SemiSpace, Op("R"), Open, F.Id("u"), Close, Underscore, Grp(F.Id("k")),
            Eq, Op("rot"), Open, F.Id("u"), Underscore, Grp(F.Id("k")), Close));

    private static Formula CellStateFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("d"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Comma, SemiSpace, Op("Cell"),
            Underscore, Grp(F.Id("d")), Eq, Op("Bits"), Underscore, Grp(F.Id("d")), Sp, Times, Sp, Op("Bits"),
            Underscore, Grp(F.Id("d")), Sp, Times, Sp, Op("Word"), Underscore, Grp(F.Id("d"))));

    private static Formula CellFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("d"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Open, F.Id("S"), Sp, Colon, Sp,
            Op("Perm"), Open, Op("Word"), Underscore, Grp(F.Id("d")), Close, Close, Open, F.Id("E"), Sp, Colon, Sp,
            Op("Bits"), Underscore, Grp(F.Id("d")), Close, Open, Delta, Sp, Colon, Sp, Op("Word"), Underscore,
            Grp(F.Id("d")), Close, Open, F.Id("p"), Comma, Sp, F.Id("n"), Sp, Colon, Sp, Op("Bits"), Underscore,
            Grp(F.Id("d")), Close, Open, F.Id("u"), Sp, Colon, Sp, Op("Word"), Underscore, Grp(F.Id("d")), Close,
            Comma),
        Row(
            Quad, Sp, Phi, Underscore, Grp(F.Id("S"), Comma, Sp, F.Id("E"), Comma, Sp, Delta), Open, F.Id("p"), Comma,
            Sp, F.Id("n"), Comma, Sp, F.Id("u"), Close, Eq, Open, F.Id("n"), Comma, SemiSpace, F.Id("p"), Plus,
            Op("F"), Open, F.Id("n"), Comma, Sp, F.Id("u"), Close, Plus, F.Id("E"), Comma, SemiSpace, F.Id("S"), Open,
            F.Id("u"), Plus, Delta, Close, Close));

    private static Formula PermuteFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("d"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Open, F.Id("A"), Sp, Colon, Sp,
            Op("Type"), Close, Open, Tau, Sp, Colon, Sp, Op("Perm"), Open, Mathbb, Grp(F.Id("Z")), Slash, F.Id("d"),
            Close, Close, Open, F.Id("b"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Slash, F.Id("d"), Sp, To, Sp,
            F.Id("A"), Close, Open, F.Id("k"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Slash, F.Id("d"), Close, Comma,
            SemiSpace, Open, Tau, Sp, F.Id("b"), Close, Underscore, Grp(Tau, Open, F.Id("k"), Close), Eq, F.Id("b"),
            Underscore, Grp(F.Id("k"))));

    private static Formula PermuteCellFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("d"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Open, Tau, Sp, Colon, Sp,
            Op("Perm"), Open, Mathbb, Grp(F.Id("Z")), Slash, F.Id("d"), Close, Close, Open, F.Id("p"), Comma, Sp,
            F.Id("n"), Sp, Colon, Sp, Op("Bits"), Underscore, Grp(F.Id("d")), Close, Open, F.Id("u"), Sp, Colon, Sp,
            Op("Word"), Underscore, Grp(F.Id("d")), Close, Comma, SemiSpace, Tau, Open, F.Id("p"), Comma, Sp,
            F.Id("n"), Comma, Sp, F.Id("u"), Close, Eq, Open, Tau, Sp, F.Id("p"), Comma, Sp, Tau, Sp, F.Id("n"),
            Comma, Sp, Tau, Sp, F.Id("u"), Close));

    private static Formula RotationFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("d"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Open, F.Id("a"), Comma, Sp,
            F.Id("k"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Slash, F.Id("d"), Close, Comma, SemiSpace, Rho,
            Underscore, Grp(F.Id("a")), Open, F.Id("k"), Close, Eq, F.Id("k"), Plus, F.Id("a")));

    private static Formula NetworkFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("d"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Open, F.Id("V"), Sp, Colon, Sp,
            Op("Type"), Close, Comma),
        Row(
            Quad, Sp, Op("Net"), Underscore, Grp(F.Id("d")), Open, F.Id("V"), Close, Eq, OpenBrace, Open, F.Id("G"),
            Comma, Sp, F.Id("s"), Close, Sp, Mid, Sp, F.Id("G"), Sp, InMacro, Sp, Op("Graph"), Open, F.Id("V"), Close,
            Sp, Land, Sp, Op("LocallyFinite"), Open, F.Id("G"), Close, Sp, Land, Sp, F.Id("s"), Sp, Colon, Sp,
            F.Id("V"), Sp, To, Sp, F.Id("V"), Sp, To, Sp, Op("Perm"), Open, Mathbb, Grp(F.Id("Z")), Slash, F.Id("d"),
            Close, CloseBrace));

    private static Formula RelabellingFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("d"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Open, F.Id("V"), Sp, Colon, Sp,
            Op("Type"), Close, Comma, SemiSpace, Op("Rel"), Underscore, Grp(F.Id("d")), Open, F.Id("V"), Close, Eq,
            OpenBrace, Open, Pi, Comma, Sp, Tau, Close, Sp, Mid, Sp, Pi, Sp, InMacro, Sp, Op("Perm"), Open, F.Id("V"),
            Close, Sp, Land, Sp, Tau, Sp, Colon, Sp, F.Id("V"), Sp, To, Sp, Op("Perm"), Open, Mathbb, Grp(F.Id("Z")),
            Slash, F.Id("d"), Close, CloseBrace));

    private static Formula MemSymmetriesIffFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("d"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Open, F.Id("V"), Sp, Colon, Sp,
            Op("Type"), Close, Open, F.Id("N"), Eq, Open, F.Id("G"), Comma, Sp, F.Id("s"), Close, Sp, Colon, Sp,
            Op("Net"), Underscore, Grp(F.Id("d")), Open, F.Id("V"), Close, Close, Open, F.Id("g"), Eq, Open, Pi,
            Comma, Sp, Tau, Close, Sp, Colon, Sp, Op("Rel"), Underscore, Grp(F.Id("d")), Open, F.Id("V"), Close,
            Close, Comma),
        Row(
            Quad, Sp, Open, F.Id("g"), Sp, InMacro, Sp, Op("Sym"), Open, F.Id("N"), Close, Sp, Leftrightarrow, Sp,
            Open, Forall, Sp, Open, F.Id("i"), Sp, Colon, Sp, F.Id("V"), Close, Comma, SemiSpace, Exists, Sp, Open,
            F.Id("a"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Slash, F.Id("d"), Close, Comma, SemiSpace, Tau,
            Underscore, Grp(F.Id("i")), Eq, Rho, Underscore, Grp(F.Id("a")), Close),
        Row(
            Quad, Sp, Quad, Sp, Land, Sp, Open, Forall, Sp, Open, F.Id("i"), Comma, Sp, F.Id("j"), Sp, Colon, Sp,
            F.Id("V"), Close, Comma, SemiSpace, Pi, Open, F.Id("i"), Close, Sp, Sim, Sp, Pi, Open, F.Id("j"), Close,
            Sp, Leftrightarrow, Sp, F.Id("i"), Sp, Sim, Sp, F.Id("j"), Close),
        Row(
            Quad, Sp, Quad, Sp, Land, Sp, Forall, Sp, Open, F.Id("i"), Comma, Sp, F.Id("j"), Sp, Colon, Sp, F.Id("V"),
            Close, Comma, SemiSpace, F.Id("i"), Sp, Sim, Sp, F.Id("j"), Sp, Rightarrow, Sp, Tau, Underscore,
            Grp(F.Id("i")), Sp, F.Id("s"), Underscore, Grp(F.Id("ij")), Sp, Tau, Underscore, Grp(F.Id("j")), Caret,
            Grp(Minus, D(1)), Eq, F.Id("s"), Underscore, Grp(Pi, Open, F.Id("i"), Close, Pi, Open, F.Id("j"), Close),
            Close),
        Row(
            Quad, Sp, Land, Sp, Forall, Sp, Open, F.Id("c"), Comma, Sp, F.Id("c"), Apos, Sp, Colon, Sp, F.Id("V"), Sp,
            To, Sp, Op("Word"), Underscore, Grp(F.Id("d")), Close, Comma, SemiSpace, Open, Forall, Sp, Open,
            F.Id("W"), Sp, Colon, Sp, F.Id("V"), Sp, To, Sp, Op("Cell"), Underscore, Grp(F.Id("d")), Close, Comma,
            SemiSpace, F.Id("g"), Sp, Psi, Underscore, Grp(F.Id("N"), Comma, Sp, F.Id("c")), Open, F.Id("W"), Close,
            Eq, Psi, Underscore, Grp(F.Id("N"), Comma, Sp, F.Id("c"), Apos), Open, F.Id("gW"), Close, Close),
        Row(
            Quad, Sp, Quad, Sp, Leftrightarrow, Sp, F.Id("c"), Apos, Eq, F.Id("gc"), Sp, Land, Sp, F.Id("g"), Sp,
            InMacro, Sp, Op("Sym"), Open, F.Id("N"), Close));

    private static Formula TransportFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("d"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Open, F.Id("V"), Comma, Sp,
            F.Id("V"), Apos, Sp, Colon, Sp, Op("Type"), Close, Open, Varphi, Sp, Colon, Sp, Op("Bijection"), Open,
            F.Id("V"), Comma, Sp, F.Id("V"), Apos, Close, Close, Open, F.Id("g"), Eq, Open, Pi, Comma, Sp, Tau, Close,
            Sp, Colon, Sp, Op("Rel"), Underscore, Grp(F.Id("d")), Open, F.Id("V"), Close, Close, Comma),
        Row(
            Quad, Sp, Varphi, Underscore, Grp(Star), Open, F.Id("g"), Close, Eq, Open, Varphi, Sp, Pi, Sp, Varphi,
            Caret, Grp(Minus, D(1)), Comma, SemiSpace, F.Id("j"), Sp, Mapsto, Sp, Tau, Underscore, Grp(Varphi, Caret,
            Grp(Minus, D(1)), Open, F.Id("j"), Close), Close));

    private static Formula TransportMemSymmetriesIffFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("d"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Open, F.Id("V"), Comma, Sp,
            F.Id("V"), Apos, Sp, Colon, Sp, Op("Type"), Close, Open, F.Id("N"), Eq, Open, F.Id("G"), Comma, Sp,
            F.Id("s"), Close, Sp, Colon, Sp, Op("Net"), Underscore, Grp(F.Id("d")), Open, F.Id("V"), Close, Close,
            Open, F.Id("N"), Apos, Eq, Open, F.Id("G"), Apos, Comma, Sp, F.Id("s"), Apos, Close, Sp, Colon, Sp,
            Op("Net"), Underscore, Grp(F.Id("d")), Open, F.Id("V"), Apos, Close, Close, Comma),
        Row(
            Forall, Sp, Open, Varphi, Sp, Colon, Sp, Op("Bijection"), Open, F.Id("V"), Comma, Sp, F.Id("V"), Apos,
            Close, Close, Comma, SemiSpace, Open, Forall, Sp, Open, F.Id("i"), Comma, Sp, F.Id("j"), Sp, Colon, Sp,
            F.Id("V"), Close, Comma, SemiSpace, Varphi, Open, F.Id("i"), Close, Sp, Sim, Sp, Varphi, Open, F.Id("j"),
            Close, Sp, Leftrightarrow, Sp, F.Id("i"), Sp, Sim, Sp, F.Id("j"), Close, Sp, Rightarrow),
        Row(
            Quad, Sp, Open, Forall, Sp, Open, F.Id("i"), Comma, Sp, F.Id("j"), Sp, Colon, Sp, F.Id("V"), Close, Comma,
            SemiSpace, F.Id("i"), Sp, Sim, Sp, F.Id("j"), Sp, Rightarrow, Sp, F.Id("s"), Underscore, Grp(Varphi, Open,
            F.Id("i"), Close, Varphi, Open, F.Id("j"), Close), Apos, Eq, F.Id("s"), Underscore, Grp(F.Id("ij")),
            Close, Sp, Rightarrow),
        Row(
            Quad, Sp, Forall, Sp, Open, F.Id("g"), Sp, Colon, Sp, Op("Rel"), Underscore, Grp(F.Id("d")), Open,
            F.Id("V"), Close, Close, Comma, SemiSpace, Varphi, Underscore, Grp(Star), Open, F.Id("g"), Close, Sp,
            InMacro, Sp, Op("Sym"), Open, F.Id("N"), Apos, Close, Sp, Leftrightarrow, Sp, F.Id("g"), Sp, InMacro, Sp,
            Op("Sym"), Open, F.Id("N"), Close));
}
