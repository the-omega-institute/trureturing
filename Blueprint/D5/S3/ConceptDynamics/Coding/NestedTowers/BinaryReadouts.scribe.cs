using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ConceptDynamics.Coding.NestedTowers;

internal sealed class BinaryReadoutsDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/ConceptDynamics/Coding/NestedTowers/BinaryReadouts.";
    private static readonly LibraryNoteRef ZetaFunctions =
        LibraryNoteRef.Create("D5/L/Dynamics/bowenlanford1970shift");
    private static readonly LibraryNoteRef SymbolicDynamics =
        LibraryNoteRef.Create("D5/L/ConceptDynamics/lindmarcus2021symbolic");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Over two letters every sequence of bodies belongs to one or two towers, the periodic towers number "
        + "N^n + s^n for one integer s, and the towers form a full shift exactly when s vanishes.",
        H("Towers over two letters"),
        Blocks(
            Paragraph(
                Text("This page specializes the towers of tiles to the alphabet "),
                M(Mathbb, Grp(F.Id("B")), Eq, OpenBrace, D(0), Comma, Sp, D(1), CloseBrace),
                Text(". Fix an index set "),
                M(F.Id("I")),
                Text(" with a marked index "),
                M(F.Id("i"), Underscore, Grp(D(0))),
                Text(" and a map "),
                M(
                    F.Id("q"), Sp, Colon, Sp, Open, F.Id("I"), Sp, To, Sp, Mathbb, Grp(F.Id("B")), Close, Sp, To, Sp,
                    Mathbb, Grp(F.Id("B"))),
                Text(", called the readout. A tile is a square table "),
                M(F.Id("t"), Open, F.Id("i"), Comma, Sp, F.Id("j"), Close),
                Text(" of zeros and ones with rows and columns indexed by "),
                M(F.Id("I")),
                Text(". A tower is a bi-infinite sequence "),
                M(
                    Open, F.Id("w"), Underscore, Grp(F.Id("k")), Close, Underscore, Grp(F.Id("k"), Sp, InMacro, Sp,
                    Mathbb, Grp(F.Id("Z")))),
                Text(" of tiles in which the row "),
                M(F.Id("i"), Underscore, Grp(D(0))),
                Text(" of each tile lists the readouts of all rows of the tile below it: "),
                M(
                    F.Id("w"), Underscore, Grp(F.Id("k"), Plus, D(1)), Open, F.Id("i"), Underscore, Grp(D(0)), Comma,
                    Sp, F.Id("j"), Close, Eq, F.Id("q"), Open, F.Id("w"), Underscore, Grp(F.Id("k")), Open, F.Id("j"),
                    Comma, Sp, Cdot, Close, Close),
                Text(".")),
            Paragraph(
                Text("The rows of a tile "),
                M(F.Id("t")),
                Text(" other than the row "),
                M(F.Id("i"), Underscore, Grp(D(0))),
                Text(" form its body, written "),
                M(Beta, Open, F.Id("t"), Close),
                Text("; the set of all bodies is "),
                M(Op("Body"), Open, Mathbb, Grp(F.Id("B")), Comma, Sp, F.Id("i"), Underscore, Grp(D(0)), Close),
                Text(". A body "),
                M(F.Id("b")),
                Text(" acts on one letter "),
                M(F.Id("a")),
                Text(" by "),
                M(
                    F.Id("g"), Underscore, Grp(F.Id("b")), Open, F.Id("a"), Close, Eq, F.Id("q"), Open, F.Id("u"),
                    Close),
                Text(", where "),
                M(F.Id("u"), Open, F.Id("i"), Underscore, Grp(D(0)), Close, Eq, F.Id("a")),
                Text(" and "),
                M(
                    F.Id("u"), Open, F.Id("j"), Close, Eq, F.Id("q"), Open, F.Id("b"), Open, F.Id("j"), Comma, Sp,
                    Cdot, Close, Close),
                Text(" for "),
                M(F.Id("j"), Sp, Neq, Sp, F.Id("i"), Underscore, Grp(D(0))),
                Text("; this map "),
                M(F.Id("g")),
                Text(" is called "),
                M(Op("feed"), Underscore, Grp(F.Id("i"), Underscore, Grp(D(0)), Comma, Sp, F.Id("q"))),
                Text(".")),
            Paragraph(
                Text("A map from "),
                M(Mathbb, Grp(F.Id("B"))),
                Text(" to itself is the identity, the negation or one of two constants. A constant erases "
                    + "the hidden letter; the other two keep it. This gives a complete picture for every "
                    + "readout.")),
            Paragraph(
                Text("Square brackets list standing assumptions. Writing "),
                M(OpenBracket, Op("DecidableEq"), Open, F.Id("I"), Close, CloseBracket),
                Text(" means that one can decide whether two elements of "),
                M(F.Id("I")),
                Text(" are equal; in ordinary mathematics this is always so.")),
            Theorem("tower-binary-readouts-fibre-sizes-bool", "fibre_sizes_bool", "One or two towers over every body sequence",
                FibreSizesBoolFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("Here "),
                    M(
                        Op("Fib"), Underscore, Grp(F.Id("i"), Underscore, Grp(D(0)), Comma, Sp, F.Id("q")), Open,
                        F.Id("b"), Close),
                    Text(" is the set of towers whose bodies are "),
                    M(F.Id("b")),
                    Text(". There are two of them exactly when no constant occurs among the maps "),
                    M(F.Id("g"), Underscore, Grp(F.Id("b"), Underscore, Grp(F.Id("k")))),
                    Text(" below some layer. The condition "),
                    M(Op("Ign"), Open, F.Id("q"), Close),
                    Text(" says that the readout ignores the marked index, and "),
                    M(Op("Add"), Open, F.Id("q"), Close),
                    Text(" says that it adds the letter there modulo two. The expression with "),
                    M(Op("InjOn")),
                    Text(" says that two different towers never have the same bodies. A G-delta set is a "
                        + "countable intersection of open sets, written "),
                    M(Op("IsGdelta")),
                    Text(".")),
                Paragraph(
                    Text("So there are three cases. If the readout ignores the marked index, the bodies "
                        + "determine the tower. If it adds the marked letter, every body sequence has two "
                        + "towers. In all other cases both numbers occur: one tower for a dense G-delta set "
                        + "of body sequences and two towers for a dense set.")),
                Paragraph(
                    Text("If a letter "),
                    M(F.Id("u"), Open, F.Id("i"), Underscore, Grp(D(0)), Close),
                    Text(" matters for some words and is not simply added, then some body acts as a constant "
                        + "and another as a bijection. The general results on orbits then give the two dense "
                        + "sets. The letters other than "),
                    M(F.Id("u"), Open, F.Id("i"), Underscore, Grp(D(0)), Close),
                    Text(" can be any values of the readout, and a readout with only one value ignores the "
                        + "marked index."))),
            Definition("tower-binary-readouts-signed-count", "signedCount", "The signed count of bodies",
                SignedCountFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("Bodies that keep the hidden letter count positively, bodies that flip it count "
                        + "negatively, and bodies that erase it do not count."))),
            Theorem("tower-binary-readouts-periodic-towers-bool", "periodic_towers_bool", "Periodic towers and full shifts",
                PeriodicTowersBoolFormula(), AssessedProvenance.FromRepo(ZetaFunctions, SymbolicDynamics),
                Paragraph(
                    Text("The set "),
                    M(Op("TowerShift"), Underscore, Grp(F.Id("i"), Underscore, Grp(D(0)), Comma, Sp, F.Id("q"))),
                    Text(" of all towers is a subshift, and "),
                    M(Op("Conj")),
                    Text(" means conjugate: some homeomorphism commutes with the shift. Two integers, the "
                        + "number "),
                    M(F.Id("N")),
                    Text(" of bodies and the signed count "),
                    M(F.Id("s")),
                    Text(", determine all periodic counts and the zeta function, and the towers form a full "
                        + "shift exactly when "),
                    M(F.Id("s"), Eq, D(0)),
                    Text(".")),
                Paragraph(
                    Text("The transfer matrix has two rows with sum "),
                    M(F.Id("N")),
                    Text(". Its eigenvalues are "),
                    M(F.Id("N")),
                    Text(" and "),
                    M(F.Id("s")),
                    Text(", which gives the counts and the zeta function. If "),
                    M(F.Id("s"), Eq, D(0)),
                    Text(" the two rows are equal, and then the space of towers is conjugate to the full "
                        + "shift on "),
                    M(F.Id("N")),
                    Text(" symbols. If the towers were conjugate to the full shift on "),
                    M(F.Id("R")),
                    Text(" symbols, then "),
                    M(F.Id("R"), Eq, F.Id("N"), Plus, F.Id("s")),
                    Text(" and "),
                    M(
                        F.Id("R"), Caret, Grp(D(2)), Eq, F.Id("N"), Caret, Grp(D(2)), Plus, F.Id("s"), Caret,
                        Grp(D(2))),
                    Text(", hence "),
                    M(D(2), F.Id("Ns"), Eq, D(0)),
                    Text(" and "),
                    M(F.Id("s"), Eq, D(0)),
                    Text("."))),
            Definition("tower-binary-readouts-parity", "parity", "The parity readout",
                ParityFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The value is one exactly when the word has an odd number of ones."))),
            Theorem("tower-binary-readouts-parity-two-to-one", "parity_two_to_one", "Parity: two towers everywhere, yet a full shift",
                ParityTwoToOneFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("With parity as readout every body sequence leaves exactly one bit undetermined for "
                        + "the whole tower. If there are at least two indices, the space of towers is "
                        + "nevertheless a full shift on as many symbols as there are bodies. The conjugacy "
                        + "is therefore not the map that takes bodies, and counting periodic towers does not "
                        + "show whether the bodies determine the tower.")),
                Paragraph(
                    Text("The parity of a body decides whether it keeps or flips the hidden letter. Changing "
                        + "one cell of a body turns one case into the other, so both occur equally often. For "
                        + "an index set with one element there is only the empty body, it keeps the letter, "
                        + "and "),
                    M(F.Id("s"), Eq, D(1)),
                    Text(". By the theorem on periodic towers the space of towers is then not conjugate to any full "
                        + "shift."))))));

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

    private static Formula FibreSizesBoolFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("I"), Sp, Colon, Sp, Op("Type"), Close, OpenBracket, Op("DecidableEq"), Open,
            F.Id("I"), Close, CloseBracket, OpenBracket, Op("Finite"), Open, F.Id("I"), Close, CloseBracket, Open,
            F.Id("i"), Underscore, Grp(D(0)), Sp, Colon, Sp, F.Id("I"), Close, Open, F.Id("q"), Sp, Colon, Sp, Open,
            F.Id("I"), Sp, To, Sp, Mathbb, Grp(F.Id("B")), Close, Sp, To, Sp, Mathbb, Grp(F.Id("B")), Close, Open,
            F.Id("g"), Sp, Colon, Sp, Op("Body"), Open, Mathbb, Grp(F.Id("B")), Comma, Sp, F.Id("i"), Underscore,
            Grp(D(0)), Close, Sp, To, Sp, Mathbb, Grp(F.Id("B")), Sp, To, Sp, Mathbb, Grp(F.Id("B")), Close, Comma,
            SemiSpace, F.Id("g"), Eq, Op("feed"), Underscore, Grp(F.Id("i"), Underscore, Grp(D(0)), Comma, Sp,
            F.Id("q")), Sp, Rightarrow),
        Row(
            Quad, Sp, Open, Forall, Sp, Open, F.Id("b"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Sp, To, Sp,
            Op("Body"), Open, Mathbb, Grp(F.Id("B")), Comma, Sp, F.Id("i"), Underscore, Grp(D(0)), Close, Close,
            Comma, SemiSpace, Open, Lvert, Sp, Op("Fib"), Underscore, Grp(F.Id("i"), Underscore, Grp(D(0)), Comma, Sp,
            F.Id("q")), Open, F.Id("b"), Close, Sp, Rvert, Eq, D(1), Sp, Lor, Sp, Lvert, Sp, Op("Fib"), Underscore,
            Grp(F.Id("i"), Underscore, Grp(D(0)), Comma, Sp, F.Id("q")), Open, F.Id("b"), Close, Sp, Rvert, Eq, D(2),
            Close),
        Row(
            Quad, Sp, Quad, Sp, Land, Sp, Open, Lvert, Sp, Op("Fib"), Underscore, Grp(F.Id("i"), Underscore,
            Grp(D(0)), Comma, Sp, F.Id("q")), Open, F.Id("b"), Close, Sp, Rvert, Eq, D(2), Sp, Leftrightarrow, Sp,
            Exists, Sp, Open, F.Id("m"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Close, Comma, SemiSpace, Forall, Sp,
            Open, F.Id("k"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Close, Comma, SemiSpace, F.Id("k"), Sp, Lt, Sp,
            F.Id("m"), Sp, Rightarrow, Sp, Op("Bijective"), Open, F.Id("g"), Underscore, Grp(F.Id("b"), Underscore,
            Grp(F.Id("k"))), Close, Close, Close),
        Row(
            Quad, Sp, Land, Sp, Open, Op("InjOn"), Open, F.Id("w"), Sp, Mapsto, Sp, Open, Beta, Open, F.Id("w"),
            Underscore, Grp(F.Id("k")), Close, Close, Underscore, Grp(F.Id("k"), Sp, InMacro, Sp, Mathbb,
            Grp(F.Id("Z"))), Comma, Sp, OpenBrace, F.Id("w"), Sp, Mid, Sp, Op("Tower"), Underscore, Grp(F.Id("i"),
            Underscore, Grp(D(0)), Comma, Sp, F.Id("q")), Open, F.Id("w"), Close, CloseBrace, Close, Sp,
            Leftrightarrow, Sp, Op("Ign"), Open, F.Id("q"), Close, Close),
        Row(
            Quad, Sp, Land, Sp, Open, Open, Forall, Sp, Open, F.Id("b"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Sp,
            To, Sp, Op("Body"), Open, Mathbb, Grp(F.Id("B")), Comma, Sp, F.Id("i"), Underscore, Grp(D(0)), Close,
            Close, Comma, SemiSpace, Lvert, Sp, Op("Fib"), Underscore, Grp(F.Id("i"), Underscore, Grp(D(0)), Comma,
            Sp, F.Id("q")), Open, F.Id("b"), Close, Sp, Rvert, Eq, D(2), Close, Sp, Leftrightarrow, Sp, Op("Add"),
            Open, F.Id("q"), Close, Close),
        Row(
            Quad, Sp, Land, Sp, Open, Neg, Sp, Op("Ign"), Open, F.Id("q"), Close, Sp, Rightarrow, Sp, Neg, Sp,
            Op("Add"), Open, F.Id("q"), Close, Sp, Rightarrow, Sp, Op("IsGdelta"), Open, OpenBrace, F.Id("b"), Sp,
            Colon, Sp, Mathbb, Grp(F.Id("Z")), Sp, To, Sp, Op("Body"), Open, Mathbb, Grp(F.Id("B")), Comma, Sp,
            F.Id("i"), Underscore, Grp(D(0)), Close, Sp, Mid, Sp, Lvert, Sp, Op("Fib"), Underscore, Grp(F.Id("i"),
            Underscore, Grp(D(0)), Comma, Sp, F.Id("q")), Open, F.Id("b"), Close, Sp, Rvert, Eq, D(1), CloseBrace,
            Close),
        Row(
            Quad, Sp, Quad, Sp, Land, Sp, Op("Dense"), Open, OpenBrace, F.Id("b"), Sp, Colon, Sp, Mathbb,
            Grp(F.Id("Z")), Sp, To, Sp, Op("Body"), Open, Mathbb, Grp(F.Id("B")), Comma, Sp, F.Id("i"), Underscore,
            Grp(D(0)), Close, Sp, Mid, Sp, Lvert, Sp, Op("Fib"), Underscore, Grp(F.Id("i"), Underscore, Grp(D(0)),
            Comma, Sp, F.Id("q")), Open, F.Id("b"), Close, Sp, Rvert, Eq, D(1), CloseBrace, Close, Sp, Land, Sp,
            Op("Dense"), Open, OpenBrace, F.Id("b"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Sp, To, Sp, Op("Body"),
            Open, Mathbb, Grp(F.Id("B")), Comma, Sp, F.Id("i"), Underscore, Grp(D(0)), Close, Sp, Mid, Sp, Lvert, Sp,
            Op("Fib"), Underscore, Grp(F.Id("i"), Underscore, Grp(D(0)), Comma, Sp, F.Id("q")), Open, F.Id("b"),
            Close, Sp, Rvert, Eq, D(2), CloseBrace, Close, Close),
        Row(Op("where")),
        Row(
            Quad, Sp, Op("Ign"), Open, F.Id("q"), Close, Sp, Leftrightarrow, Sp, Forall, Sp, Open, F.Id("u"), Comma,
            Sp, F.Id("v"), Sp, Colon, Sp, F.Id("I"), Sp, To, Sp, Mathbb, Grp(F.Id("B")), Close, Comma, SemiSpace,
            Open, Forall, Sp, Open, F.Id("j"), Sp, Colon, Sp, F.Id("I"), Close, Comma, SemiSpace, F.Id("j"), Sp, Neq,
            Sp, F.Id("i"), Underscore, Grp(D(0)), Sp, Rightarrow, Sp, F.Id("u"), Open, F.Id("j"), Close, Eq,
            F.Id("v"), Open, F.Id("j"), Close, Close, Sp, Rightarrow, Sp, F.Id("q"), Open, F.Id("u"), Close, Eq,
            F.Id("q"), Open, F.Id("v"), Close),
        Row(
            Quad, Sp, Op("Add"), Open, F.Id("q"), Close, Sp, Leftrightarrow, Sp, Exists, Sp, Open, F.Id("h"), Sp,
            Colon, Sp, Open, F.Id("I"), Sp, Setminus, Sp, OpenBrace, F.Id("i"), Underscore, Grp(D(0)), CloseBrace, Sp,
            To, Sp, Mathbb, Grp(F.Id("B")), Close, Sp, To, Sp, Mathbb, Grp(F.Id("B")), Close, Comma, SemiSpace,
            Forall, Sp, Open, F.Id("u"), Sp, Colon, Sp, F.Id("I"), Sp, To, Sp, Mathbb, Grp(F.Id("B")), Close, Comma,
            SemiSpace, F.Id("q"), Open, F.Id("u"), Close, Eq, F.Id("u"), Open, F.Id("i"), Underscore, Grp(D(0)),
            Close, Sp, Plus, Sp, F.Id("h"), Open, F.Id("u"), Underscore, Grp(Mid, Sp, F.Id("I"), Sp, Setminus, Sp,
            OpenBrace, F.Id("i"), Underscore, Grp(D(0)), CloseBrace), Close, Sp, Op("mod"), Sp, D(2)));

    private static Formula SignedCountFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("I"), Sp, Colon, Sp, Op("Type"), Close, OpenBracket, Op("DecidableEq"), Open,
            F.Id("I"), Close, CloseBracket, Open, F.Id("i"), Underscore, Grp(D(0)), Sp, Colon, Sp, F.Id("I"), Close,
            Open, F.Id("q"), Sp, Colon, Sp, Open, F.Id("I"), Sp, To, Sp, Mathbb, Grp(F.Id("B")), Close, Sp, To, Sp,
            Mathbb, Grp(F.Id("B")), Close, Open, F.Id("g"), Sp, Colon, Sp, Op("Body"), Open, Mathbb, Grp(F.Id("B")),
            Comma, Sp, F.Id("i"), Underscore, Grp(D(0)), Close, Sp, To, Sp, Mathbb, Grp(F.Id("B")), Sp, To, Sp,
            Mathbb, Grp(F.Id("B")), Close, Comma, SemiSpace, F.Id("g"), Eq, Op("feed"), Underscore, Grp(F.Id("i"),
            Underscore, Grp(D(0)), Comma, Sp, F.Id("q")), Sp, Rightarrow),
        Row(
            Quad, Sp, Op("s"), Open, F.Id("i"), Underscore, Grp(D(0)), Comma, Sp, F.Id("q"), Close, Eq, Lvert, Sp,
            OpenBrace, F.Id("b"), Sp, InMacro, Sp, Op("Body"), Open, Mathbb, Grp(F.Id("B")), Comma, Sp, F.Id("i"),
            Underscore, Grp(D(0)), Close, Sp, Mid, Sp, Forall, Sp, Open, F.Id("a"), Sp, Colon, Sp, Mathbb,
            Grp(F.Id("B")), Close, Comma, SemiSpace, F.Id("g"), Underscore, Grp(F.Id("b")), Open, F.Id("a"), Close,
            Eq, F.Id("a"), CloseBrace, Sp, Rvert, Minus, Lvert, Sp, OpenBrace, F.Id("b"), Sp, InMacro, Sp, Op("Body"),
            Open, Mathbb, Grp(F.Id("B")), Comma, Sp, F.Id("i"), Underscore, Grp(D(0)), Close, Sp, Mid, Sp, Forall, Sp,
            Open, F.Id("a"), Sp, Colon, Sp, Mathbb, Grp(F.Id("B")), Close, Comma, SemiSpace, F.Id("g"), Underscore,
            Grp(F.Id("b")), Open, F.Id("a"), Close, Eq, D(1), Minus, F.Id("a"), CloseBrace, Sp, Rvert));

    private static Formula PeriodicTowersBoolFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("I"), Sp, Colon, Sp, Op("Type"), Close, OpenBracket, Op("DecidableEq"), Open,
            F.Id("I"), Close, CloseBracket, OpenBracket, Op("Finite"), Open, F.Id("I"), Close, CloseBracket, Open,
            F.Id("i"), Underscore, Grp(D(0)), Sp, Colon, Sp, F.Id("I"), Close, Open, F.Id("q"), Sp, Colon, Sp, Open,
            F.Id("I"), Sp, To, Sp, Mathbb, Grp(F.Id("B")), Close, Sp, To, Sp, Mathbb, Grp(F.Id("B")), Close, Open,
            F.Id("N"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Open, F.Id("s"), Sp, Colon, Sp, Mathbb,
            Grp(F.Id("Z")), Close, Comma, SemiSpace, F.Id("N"), Eq, Lvert, Sp, Op("Body"), Open, Mathbb,
            Grp(F.Id("B")), Comma, Sp, F.Id("i"), Underscore, Grp(D(0)), Close, Sp, Rvert, Sp, Rightarrow, Sp,
            F.Id("s"), Eq, Op("s"), Open, F.Id("i"), Underscore, Grp(D(0)), Comma, Sp, F.Id("q"), Close, Sp,
            Rightarrow),
        Row(
            Quad, Sp, Open, Forall, Sp, Open, F.Id("n"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Comma,
            SemiSpace, D(1), Sp, Leq, Sp, F.Id("n"), Sp, Rightarrow, Sp, Op("Finite"), Open, OpenBrace, F.Id("w"), Sp,
            Mid, Sp, Op("Tower"), Underscore, Grp(F.Id("i"), Underscore, Grp(D(0)), Comma, Sp, F.Id("q")), Open,
            F.Id("w"), Close, Sp, Land, Sp, Forall, Sp, Open, F.Id("k"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Close,
            Comma, SemiSpace, F.Id("w"), Underscore, Grp(F.Id("k"), Plus, F.Id("n")), Eq, F.Id("w"), Underscore,
            Grp(F.Id("k")), CloseBrace, Close, Sp, Land, Sp, Lvert, Sp, OpenBrace, F.Id("w"), Sp, Mid, Sp,
            Op("Tower"), Underscore, Grp(F.Id("i"), Underscore, Grp(D(0)), Comma, Sp, F.Id("q")), Open, F.Id("w"),
            Close, Sp, Land, Sp, Forall, Sp, Open, F.Id("k"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Close, Comma,
            SemiSpace, F.Id("w"), Underscore, Grp(F.Id("k"), Plus, F.Id("n")), Eq, F.Id("w"), Underscore,
            Grp(F.Id("k")), CloseBrace, Sp, Rvert, Eq, F.Id("N"), Caret, Grp(F.Id("n")), Plus, F.Id("s"), Caret,
            Grp(F.Id("n")), Close),
        Row(
            Quad, Sp, Land, Sp, Open, Forall, Sp, Open, F.Id("z"), Sp, Colon, Sp, Mathbb, Grp(F.Id("C")), Close,
            Comma, SemiSpace, Lvert, Sp, F.Id("z"), Sp, Rvert, Sp, Lt, Sp, F.Id("N"), Caret, Grp(Minus, D(1)), Sp,
            Rightarrow, Sp, Exists, Sp, Open, F.Id("S"), Sp, Colon, Sp, Mathbb, Grp(F.Id("C")), Close, Comma),
        Row(
            Quad, Sp, Quad, Sp, Sum, Underscore, Grp(F.Id("n"), Eq, D(1)), Caret, Grp(Infty), Sp, Frac, Grp(D(1)),
            Grp(F.Id("n")), Lvert, Sp, OpenBrace, F.Id("w"), Sp, Mid, Sp, Op("Tower"), Underscore, Grp(F.Id("i"),
            Underscore, Grp(D(0)), Comma, Sp, F.Id("q")), Open, F.Id("w"), Close, Sp, Land, Sp, Forall, Sp, Open,
            F.Id("k"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Close, Comma, SemiSpace, F.Id("w"), Underscore,
            Grp(F.Id("k"), Plus, F.Id("n")), Eq, F.Id("w"), Underscore, Grp(F.Id("k")), CloseBrace, Sp, Rvert, Sp,
            F.Id("z"), Caret, Grp(F.Id("n")), Eq, F.Id("S"), Sp, Land, Sp, Exp, Open, F.Id("S"), Close, Eq, Frac,
            Grp(D(1)), Grp(Open, D(1), Minus, F.Id("Nz"), Close, Open, D(1), Minus, F.Id("sz"), Close), Close),
        Row(
            Quad, Sp, Land, Sp, Open, Open, Exists, Sp, Open, F.Id("R"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close,
            Comma, SemiSpace, Op("Conj"), Open, Op("TowerShift"), Underscore, Grp(F.Id("i"), Underscore, Grp(D(0)),
            Comma, Sp, F.Id("q")), Comma, Sp, OpenBrace, D(1), Comma, Sp, Dot, Dot, Dot, Comma, Sp, F.Id("R"),
            CloseBrace, Caret, Grp(Mathbb, Grp(F.Id("Z"))), Close, Close, Sp, Leftrightarrow, Sp, F.Id("s"), Eq, D(0),
            Close),
        Row(
            Quad, Sp, Land, Sp, Open, F.Id("s"), Eq, D(0), Sp, Rightarrow, Sp, Op("Conj"), Open, Op("TowerShift"),
            Underscore, Grp(F.Id("i"), Underscore, Grp(D(0)), Comma, Sp, F.Id("q")), Comma, Sp, OpenBrace, D(1),
            Comma, Sp, Dot, Dot, Dot, Comma, Sp, F.Id("N"), CloseBrace, Caret, Grp(Mathbb, Grp(F.Id("Z"))), Close,
            Close));

    private static Formula ParityFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("I"), Sp, Colon, Sp, Op("Type"), Close, OpenBracket, Op("Finite"), Open, F.Id("I"),
            Close, CloseBracket, Open, F.Id("u"), Sp, Colon, Sp, F.Id("I"), Sp, To, Sp, Mathbb, Grp(F.Id("B")), Close,
            Comma, SemiSpace, Op("parity"), Open, F.Id("u"), Close, Eq, Sum, Underscore, Grp(F.Id("j"), Sp, InMacro,
            Sp, F.Id("I")), Sp, F.Id("u"), Open, F.Id("j"), Close, Sp, Op("mod"), Sp, D(2)));

    private static Formula ParityTwoToOneFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("I"), Sp, Colon, Sp, Op("Type"), Close, OpenBracket, Op("DecidableEq"), Open,
            F.Id("I"), Close, CloseBracket, OpenBracket, Op("Finite"), Open, F.Id("I"), Close, CloseBracket, Open,
            F.Id("i"), Underscore, Grp(D(0)), Sp, Colon, Sp, F.Id("I"), Close, Open, F.Id("q"), Sp, Colon, Sp, Open,
            F.Id("I"), Sp, To, Sp, Mathbb, Grp(F.Id("B")), Close, Sp, To, Sp, Mathbb, Grp(F.Id("B")), Close, Open,
            F.Id("N"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Comma, SemiSpace, F.Id("q"), Eq, Op("parity"),
            Sp, Rightarrow, Sp, F.Id("N"), Eq, Lvert, Sp, Op("Body"), Open, Mathbb, Grp(F.Id("B")), Comma, Sp,
            F.Id("i"), Underscore, Grp(D(0)), Close, Sp, Rvert, Sp, Rightarrow),
        Row(
            Quad, Sp, Open, Forall, Sp, Open, F.Id("b"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Sp, To, Sp,
            Op("Body"), Open, Mathbb, Grp(F.Id("B")), Comma, Sp, F.Id("i"), Underscore, Grp(D(0)), Close, Close,
            Comma, SemiSpace, Lvert, Sp, Op("Fib"), Underscore, Grp(F.Id("i"), Underscore, Grp(D(0)), Comma, Sp,
            F.Id("q")), Open, F.Id("b"), Close, Sp, Rvert, Eq, D(2), Close),
        Row(
            Quad, Sp, Land, Sp, Open, Op("s"), Open, F.Id("i"), Underscore, Grp(D(0)), Comma, Sp, F.Id("q"), Close,
            Eq, D(0), Sp, Leftrightarrow, Sp, D(2), Sp, Leq, Sp, Lvert, Sp, F.Id("I"), Sp, Rvert, Close),
        Row(
            Quad, Sp, Land, Sp, Open, D(2), Sp, Leq, Sp, Lvert, Sp, F.Id("I"), Sp, Rvert, Sp, Rightarrow, Sp,
            Op("Conj"), Open, Op("TowerShift"), Underscore, Grp(F.Id("i"), Underscore, Grp(D(0)), Comma, Sp,
            F.Id("q")), Comma, Sp, OpenBrace, D(1), Comma, Sp, Dot, Dot, Dot, Comma, Sp, F.Id("N"), CloseBrace,
            Caret, Grp(Mathbb, Grp(F.Id("Z"))), Close, Close));
}
