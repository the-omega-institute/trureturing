using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ConceptDynamics.Coding.NestedTowers;

internal sealed class EdgeShiftDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/ConceptDynamics/Coding/NestedTowers/EdgeShift.";
    private static readonly LibraryNoteRef SymbolicDynamics =
        LibraryNoteRef.Create("D5/L/ConceptDynamics/lindmarcus2021symbolic");
    private static readonly LibraryNoteRef ZetaFunctions =
        LibraryNoteRef.Create("D5/L/Dynamics/bowenlanford1970shift");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The space of towers is conjugate to the edge shift of an explicit matrix, so the periodic towers "
        + "are counted by traces and their zeta function is the reciprocal of a determinant.",
        H("The transfer matrix of a tower"),
        Blocks(
            Paragraph(
                Text("Fix an alphabet "),
                M(F.Id("A")),
                Text(", an index set "),
                M(F.Id("I")),
                Text(" with a marked index "),
                M(F.Id("i"), Underscore, Grp(D(0))),
                Text(", and a map "),
                M(F.Id("q"), Sp, Colon, Sp, Open, F.Id("I"), Sp, To, Sp, F.Id("A"), Close, Sp, To, Sp, F.Id("A")),
                Text(", called the readout. A tile is a square table "),
                M(F.Id("t"), Open, F.Id("i"), Comma, Sp, F.Id("j"), Close),
                Text(" of letters with rows and columns indexed by "),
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
                M(Op("Body"), Open, F.Id("A"), Comma, Sp, F.Id("i"), Underscore, Grp(D(0)), Close),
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
                Text("Let the alphabet and the index set be finite and let "),
                M(
                    F.Id("N"), Eq, Lvert, Sp, F.Id("A"), Sp, Rvert, Caret, Grp(F.Id("m"), Open, F.Id("m"), Minus,
                    D(1), Close)),
                Text(" be the number of bodies, where "),
                M(F.Id("m")),
                Text(" is the number of indices. The matrix below counts how many bodies move one letter to "
                    + "another. It contains all information about the space of towers as a dynamical system.")),
            Paragraph(
                Text("Square brackets list standing assumptions. Writing "),
                M(OpenBracket, Op("DecidableEq"), Open, F.Id("I"), Close, CloseBracket),
                Text(" means that one can decide whether two elements of "),
                M(F.Id("I")),
                Text(" are equal, and similarly for "),
                M(F.Id("A")),
                Text("; in ordinary mathematics this is always so.")),
            Definition("tower-edge-shift-transfer", "transfer", "The transfer matrix",
                TransferFormula(), AssessedProvenance.FromRepo(SymbolicDynamics),
                Paragraph(
                    Text("The entry in row "),
                    M(F.Id("a")),
                    Text(" and column "),
                    M(F.Id("c")),
                    Text(" is the number of letters "),
                    M(F.Id("b")),
                    Text(" whose map sends "),
                    M(F.Id("a")),
                    Text(" to "),
                    M(F.Id("c")),
                    Text("."))),
            Definition("tower-edge-shift-edge-shift", "edgeShift", "The edge shift of a matrix",
                EdgeShiftFormula(), AssessedProvenance.FromRepo(SymbolicDynamics),
                Paragraph(
                    Text("Draw "),
                    M(F.Id("M"), Underscore, Grp(F.Id("a"), Comma, Sp, F.Id("c"))),
                    Text(" arrows from "),
                    M(F.Id("a")),
                    Text(" to "),
                    M(F.Id("c")),
                    Text(". The triple "),
                    M(Open, F.Id("a"), Comma, Sp, F.Id("c"), Comma, Sp, F.Id("i"), Close),
                    Text(" is the arrow with number "),
                    M(F.Id("i")),
                    Text(", its start is "),
                    M(F.Id("a")),
                    Text(" and its end is "),
                    M(F.Id("c")),
                    Text(". The edge shift consists of the bi-infinite paths along the arrows."))),
            Theorem("tower-edge-shift-conjugate-tower-shift-edge-shift", "conjugate_towerShift_edgeShift", "Towers are paths in a finite graph",
                ConjugateTowerShiftEdgeShiftFormula(), AssessedProvenance.FromRepo(SymbolicDynamics),
                Paragraph(
                    Text("The statement "),
                    M(Op("Conj"), Open, F.Id("S"), Comma, Sp, F.Id("T"), Close),
                    Text(" says that two subshifts are conjugate: a homeomorphism between them commutes with "
                        + "the shift. The space of all towers is written "),
                    M(Op("TowerShift"), Underscore, Grp(F.Id("i"), Underscore, Grp(D(0)), Comma, Sp, F.Id("q"))),
                    Text(". A tower becomes a path whose vertices are the hidden letters and whose arrows "
                        + "are the bodies.")),
                Paragraph(
                    Text("Every body acts on every letter, so exactly "),
                    M(F.Id("N")),
                    Text(" arrows leave each vertex."))),
            Theorem("tower-edge-shift-zeta-towers", "zeta_towers", "Periodic towers and the zeta function",
                ZetaTowersFormula(), AssessedProvenance.FromRepo(ZetaFunctions, SymbolicDynamics),
                Paragraph(
                    Text("A tower of period "),
                    M(F.Id("n")),
                    Text(" corresponds to a closed path of length "),
                    M(F.Id("n")),
                    Text(", and the closed paths of length "),
                    M(F.Id("n")),
                    Text(" are counted by the trace of the "),
                    M(F.Id("n")),
                    Text("-th power of the matrix.")),
                Paragraph(
                    Text("The exponential of the series "),
                    M(
                        Sum, Underscore, Grp(F.Id("n"), Sp, Geq, Sp, D(1)), Sp, F.Id("p"), Underscore, Grp(F.Id("n")),
                        F.Id("z"), Caret, Grp(F.Id("n")), Slash, F.Id("n")),
                    Text(" built from the numbers "),
                    M(F.Id("p"), Underscore, Grp(F.Id("n"))),
                    Text(" of periodic points is the zeta function of the system. The rows of the matrix sum "
                        + "to "),
                    M(F.Id("N")),
                    Text(", so all eigenvalues have absolute value at most "),
                    M(F.Id("N")),
                    Text(" and the series converges for "),
                    M(Lvert, Sp, F.Id("z"), Sp, Rvert, Sp, Lt, Sp, D(1), Slash, F.Id("N")),
                    Text(". Summing "),
                    M(Minus, Log, Open, D(1), Minus, LambdaLower, Sp, F.Id("z"), Close),
                    Text(" over the eigenvalues "),
                    M(LambdaLower),
                    Text(" gives the determinant. This is the formula of Bowen and Lanford."))),
            Theorem("tower-edge-shift-conjugate-full-shift-conditions", "conjugate_fullShift_conditions", "Comparison with full shifts",
                ConjugateFullShiftConditionsFormula(), AssessedProvenance.FromRepo(SymbolicDynamics),
                Paragraph(
                    Text("The full shift on "),
                    M(F.Id("R")),
                    Text(" symbols consists of all bi-infinite sequences of these symbols. If the towers are "
                        + "conjugate to it, then "),
                    M(F.Id("R")),
                    Text(" is the number of bodies, all traces are powers of "),
                    M(F.Id("N")),
                    Text(" and the characteristic polynomial, an identity of polynomials in "),
                    M(F.Id("x")),
                    Text(" with integer coefficients, has no eigenvalue except "),
                    M(F.Id("N")),
                    Text(" and zero.")),
                Paragraph(
                    Text("In the other direction two conditions are sufficient: all rows of the matrix "
                        + "agree, or the bodies determine the tower, that is, the map that takes a tower to "
                        + "its bodies is injective. For an alphabet with more than two letters it is not "
                        + "claimed that the necessary condition on the polynomial is sufficient.")),
                Paragraph(
                    Text("Conjugate subshifts have equally many points of each period, and the full shift on "),
                    M(F.Id("R")),
                    Text(" symbols has "),
                    M(F.Id("R"), Caret, Grp(F.Id("n"))),
                    Text(" points of period "),
                    M(F.Id("n")),
                    Text(". Traces of all powers determine the eigenvalues. If all rows agree, the arrows "
                        + "can be labelled with "),
                    M(F.Id("N")),
                    Text(" symbols so that a label shows the end of its arrow and every label occurs exactly "
                        + "once at each start. Then two consecutive labels determine an arrow, and every "
                        + "sequence of labels occurs."))))));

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

    private static Formula TransferFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("A"), Comma, Sp, F.Id("B"), Sp, Colon, Sp, Op("Type"), Close, Open, F.Id("g"), Sp,
            Colon, Sp, F.Id("B"), Sp, To, Sp, F.Id("A"), Sp, To, Sp, F.Id("A"), Close, Open, F.Id("a"), Comma, Sp,
            F.Id("c"), Sp, Colon, Sp, F.Id("A"), Close, Comma, SemiSpace, Op("M"), Open, F.Id("g"), Close, Underscore,
            Grp(F.Id("a"), Comma, Sp, F.Id("c")), Eq, Lvert, Sp, OpenBrace, F.Id("b"), Sp, InMacro, Sp, F.Id("B"), Sp,
            Mid, Sp, F.Id("g"), Underscore, Grp(F.Id("b")), Open, F.Id("a"), Close, Eq, F.Id("c"), CloseBrace, Sp,
            Rvert));

    private static Formula EdgeShiftFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("A"), Sp, Colon, Sp, Op("Type"), Close, OpenBracket, Op("Topology"), Open,
            F.Id("A"), Close, CloseBracket, OpenBracket, Op("Discrete"), Open, F.Id("A"), Close, CloseBracket, Open,
            F.Id("M"), Sp, Colon, Sp, F.Id("A"), Sp, To, Sp, F.Id("A"), Sp, To, Sp, Mathbb, Grp(F.Id("N")), Close,
            Comma),
        Row(
            Quad, Sp, Op("X"), Open, F.Id("M"), Close, Eq, OpenBrace, F.Id("e"), Sp, Colon, Sp, Mathbb,
            Grp(F.Id("Z")), Sp, To, Sp, OpenBrace, Open, F.Id("a"), Comma, Sp, F.Id("c"), Comma, Sp, F.Id("i"), Close,
            Sp, Mid, Sp, F.Id("a"), Comma, Sp, F.Id("c"), Sp, InMacro, Sp, F.Id("A"), Comma, SemiSpace, F.Id("i"), Sp,
            InMacro, Sp, Mathbb, Grp(F.Id("N")), Comma, SemiSpace, F.Id("i"), Sp, Lt, Sp, F.Id("M"), Underscore,
            Grp(F.Id("a"), Comma, Sp, F.Id("c")), CloseBrace, Sp, Mid, Sp, Forall, Sp, Open, F.Id("k"), Sp, Colon, Sp,
            Mathbb, Grp(F.Id("Z")), Close, Comma, SemiSpace, Op("end"), Open, F.Id("e"), Underscore, Grp(F.Id("k")),
            Close, Eq, Op("start"), Open, F.Id("e"), Underscore, Grp(F.Id("k"), Plus, D(1)), Close, CloseBrace));

    private static Formula ConjugateTowerShiftEdgeShiftFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("A"), Comma, Sp, F.Id("I"), Sp, Colon, Sp, Op("Type"), Close, OpenBracket,
            Op("Finite"), Open, F.Id("A"), Close, CloseBracket, OpenBracket, Op("Topology"), Open, F.Id("A"), Close,
            CloseBracket, OpenBracket, Op("Discrete"), Open, F.Id("A"), Close, CloseBracket, OpenBracket,
            Op("Finite"), Open, F.Id("I"), Close, CloseBracket, OpenBracket, Op("DecidableEq"), Open, F.Id("I"),
            Close, CloseBracket, Open, F.Id("i"), Underscore, Grp(D(0)), Sp, Colon, Sp, F.Id("I"), Close, Open,
            F.Id("q"), Sp, Colon, Sp, Open, F.Id("I"), Sp, To, Sp, F.Id("A"), Close, Sp, To, Sp, F.Id("A"), Close,
            Open, F.Id("g"), Sp, Colon, Sp, Op("Body"), Open, F.Id("A"), Comma, Sp, F.Id("i"), Underscore, Grp(D(0)),
            Close, Sp, To, Sp, F.Id("A"), Sp, To, Sp, F.Id("A"), Close, Comma, SemiSpace, F.Id("g"), Eq, Op("feed"),
            Underscore, Grp(F.Id("i"), Underscore, Grp(D(0)), Comma, Sp, F.Id("q")), Sp, Rightarrow),
        Row(
            Quad, Sp, Op("Conj"), Open, Op("TowerShift"), Underscore, Grp(F.Id("i"), Underscore, Grp(D(0)), Comma, Sp,
            F.Id("q")), Comma, Sp, Op("X"), Open, Op("M"), Open, F.Id("g"), Close, Close, Close, Sp, Land, Sp, Forall,
            Sp, Open, F.Id("a"), Sp, Colon, Sp, F.Id("A"), Close, Comma, SemiSpace, Sum, Underscore, Grp(F.Id("c"),
            Sp, InMacro, Sp, F.Id("A")), Sp, Op("M"), Open, F.Id("g"), Close, Underscore, Grp(F.Id("a"), Comma, Sp,
            F.Id("c")), Eq, Lvert, Sp, Op("Body"), Open, F.Id("A"), Comma, Sp, F.Id("i"), Underscore, Grp(D(0)),
            Close, Sp, Rvert));

    private static Formula ZetaTowersFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("A"), Comma, Sp, F.Id("I"), Sp, Colon, Sp, Op("Type"), Close, OpenBracket,
            Op("Finite"), Open, F.Id("A"), Close, CloseBracket, OpenBracket, Op("DecidableEq"), Open, F.Id("A"),
            Close, CloseBracket, OpenBracket, Op("Finite"), Open, F.Id("I"), Close, CloseBracket, OpenBracket,
            Op("DecidableEq"), Open, F.Id("I"), Close, CloseBracket, Open, F.Id("i"), Underscore, Grp(D(0)), Sp,
            Colon, Sp, F.Id("I"), Close, Open, F.Id("q"), Sp, Colon, Sp, Open, F.Id("I"), Sp, To, Sp, F.Id("A"),
            Close, Sp, To, Sp, F.Id("A"), Close, Open, F.Id("g"), Sp, Colon, Sp, Op("Body"), Open, F.Id("A"), Comma,
            Sp, F.Id("i"), Underscore, Grp(D(0)), Close, Sp, To, Sp, F.Id("A"), Sp, To, Sp, F.Id("A"), Close, Comma,
            SemiSpace, F.Id("g"), Eq, Op("feed"), Underscore, Grp(F.Id("i"), Underscore, Grp(D(0)), Comma, Sp,
            F.Id("q")), Sp, Rightarrow),
        Row(
            Quad, Sp, Open, Forall, Sp, Open, F.Id("n"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Comma,
            SemiSpace, D(1), Sp, Leq, Sp, F.Id("n"), Sp, Rightarrow, Sp, Lvert, Sp, OpenBrace, F.Id("w"), Sp, Mid, Sp,
            Op("Tower"), Underscore, Grp(F.Id("i"), Underscore, Grp(D(0)), Comma, Sp, F.Id("q")), Open, F.Id("w"),
            Close, Sp, Land, Sp, Forall, Sp, Open, F.Id("k"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Close, Comma,
            SemiSpace, F.Id("w"), Underscore, Grp(F.Id("k"), Plus, F.Id("n")), Eq, F.Id("w"), Underscore,
            Grp(F.Id("k")), CloseBrace, Sp, Rvert, Eq, Op("tr"), Open, Op("M"), Open, F.Id("g"), Close, Caret,
            Grp(F.Id("n")), Close, Close),
        Row(
            Quad, Sp, Land, Sp, Forall, Sp, Open, F.Id("z"), Sp, Colon, Sp, Mathbb, Grp(F.Id("C")), Close, Comma,
            SemiSpace, Lvert, Sp, F.Id("z"), Sp, Rvert, Sp, Lt, Sp, Lvert, Sp, Op("Body"), Open, F.Id("A"), Comma, Sp,
            F.Id("i"), Underscore, Grp(D(0)), Close, Sp, Rvert, Caret, Grp(Minus, D(1)), Sp, Rightarrow, Sp, Exists,
            Sp, Open, F.Id("S"), Sp, Colon, Sp, Mathbb, Grp(F.Id("C")), Close, Comma),
        Row(
            Quad, Sp, Quad, Sp, Sum, Underscore, Grp(F.Id("n"), Eq, D(1)), Caret, Grp(Infty), Sp, Frac, Grp(D(1)),
            Grp(F.Id("n")), Lvert, Sp, OpenBrace, F.Id("w"), Sp, Mid, Sp, Op("Tower"), Underscore, Grp(F.Id("i"),
            Underscore, Grp(D(0)), Comma, Sp, F.Id("q")), Open, F.Id("w"), Close, Sp, Land, Sp, Forall, Sp, Open,
            F.Id("k"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Close, Comma, SemiSpace, F.Id("w"), Underscore,
            Grp(F.Id("k"), Plus, F.Id("n")), Eq, F.Id("w"), Underscore, Grp(F.Id("k")), CloseBrace, Sp, Rvert, Sp,
            F.Id("z"), Caret, Grp(F.Id("n")), Eq, F.Id("S"), Sp, Land, Sp, Exp, Open, F.Id("S"), Close, Eq, Frac,
            Grp(D(1)), Grp(Op("det"), Open, D(1), Minus, F.Id("z"), Op("M"), Open, F.Id("g"), Close, Close)));

    private static Formula ConjugateFullShiftConditionsFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("A"), Comma, Sp, F.Id("I"), Sp, Colon, Sp, Op("Type"), Close, OpenBracket,
            Op("Nonempty"), Open, F.Id("A"), Close, CloseBracket, OpenBracket, Op("Finite"), Open, F.Id("A"), Close,
            CloseBracket, OpenBracket, Op("DecidableEq"), Open, F.Id("A"), Close, CloseBracket, OpenBracket,
            Op("Topology"), Open, F.Id("A"), Close, CloseBracket, OpenBracket, Op("Discrete"), Open, F.Id("A"), Close,
            CloseBracket, OpenBracket, Op("Finite"), Open, F.Id("I"), Close, CloseBracket, OpenBracket,
            Op("DecidableEq"), Open, F.Id("I"), Close, CloseBracket, Open, F.Id("i"), Underscore, Grp(D(0)), Sp,
            Colon, Sp, F.Id("I"), Close, Open, F.Id("q"), Sp, Colon, Sp, Open, F.Id("I"), Sp, To, Sp, F.Id("A"),
            Close, Sp, To, Sp, F.Id("A"), Close, Open, F.Id("g"), Sp, Colon, Sp, Op("Body"), Open, F.Id("A"), Comma,
            Sp, F.Id("i"), Underscore, Grp(D(0)), Close, Sp, To, Sp, F.Id("A"), Sp, To, Sp, F.Id("A"), Close, Open,
            F.Id("N"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Comma, SemiSpace, F.Id("g"), Eq, Op("feed"),
            Underscore, Grp(F.Id("i"), Underscore, Grp(D(0)), Comma, Sp, F.Id("q")), Sp, Rightarrow, Sp, F.Id("N"),
            Eq, Lvert, Sp, Op("Body"), Open, F.Id("A"), Comma, Sp, F.Id("i"), Underscore, Grp(D(0)), Close, Sp, Rvert,
            Sp, Rightarrow),
        Row(
            Quad, Sp, Open, Forall, Sp, Open, F.Id("R"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Comma,
            SemiSpace, Op("Conj"), Open, Op("TowerShift"), Underscore, Grp(F.Id("i"), Underscore, Grp(D(0)), Comma,
            Sp, F.Id("q")), Comma, Sp, OpenBrace, D(1), Comma, Sp, Dot, Dot, Dot, Comma, Sp, F.Id("R"), CloseBrace,
            Caret, Grp(Mathbb, Grp(F.Id("Z"))), Close, Sp, Rightarrow),
        Row(
            Quad, Sp, Quad, Sp, F.Id("R"), Eq, F.Id("N"), Sp, Land, Sp, Open, Forall, Sp, Open, F.Id("n"), Sp, Colon,
            Sp, Mathbb, Grp(F.Id("N")), Close, Comma, SemiSpace, D(1), Sp, Leq, Sp, F.Id("n"), Sp, Rightarrow, Sp,
            Op("tr"), Open, Op("M"), Open, F.Id("g"), Close, Caret, Grp(F.Id("n")), Close, Eq, F.Id("N"), Caret,
            Grp(F.Id("n")), Close, Sp, Land, Sp, Op("det"), Open, F.Id("x"), Minus, Op("M"), Open, F.Id("g"), Close,
            Close, Eq, F.Id("x"), Caret, Grp(Lvert, Sp, F.Id("A"), Sp, Rvert, Minus, D(1)), Open, F.Id("x"), Minus,
            F.Id("N"), Close, Close),
        Row(
            Quad, Sp, Land, Sp, Open, Open, Forall, Sp, Open, F.Id("a"), Comma, Sp, F.Id("c"), Comma, Sp, F.Id("d"),
            Sp, Colon, Sp, F.Id("A"), Close, Comma, SemiSpace, Op("M"), Open, F.Id("g"), Close, Underscore,
            Grp(F.Id("a"), Comma, Sp, F.Id("d")), Eq, Op("M"), Open, F.Id("g"), Close, Underscore, Grp(F.Id("c"),
            Comma, Sp, F.Id("d")), Close, Sp, Lor, Sp, Op("InjOn"), Open, F.Id("w"), Sp, Mapsto, Sp, Open, Beta, Open,
            F.Id("w"), Underscore, Grp(F.Id("k")), Close, Close, Underscore, Grp(F.Id("k"), Sp, InMacro, Sp, Mathbb,
            Grp(F.Id("Z"))), Comma, Sp, OpenBrace, F.Id("w"), Sp, Mid, Sp, Op("Tower"), Underscore, Grp(F.Id("i"),
            Underscore, Grp(D(0)), Comma, Sp, F.Id("q")), Open, F.Id("w"), Close, CloseBrace, Close),
        Row(
            Quad, Sp, Quad, Sp, Rightarrow, Sp, Op("Conj"), Open, Op("TowerShift"), Underscore, Grp(F.Id("i"),
            Underscore, Grp(D(0)), Comma, Sp, F.Id("q")), Comma, Sp, OpenBrace, D(1), Comma, Sp, Dot, Dot, Dot, Comma,
            Sp, F.Id("N"), CloseBrace, Caret, Grp(Mathbb, Grp(F.Id("Z"))), Close, Close));
}
