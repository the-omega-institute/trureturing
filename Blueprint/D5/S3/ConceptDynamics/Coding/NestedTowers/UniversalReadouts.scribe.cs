using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ConceptDynamics.Coding.NestedTowers;

internal sealed class UniversalReadoutsDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/ConceptDynamics/Coding/NestedTowers/UniversalReadouts.";
    private static readonly LibraryNoteRef ZetaFunctions =
        LibraryNoteRef.Create("D5/L/Dynamics/bowenlanford1970shift");
    private static readonly LibraryNoteRef SymbolicDynamics =
        LibraryNoteRef.Create("D5/L/ConceptDynamics/lindmarcus2021symbolic");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For the readout that asks whether a row is completely filled, the towers are described exactly: "
        + "which bodies carry two towers, how many periodic towers and stacks of layers there are, and which "
        + "invariant measures exist.",
        H("Towers that record full rows"),
        Blocks(
            Paragraph(
                Text("Let "),
                M(Mathbb, Grp(F.Id("B")), Eq, OpenBrace, D(0), Comma, Sp, D(1), CloseBrace),
                Text(". Fix a finite index set "),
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
                Text("Here the readout asks whether every letter of a row equals a fixed bit "),
                M(F.Id("c")),
                Text(". For "),
                M(F.Id("c"), Eq, D(1)),
                Text(" it is the logical AND: the answer is one exactly when the row is full. For "),
                M(F.Id("c"), Eq, D(0)),
                Text(" it is the logical OR: the answer is zero exactly when the row is empty. A tile all of "
                    + "whose cells equal "),
                M(F.Id("c")),
                Text(" is called full. The rows of a tile other than the row "),
                M(F.Id("i"), Underscore, Grp(D(0))),
                Text(" form its body "),
                M(Beta, Open, F.Id("t"), Close),
                Text(", and "),
                M(Op("Body"), Open, Mathbb, Grp(F.Id("B")), Comma, Sp, F.Id("i"), Underscore, Grp(D(0)), Close),
                Text(" is the set of all bodies.")),
            Paragraph(
                Text("Consider the constant tower of full tiles. Every readout is "),
                M(F.Id("c")),
                Text(" and the tower law holds. Now change the corner "),
                M(Open, F.Id("i"), Underscore, Grp(D(0)), Comma, Sp, F.Id("i"), Underscore, Grp(D(0)), Close),
                Text(" of every tile to "),
                M(D(1), Minus, F.Id("c")),
                Text(". The window then contains the letter "),
                M(D(1), Minus, F.Id("c")),
                Text(", so its readout is "),
                M(D(1), Minus, F.Id("c")),
                Text(", and this is the corner of the next layer. So the tower law holds again. Both towers "
                    + "have the same bodies, and the difference is carried from infinitely far below. The "
                    + "theorems on this page say that this is the only ambiguity.")),
            Definition("tower-universal-readouts-all-eq", "allEq", "The readout that detects one letter",
                AllEqFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("Thus "),
                    M(Op("allEq"), Underscore, Grp(D(1))),
                    Text(" is the universal readout AND, and "),
                    M(Op("allEq"), Underscore, Grp(D(0))),
                    Text(" is the existential readout OR."))),
            Definition("tower-universal-readouts-tile-full", "TileFull", "Full tiles",
                TileFullFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("For "),
                    M(F.Id("c"), Eq, D(0)),
                    Text(" these are the empty tiles."))),
            Definition("tower-universal-readouts-body-full", "BodyFull", "Full bodies",
                BodyFullFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("A body has no row "),
                    M(F.Id("i"), Underscore, Grp(D(0))),
                    Text(". If "),
                    M(F.Id("i"), Underscore, Grp(D(0))),
                    Text(" is the only index, the body has no cells and counts as full."))),
            Theorem("tower-universal-readouts-fibre-all-eq", "fibre_allEq", "Which bodies carry two towers",
                FibreAllEqFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The set "),
                    M(
                        Op("Fib"), Underscore, Grp(F.Id("i"), Underscore, Grp(D(0)), Comma, Sp, F.Id("q")), Open,
                        F.Id("b"), Close),
                    Text(" consists of the towers with the bodies "),
                    M(F.Id("b")),
                    Text(". It has two elements if all bodies below some layer are full, and one element "
                        + "otherwise. If "),
                    M(F.Id("s")),
                    Text(" is the last layer such that all bodies up to it are full, then the two towers "
                        + "differ in the corner of every layer up to "),
                    M(F.Id("s"), Plus, D(2)),
                    Text(" and nowhere else. If all bodies are full, then "),
                    M(F.Id("s"), Eq, Infty),
                    Text(" and they differ in every corner.")),
                Paragraph(
                    Text("The last two parts describe what a layer remembers. Its corner says whether the "
                        + "tile two layers below is full. This one bit and the bodies of the layer itself and "
                        + "of the layer below determine all cells.")),
                Paragraph(
                    Text("By the tower law the corner of the layer "),
                    M(F.Id("k")),
                    Text(" equals "),
                    M(F.Id("c")),
                    Text(" exactly when the window of the layer "),
                    M(F.Id("k"), Minus, D(1)),
                    Text(" is constantly "),
                    M(F.Id("c")),
                    Text(", and an entry of that window is "),
                    M(F.Id("c")),
                    Text(" exactly when a row of the layer "),
                    M(F.Id("k"), Minus, D(2)),
                    Text(" is full. A body that is not full therefore forces the corner two layers above it "
                        + "to be "),
                    M(D(1), Minus, F.Id("c")),
                    Text(" and removes the ambiguity. Up to the layer "),
                    M(F.Id("s"), Plus, D(2)),
                    Text(" one may choose all corners equal to "),
                    M(F.Id("c")),
                    Text(" or all equal to "),
                    M(D(1), Minus, F.Id("c")),
                    Text("."))),
            Theorem("tower-universal-readouts-periodic-towers-all-eq", "periodic_towers_allEq", "Periodic towers, stacks of layers and entropy",
                PeriodicTowersAllEqFormula(), AssessedProvenance.FromRepo(ZetaFunctions, SymbolicDynamics),
                Paragraph(
                    Text("There are "),
                    M(F.Id("N")),
                    Text(" bodies. A periodic sequence of bodies carries one tower, except for the sequence "
                        + "of full bodies, which carries two. This explains the term "),
                    M(Plus, D(1)),
                    Text(". The set "),
                    M(
                        Op("Stacks"), Underscore, Grp(F.Id("i"), Underscore, Grp(D(0)), Comma, Sp, F.Id("q")), Open,
                        F.Id("L"), Close),
                    Text(" contains the stacks of "),
                    M(F.Id("L")),
                    Text(" consecutive layers that occur in towers; the factor "),
                    M(D(2), Caret, Grp(F.Id("m"))),
                    Text(" is the number of possible lowest windows.")),
                Paragraph(
                    Text("The exponential of the series is the zeta function, which collects the numbers of "
                        + "periodic towers. The set "),
                    M(Op("TowerShift"), Underscore, Grp(F.Id("i"), Underscore, Grp(D(0)), Comma, Sp, F.Id("q"))),
                    Text(" of all towers has the same entropy per layer as the full shift on "),
                    M(F.Id("N")),
                    Text(" symbols. It is nevertheless not conjugate to any full shift, that is, no "
                        + "homeomorphism that commutes with the shift identifies them, because a full shift "
                        + "on "),
                    M(F.Id("R")),
                    Text(" symbols has "),
                    M(F.Id("R"), Caret, Grp(F.Id("n"))),
                    Text(" points of period "),
                    M(F.Id("n")),
                    Text(", and "),
                    M(F.Id("R"), Eq, F.Id("N"), Plus, D(1)),
                    Text(" contradicts "),
                    M(F.Id("R"), Caret, Grp(D(2)), Eq, F.Id("N"), Caret, Grp(D(2)), Plus, D(1)),
                    Text(".")),
                Paragraph(
                    Text("Exactly one body keeps the hidden letter, namely the full body, and no body flips "
                        + "it, so the signed count of bodies is one. The general formulas for readouts with "
                        + "two letters then give the first two parts, and the general count of stacks gives "
                        + "the next two."))),
            Definition("tower-universal-readouts-unfilled-shift", "unfilledShift", "Towers without a full tile",
                UnfilledShiftFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("This set is closed and invariant under the shift, so it is a two-sided subshift."))),
            Theorem("tower-universal-readouts-split-all-eq", "split_allEq", "The two invariant parts",
                SplitAllEqFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("Here "),
                    M(SigmaLower),
                    Text(" is the shift of the layers, "),
                    M(Op("Homeo"), Open, F.Id("S"), Comma, Sp, F.Id("T"), Close),
                    Text(" is the set of homeomorphisms from "),
                    M(F.Id("S")),
                    Text(" onto "),
                    M(F.Id("T")),
                    Text(", and "),
                    M(Op("BijOn"), Open, F.Id("h"), Comma, Sp, F.Id("S"), Comma, Sp, F.Id("T"), Close),
                    Text(" says that "),
                    M(F.Id("h")),
                    Text(" maps "),
                    M(F.Id("S")),
                    Text(" bijectively onto "),
                    M(F.Id("T")),
                    Text(". The towers without a full tile are exactly those whose corners all differ from "),
                    M(F.Id("c")),
                    Text(", and for them the bodies are free coordinates: taking bodies is a conjugacy onto "
                        + "the full shift over the set of bodies. The other towers contain a full tile. Then "
                        + "every layer below it is full as well, and such towers correspond one to one to the "
                        + "body sequences that are full below some layer.")),
                Paragraph(
                    Text("If the tile at the layer "),
                    M(F.Id("k")),
                    Text(" is full, its window says that all rows of the layer "),
                    M(F.Id("k"), Minus, D(1)),
                    Text(" are full. This argument repeats downwards."))),
            Theorem("tower-universal-readouts-measure-filled-not-full", "measure_filled_not_full", "Invariant measures do not see the transition",
                MeasureFilledNotFullFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("Every finite measure that is invariant under the shift ignores the towers that are "
                        + "full below some layer but not everywhere. Up to a null set, a tower with a full "
                        + "tile is therefore the constant full tower.")),
                Paragraph(
                    Text("Such a tower has a last full layer. The sets of towers whose last full layer is "),
                    M(F.Id("k")),
                    Text(", for the different integers "),
                    M(F.Id("k")),
                    Text(", are disjoint and are shifted into each other, so they have equal measure. A "
                        + "finite measure cannot give infinitely many disjoint sets the same positive mass."))))));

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

    private static Formula AllEqFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("I"), Sp, Colon, Sp, Op("Type"), Close, OpenBracket, Op("Finite"), Open, F.Id("I"),
            Close, CloseBracket, Open, F.Id("c"), Sp, Colon, Sp, Mathbb, Grp(F.Id("B")), Close, Open, F.Id("u"), Sp,
            Colon, Sp, F.Id("I"), Sp, To, Sp, Mathbb, Grp(F.Id("B")), Close, Comma),
        Row(
            Quad, Sp, Open, Open, Forall, Sp, Open, F.Id("j"), Sp, Colon, Sp, F.Id("I"), Close, Comma, SemiSpace,
            F.Id("u"), Open, F.Id("j"), Close, Eq, F.Id("c"), Close, Sp, Rightarrow, Sp, Op("allEq"), Underscore,
            Grp(F.Id("c")), Open, F.Id("u"), Close, Eq, F.Id("c"), Close, Sp, Land, Sp, Open, Neg, Sp, Open, Forall,
            Sp, Open, F.Id("j"), Sp, Colon, Sp, F.Id("I"), Close, Comma, SemiSpace, F.Id("u"), Open, F.Id("j"), Close,
            Eq, F.Id("c"), Close, Sp, Rightarrow, Sp, Op("allEq"), Underscore, Grp(F.Id("c")), Open, F.Id("u"), Close,
            Eq, D(1), Minus, F.Id("c"), Close));

    private static Formula TileFullFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("I"), Sp, Colon, Sp, Op("Type"), Close, Open, F.Id("c"), Sp, Colon, Sp, Mathbb,
            Grp(F.Id("B")), Close, Open, F.Id("t"), Sp, Colon, Sp, F.Id("I"), Sp, To, Sp, F.Id("I"), Sp, To, Sp,
            Mathbb, Grp(F.Id("B")), Close, Comma, SemiSpace, Op("Full"), Underscore, Grp(F.Id("c")), Open, F.Id("t"),
            Close, Sp, Leftrightarrow, Sp, Forall, Sp, Open, F.Id("i"), Comma, Sp, F.Id("j"), Sp, Colon, Sp,
            F.Id("I"), Close, Comma, SemiSpace, F.Id("t"), Open, F.Id("i"), Comma, Sp, F.Id("j"), Close, Eq, F.Id("c")));

    private static Formula BodyFullFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("I"), Sp, Colon, Sp, Op("Type"), Close, Open, F.Id("c"), Sp, Colon, Sp, Mathbb,
            Grp(F.Id("B")), Close, Open, F.Id("i"), Underscore, Grp(D(0)), Sp, Colon, Sp, F.Id("I"), Close, Open,
            F.Id("b"), Sp, Colon, Sp, Op("Body"), Open, Mathbb, Grp(F.Id("B")), Comma, Sp, F.Id("i"), Underscore,
            Grp(D(0)), Close, Close, Comma, SemiSpace, Op("Full"), Underscore, Grp(F.Id("c")), Open, F.Id("b"), Close,
            Sp, Leftrightarrow, Sp, Forall, Sp, Open, F.Id("i"), Comma, Sp, F.Id("j"), Sp, Colon, Sp, F.Id("I"),
            Close, Comma, SemiSpace, F.Id("i"), Sp, Neq, Sp, F.Id("i"), Underscore, Grp(D(0)), Sp, Rightarrow, Sp,
            F.Id("b"), Open, F.Id("i"), Comma, Sp, F.Id("j"), Close, Eq, F.Id("c")));

    private static Formula FibreAllEqFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("I"), Sp, Colon, Sp, Op("Type"), Close, OpenBracket, Op("Finite"), Open, F.Id("I"),
            Close, CloseBracket, Open, F.Id("i"), Underscore, Grp(D(0)), Sp, Colon, Sp, F.Id("I"), Close, Open,
            F.Id("c"), Sp, Colon, Sp, Mathbb, Grp(F.Id("B")), Close, Open, F.Id("q"), Sp, Colon, Sp, Open, F.Id("I"),
            Sp, To, Sp, Mathbb, Grp(F.Id("B")), Close, Sp, To, Sp, Mathbb, Grp(F.Id("B")), Close, Comma, SemiSpace,
            F.Id("q"), Eq, Op("allEq"), Underscore, Grp(F.Id("c")), Sp, Rightarrow),
        Row(
            Quad, Sp, Open, Forall, Sp, Open, F.Id("b"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Sp, To, Sp,
            Op("Body"), Open, Mathbb, Grp(F.Id("B")), Comma, Sp, F.Id("i"), Underscore, Grp(D(0)), Close, Close,
            Comma, SemiSpace, Open, Lvert, Sp, Op("Fib"), Underscore, Grp(F.Id("i"), Underscore, Grp(D(0)), Comma, Sp,
            F.Id("q")), Open, F.Id("b"), Close, Sp, Rvert, Eq, D(2), Sp, Leftrightarrow, Sp, Exists, Sp, Open,
            F.Id("l"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Close, Comma, SemiSpace, Forall, Sp, Open, F.Id("k"),
            Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Close, Comma, SemiSpace, F.Id("k"), Sp, Leq, Sp, F.Id("l"), Sp,
            Rightarrow, Sp, Op("Full"), Underscore, Grp(F.Id("c")), Open, F.Id("b"), Underscore, Grp(F.Id("k")),
            Close, Close),
        Row(
            Quad, Sp, Quad, Sp, Land, Sp, Open, Lvert, Sp, Op("Fib"), Underscore, Grp(F.Id("i"), Underscore,
            Grp(D(0)), Comma, Sp, F.Id("q")), Open, F.Id("b"), Close, Sp, Rvert, Eq, D(1), Sp, Leftrightarrow, Sp,
            Neg, Sp, Exists, Sp, Open, F.Id("l"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Close, Comma, SemiSpace,
            Forall, Sp, Open, F.Id("k"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Close, Comma, SemiSpace, F.Id("k"),
            Sp, Leq, Sp, F.Id("l"), Sp, Rightarrow, Sp, Op("Full"), Underscore, Grp(F.Id("c")), Open, F.Id("b"),
            Underscore, Grp(F.Id("k")), Close, Close, Close),
        Row(
            Quad, Sp, Land, Sp, Open, Forall, Sp, Open, F.Id("b"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Sp, To, Sp,
            Op("Body"), Open, Mathbb, Grp(F.Id("B")), Comma, Sp, F.Id("i"), Underscore, Grp(D(0)), Close, Close,
            Comma, SemiSpace, Forall, Sp, F.Id("w"), Sp, InMacro, Sp, Op("Fib"), Underscore, Grp(F.Id("i"),
            Underscore, Grp(D(0)), Comma, Sp, F.Id("q")), Open, F.Id("b"), Close, Comma, SemiSpace, Forall, Sp,
            F.Id("w"), Apos, Sp, InMacro, Sp, Op("Fib"), Underscore, Grp(F.Id("i"), Underscore, Grp(D(0)), Comma, Sp,
            F.Id("q")), Open, F.Id("b"), Close, Comma, SemiSpace, F.Id("w"), Sp, Neq, Sp, F.Id("w"), Apos, Sp,
            Rightarrow, Sp, Forall, Sp, Open, F.Id("s"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Sp, Cup, Sp,
            OpenBrace, Infty, CloseBrace, Close, Comma),
        Row(
            Quad, Sp, Quad, Sp, F.Id("s"), Eq, Op("sup"), OpenBrace, F.Id("l"), Sp, InMacro, Sp, Mathbb,
            Grp(F.Id("Z")), Sp, Mid, Sp, Forall, Sp, Open, F.Id("k"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Close,
            Comma, SemiSpace, F.Id("k"), Sp, Leq, Sp, F.Id("l"), Sp, Rightarrow, Sp, Op("Full"), Underscore,
            Grp(F.Id("c")), Open, F.Id("b"), Underscore, Grp(F.Id("k")), Close, CloseBrace, Sp, Rightarrow),
        Row(
            Quad, Sp, Quad, Sp, Forall, Sp, Open, F.Id("k"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Close, Open,
            F.Id("i"), Comma, Sp, F.Id("j"), Sp, Colon, Sp, F.Id("I"), Close, Comma, SemiSpace, F.Id("w"), Underscore,
            Grp(F.Id("k")), Open, F.Id("i"), Comma, Sp, F.Id("j"), Close, Sp, Neq, Sp, F.Id("w"), Apos, Underscore,
            Grp(F.Id("k")), Open, F.Id("i"), Comma, Sp, F.Id("j"), Close, Sp, Leftrightarrow, Sp, Open, F.Id("i"), Eq,
            F.Id("i"), Underscore, Grp(D(0)), Sp, Land, Sp, F.Id("j"), Eq, F.Id("i"), Underscore, Grp(D(0)), Sp, Land,
            Sp, F.Id("k"), Sp, Leq, Sp, F.Id("s"), Plus, D(2), Close, Close),
        Row(
            Quad, Sp, Land, Sp, Open, Forall, Sp, Open, F.Id("w"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Sp, To, Sp,
            F.Id("I"), Sp, To, Sp, F.Id("I"), Sp, To, Sp, Mathbb, Grp(F.Id("B")), Close, Comma, SemiSpace,
            Op("Tower"), Underscore, Grp(F.Id("i"), Underscore, Grp(D(0)), Comma, Sp, F.Id("q")), Open, F.Id("w"),
            Close, Sp, Rightarrow, Sp, Forall, Sp, Open, F.Id("k"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Close,
            Comma, SemiSpace, F.Id("w"), Underscore, Grp(F.Id("k")), Open, F.Id("i"), Underscore, Grp(D(0)), Comma,
            Sp, F.Id("i"), Underscore, Grp(D(0)), Close, Eq, F.Id("c"), Sp, Leftrightarrow, Sp, Op("Full"),
            Underscore, Grp(F.Id("c")), Open, F.Id("w"), Underscore, Grp(F.Id("k"), Minus, D(2)), Close, Close),
        Row(
            Quad, Sp, Land, Sp, Open, Forall, Sp, Open, F.Id("w"), Comma, Sp, F.Id("w"), Apos, Sp, Colon, Sp, Mathbb,
            Grp(F.Id("Z")), Sp, To, Sp, F.Id("I"), Sp, To, Sp, F.Id("I"), Sp, To, Sp, Mathbb, Grp(F.Id("B")), Close,
            Comma, SemiSpace, Op("Tower"), Underscore, Grp(F.Id("i"), Underscore, Grp(D(0)), Comma, Sp, F.Id("q")),
            Open, F.Id("w"), Close, Sp, Rightarrow, Sp, Op("Tower"), Underscore, Grp(F.Id("i"), Underscore, Grp(D(0)),
            Comma, Sp, F.Id("q")), Open, F.Id("w"), Apos, Close, Sp, Rightarrow, Sp, Forall, Sp, Open, F.Id("k"), Sp,
            Colon, Sp, Mathbb, Grp(F.Id("Z")), Close, Comma),
        Row(
            Quad, Sp, Quad, Sp, Beta, Open, F.Id("w"), Underscore, Grp(F.Id("k")), Close, Eq, Beta, Open, F.Id("w"),
            Apos, Underscore, Grp(F.Id("k")), Close, Sp, Rightarrow, Sp, Beta, Open, F.Id("w"), Underscore,
            Grp(F.Id("k"), Minus, D(1)), Close, Eq, Beta, Open, F.Id("w"), Apos, Underscore, Grp(F.Id("k"), Minus,
            D(1)), Close, Sp, Rightarrow, Sp, Open, Op("Full"), Underscore, Grp(F.Id("c")), Open, F.Id("w"),
            Underscore, Grp(F.Id("k"), Minus, D(2)), Close, Sp, Leftrightarrow, Sp, Op("Full"), Underscore,
            Grp(F.Id("c")), Open, F.Id("w"), Apos, Underscore, Grp(F.Id("k"), Minus, D(2)), Close, Close, Sp,
            Rightarrow, Sp, F.Id("w"), Underscore, Grp(F.Id("k")), Eq, F.Id("w"), Apos, Underscore, Grp(F.Id("k")),
            Close));

    private static Formula PeriodicTowersAllEqFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("I"), Sp, Colon, Sp, Op("Type"), Close, OpenBracket, Op("Finite"), Open, F.Id("I"),
            Close, CloseBracket, Open, F.Id("i"), Underscore, Grp(D(0)), Sp, Colon, Sp, F.Id("I"), Close, Open,
            F.Id("c"), Sp, Colon, Sp, Mathbb, Grp(F.Id("B")), Close, Open, F.Id("q"), Sp, Colon, Sp, Open, F.Id("I"),
            Sp, To, Sp, Mathbb, Grp(F.Id("B")), Close, Sp, To, Sp, Mathbb, Grp(F.Id("B")), Close, Open, F.Id("m"),
            Comma, Sp, F.Id("N"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Comma, SemiSpace, F.Id("q"), Eq,
            Op("allEq"), Underscore, Grp(F.Id("c")), Sp, Rightarrow, Sp, F.Id("m"), Eq, Lvert, Sp, F.Id("I"), Sp,
            Rvert, Sp, Rightarrow, Sp, F.Id("N"), Eq, D(2), Caret, Grp(F.Id("m"), Open, F.Id("m"), Minus, D(1),
            Close), Sp, Rightarrow),
        Row(
            Quad, Sp, Open, Forall, Sp, Open, F.Id("n"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Comma,
            SemiSpace, D(1), Sp, Leq, Sp, F.Id("n"), Sp, Rightarrow, Sp, Lvert, Sp, OpenBrace, F.Id("w"), Sp, Mid, Sp,
            Op("Tower"), Underscore, Grp(F.Id("i"), Underscore, Grp(D(0)), Comma, Sp, F.Id("q")), Open, F.Id("w"),
            Close, Sp, Land, Sp, Forall, Sp, Open, F.Id("k"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Close, Comma,
            SemiSpace, F.Id("w"), Underscore, Grp(F.Id("k"), Plus, F.Id("n")), Eq, F.Id("w"), Underscore,
            Grp(F.Id("k")), CloseBrace, Sp, Rvert, Eq, F.Id("N"), Caret, Grp(F.Id("n")), Plus, D(1), Close),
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
            Grp(D(1)), Grp(Open, D(1), Minus, F.Id("Nz"), Close, Open, D(1), Minus, F.Id("z"), Close), Close),
        Row(
            Quad, Sp, Land, Sp, Open, Forall, Sp, Open, F.Id("L"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close,
            Comma, SemiSpace, D(1), Sp, Leq, Sp, F.Id("L"), Sp, Rightarrow, Sp, Lvert, Sp, Op("Stacks"), Underscore,
            Grp(F.Id("i"), Underscore, Grp(D(0)), Comma, Sp, F.Id("q")), Open, F.Id("L"), Close, Sp, Rvert, Eq, D(2),
            Caret, Grp(F.Id("m")), F.Id("N"), Caret, Grp(F.Id("L")), Close),
        Row(
            Quad, Sp, Land, Sp, Lim, Underscore, Grp(F.Id("L"), Sp, To, Sp, Infty), Sp, Frac, Grp(Log, Sp, Lvert, Sp,
            Op("Stacks"), Underscore, Grp(F.Id("i"), Underscore, Grp(D(0)), Comma, Sp, F.Id("q")), Open, F.Id("L"),
            Close, Sp, Rvert), Grp(F.Id("L")), Eq, F.Id("m"), Open, F.Id("m"), Minus, D(1), Close, Log, Sp, D(2)),
        Row(
            Quad, Sp, Land, Sp, Forall, Sp, Open, F.Id("R"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Comma,
            SemiSpace, Neg, Sp, Op("Conj"), Open, Op("TowerShift"), Underscore, Grp(F.Id("i"), Underscore, Grp(D(0)),
            Comma, Sp, F.Id("q")), Comma, Sp, OpenBrace, D(1), Comma, Sp, Dot, Dot, Dot, Comma, Sp, F.Id("R"),
            CloseBrace, Caret, Grp(Mathbb, Grp(F.Id("Z"))), Close));

    private static Formula UnfilledShiftFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("I"), Sp, Colon, Sp, Op("Type"), Close, OpenBracket, Op("Finite"), Open, F.Id("I"),
            Close, CloseBracket, Open, F.Id("i"), Underscore, Grp(D(0)), Sp, Colon, Sp, F.Id("I"), Close, Open,
            F.Id("c"), Sp, Colon, Sp, Mathbb, Grp(F.Id("B")), Close, Open, F.Id("q"), Sp, Colon, Sp, Open, F.Id("I"),
            Sp, To, Sp, Mathbb, Grp(F.Id("B")), Close, Sp, To, Sp, Mathbb, Grp(F.Id("B")), Close, Comma, SemiSpace,
            F.Id("q"), Eq, Op("allEq"), Underscore, Grp(F.Id("c")), Sp, Rightarrow),
        Row(
            Quad, Sp, Op("Unfilled"), Underscore, Grp(F.Id("i"), Underscore, Grp(D(0)), Comma, Sp, F.Id("c")), Eq,
            OpenBrace, F.Id("w"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Sp, To, Sp, F.Id("I"), Sp, To, Sp, F.Id("I"),
            Sp, To, Sp, Mathbb, Grp(F.Id("B")), Sp, Mid, Sp, Op("Tower"), Underscore, Grp(F.Id("i"), Underscore,
            Grp(D(0)), Comma, Sp, F.Id("q")), Open, F.Id("w"), Close, Sp, Land, Sp, Forall, Sp, Open, F.Id("k"), Sp,
            Colon, Sp, Mathbb, Grp(F.Id("Z")), Close, Comma, SemiSpace, Neg, Sp, Op("Full"), Underscore,
            Grp(F.Id("c")), Open, F.Id("w"), Underscore, Grp(F.Id("k")), Close, CloseBrace));

    private static Formula SplitAllEqFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("I"), Sp, Colon, Sp, Op("Type"), Close, OpenBracket, Op("Finite"), Open, F.Id("I"),
            Close, CloseBracket, Open, F.Id("i"), Underscore, Grp(D(0)), Sp, Colon, Sp, F.Id("I"), Close, Open,
            F.Id("c"), Sp, Colon, Sp, Mathbb, Grp(F.Id("B")), Close, Open, F.Id("q"), Sp, Colon, Sp, Open, F.Id("I"),
            Sp, To, Sp, Mathbb, Grp(F.Id("B")), Close, Sp, To, Sp, Mathbb, Grp(F.Id("B")), Close, Comma, SemiSpace,
            F.Id("q"), Eq, Op("allEq"), Underscore, Grp(F.Id("c")), Sp, Rightarrow),
        Row(
            Quad, Sp, Op("Unfilled"), Underscore, Grp(F.Id("i"), Underscore, Grp(D(0)), Comma, Sp, F.Id("c")), Eq,
            OpenBrace, F.Id("w"), Sp, Mid, Sp, Op("Tower"), Underscore, Grp(F.Id("i"), Underscore, Grp(D(0)), Comma,
            Sp, F.Id("q")), Open, F.Id("w"), Close, Sp, Land, Sp, Forall, Sp, Open, F.Id("k"), Sp, Colon, Sp, Mathbb,
            Grp(F.Id("Z")), Close, Comma, SemiSpace, F.Id("w"), Underscore, Grp(F.Id("k")), Open, F.Id("i"),
            Underscore, Grp(D(0)), Comma, Sp, F.Id("i"), Underscore, Grp(D(0)), Close, Eq, D(1), Minus, F.Id("c"),
            CloseBrace),
        Row(
            Quad, Sp, Land, Sp, Open, Exists, Sp, F.Id("e"), Sp, InMacro, Sp, Op("Homeo"), Open, Op("Unfilled"),
            Underscore, Grp(F.Id("i"), Underscore, Grp(D(0)), Comma, Sp, F.Id("c")), Comma, Sp, Op("Body"), Open,
            Mathbb, Grp(F.Id("B")), Comma, Sp, F.Id("i"), Underscore, Grp(D(0)), Close, Caret, Grp(Mathbb,
            Grp(F.Id("Z"))), Close, Comma, SemiSpace, Open, Forall, Sp, F.Id("w"), Sp, InMacro, Sp, Op("Unfilled"),
            Underscore, Grp(F.Id("i"), Underscore, Grp(D(0)), Comma, Sp, F.Id("c")), Comma, SemiSpace, Forall, Sp,
            Open, F.Id("k"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Close, Comma, SemiSpace, F.Id("e"), Open,
            F.Id("w"), Close, Underscore, Grp(F.Id("k")), Eq, Beta, Open, F.Id("w"), Underscore, Grp(F.Id("k")),
            Close, Close),
        Row(
            Quad, Sp, Quad, Sp, Land, Sp, Forall, Sp, F.Id("w"), Sp, InMacro, Sp, Op("Unfilled"), Underscore,
            Grp(F.Id("i"), Underscore, Grp(D(0)), Comma, Sp, F.Id("c")), Comma, SemiSpace, F.Id("e"), Open,
            SigmaLower, Sp, F.Id("w"), Close, Eq, SigmaLower, Open, F.Id("e"), Open, F.Id("w"), Close, Close, Close),
        Row(
            Quad, Sp, Land, Sp, Open, Forall, Sp, Open, F.Id("w"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Sp, To, Sp,
            F.Id("I"), Sp, To, Sp, F.Id("I"), Sp, To, Sp, Mathbb, Grp(F.Id("B")), Close, Open, F.Id("n"), Sp, Colon,
            Sp, Mathbb, Grp(F.Id("Z")), Close, Comma, SemiSpace, Op("Tower"), Underscore, Grp(F.Id("i"), Underscore,
            Grp(D(0)), Comma, Sp, F.Id("q")), Open, F.Id("w"), Close, Sp, Land, Sp, Open, Exists, Sp, Open, F.Id("k"),
            Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Close, Comma, SemiSpace, Op("Full"), Underscore, Grp(F.Id("c")),
            Open, F.Id("w"), Underscore, Grp(F.Id("k")), Close, Close, Sp, Rightarrow, Sp, Op("Tower"), Underscore,
            Grp(F.Id("i"), Underscore, Grp(D(0)), Comma, Sp, F.Id("q")), Open, SigmaLower, Caret, Grp(F.Id("n")),
            F.Id("w"), Close, Sp, Land, Sp, Exists, Sp, Open, F.Id("k"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Close,
            Comma, SemiSpace, Op("Full"), Underscore, Grp(F.Id("c")), Open, Open, SigmaLower, Caret, Grp(F.Id("n")),
            F.Id("w"), Close, Underscore, Grp(F.Id("k")), Close, Close),
        Row(
            Quad, Sp, Land, Sp, Open, Forall, Sp, Open, F.Id("w"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Sp, To, Sp,
            F.Id("I"), Sp, To, Sp, F.Id("I"), Sp, To, Sp, Mathbb, Grp(F.Id("B")), Close, Comma, SemiSpace,
            Op("Tower"), Underscore, Grp(F.Id("i"), Underscore, Grp(D(0)), Comma, Sp, F.Id("q")), Open, F.Id("w"),
            Close, Sp, Rightarrow, Sp, Forall, Sp, Open, F.Id("k"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Close,
            Comma, SemiSpace, Op("Full"), Underscore, Grp(F.Id("c")), Open, F.Id("w"), Underscore, Grp(F.Id("k")),
            Close, Sp, Rightarrow, Sp, Forall, Sp, Open, F.Id("j"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Close,
            Comma, SemiSpace, F.Id("j"), Sp, Leq, Sp, F.Id("k"), Sp, Rightarrow, Sp, Op("Full"), Underscore,
            Grp(F.Id("c")), Open, F.Id("w"), Underscore, Grp(F.Id("j")), Close, Close),
        Row(
            Quad, Sp, Land, Sp, Op("BijOn"), Open, F.Id("w"), Sp, Mapsto, Sp, Open, Beta, Open, F.Id("w"), Underscore,
            Grp(F.Id("k")), Close, Close, Underscore, Grp(F.Id("k"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("Z"))), Comma,
            Sp, OpenBrace, F.Id("w"), Sp, Mid, Sp, Op("Tower"), Underscore, Grp(F.Id("i"), Underscore, Grp(D(0)),
            Comma, Sp, F.Id("q")), Open, F.Id("w"), Close, Sp, Land, Sp, Exists, Sp, Open, F.Id("k"), Sp, Colon, Sp,
            Mathbb, Grp(F.Id("Z")), Close, Comma, SemiSpace, Op("Full"), Underscore, Grp(F.Id("c")), Open, F.Id("w"),
            Underscore, Grp(F.Id("k")), Close, CloseBrace, Comma, Sp, OpenBrace, F.Id("b"), Sp, Colon, Sp, Mathbb,
            Grp(F.Id("Z")), Sp, To, Sp, Op("Body"), Open, Mathbb, Grp(F.Id("B")), Comma, Sp, F.Id("i"), Underscore,
            Grp(D(0)), Close, Sp, Mid, Sp, Exists, Sp, Open, F.Id("l"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Close,
            Comma, SemiSpace, Forall, Sp, Open, F.Id("k"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Close, Comma,
            SemiSpace, F.Id("k"), Sp, Leq, Sp, F.Id("l"), Sp, Rightarrow, Sp, Op("Full"), Underscore, Grp(F.Id("c")),
            Open, F.Id("b"), Underscore, Grp(F.Id("k")), Close, CloseBrace, Close));

    private static Formula MeasureFilledNotFullFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("I"), Sp, Colon, Sp, Op("Type"), Close, OpenBracket, Op("Finite"), Open, F.Id("I"),
            Close, CloseBracket, Open, F.Id("i"), Underscore, Grp(D(0)), Sp, Colon, Sp, F.Id("I"), Close, Open,
            F.Id("c"), Sp, Colon, Sp, Mathbb, Grp(F.Id("B")), Close, Open, F.Id("q"), Sp, Colon, Sp, Open, F.Id("I"),
            Sp, To, Sp, Mathbb, Grp(F.Id("B")), Close, Sp, To, Sp, Mathbb, Grp(F.Id("B")), Close, Open, Mu, Sp, Colon,
            Sp, Op("Measure"), Open, Mathbb, Grp(F.Id("Z")), Sp, To, Sp, F.Id("I"), Sp, To, Sp, F.Id("I"), Sp, To, Sp,
            Mathbb, Grp(F.Id("B")), Close, Close, OpenBracket, Op("FiniteMeasure"), Open, Mu, Close, CloseBracket,
            Comma, SemiSpace, F.Id("q"), Eq, Op("allEq"), Underscore, Grp(F.Id("c")), Sp, Rightarrow, Sp, Open,
            Forall, Sp, Open, F.Id("E"), Sp, Colon, Sp, Op("Set"), Open, Mathbb, Grp(F.Id("Z")), Sp, To, Sp,
            F.Id("I"), Sp, To, Sp, F.Id("I"), Sp, To, Sp, Mathbb, Grp(F.Id("B")), Close, Close, Comma, SemiSpace,
            Op("Measurable"), Open, F.Id("E"), Close, Sp, Rightarrow, Sp, Mu, Open, OpenBrace, F.Id("w"), Sp, Mid, Sp,
            SigmaLower, Sp, F.Id("w"), Sp, InMacro, Sp, F.Id("E"), CloseBrace, Close, Eq, Mu, Open, F.Id("E"), Close,
            Close, Sp, Rightarrow),
        Row(
            Quad, Sp, Mu, Open, OpenBrace, F.Id("w"), Sp, Mid, Sp, Op("Tower"), Underscore, Grp(F.Id("i"), Underscore,
            Grp(D(0)), Comma, Sp, F.Id("q")), Open, F.Id("w"), Close, Sp, Land, Sp, Open, Exists, Sp, Open, F.Id("k"),
            Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Close, Comma, SemiSpace, Op("Full"), Underscore, Grp(F.Id("c")),
            Open, F.Id("w"), Underscore, Grp(F.Id("k")), Close, Close, Sp, Land, Sp, Neg, Sp, Forall, Sp, Open,
            F.Id("k"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Close, Comma, SemiSpace, Op("Full"), Underscore,
            Grp(F.Id("c")), Open, F.Id("w"), Underscore, Grp(F.Id("k")), Close, CloseBrace, Close, Eq, D(0)));
}
