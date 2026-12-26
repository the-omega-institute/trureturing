using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.ConceptDynamics.Coding.NestedTowers;

internal sealed class TowerCoordinatesDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/ConceptDynamics/Coding/NestedTowers/TowerCoordinates.";
    private static readonly LibraryNoteRef SymbolicDynamics =
        LibraryNoteRef.Create("D5/L/ConceptDynamics/lindmarcus2021symbolic");
    private static readonly LibraryNoteRef DefiniteAutomata =
        LibraryNoteRef.Create("D5/L/ConceptDynamics/perlesrabinshamir1963definite");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A tower of tiles is the same as a free sequence of bodies together with one hidden letter per "
        + "layer that the bodies drive; the bodies determine the tower exactly when all long composites of "
        + "these actions are constant.",
        H("Coordinates for towers of tiles"),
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
                Text("The tower is self-similar in the following sense: every tile is summarized by one row "
                    + "of the next tile. For a four by four by four block of voxels cut into eight octants, "
                    + "the readout can say whether an octant is completely filled, and the next block then "
                    + "shows the eight answers in one of its own octants.")),
            Paragraph(
                Text("All rows except the row "),
                M(F.Id("i"), Underscore, Grp(D(0))),
                Text(" can be chosen freely. The row "),
                M(F.Id("i"), Underscore, Grp(D(0))),
                Text(" is then forced, except that its own entry at "),
                M(F.Id("i"), Underscore, Grp(D(0))),
                Text(" depends on the row "),
                M(F.Id("i"), Underscore, Grp(D(0))),
                Text(" of the layer below, and so on without end. This page makes the remaining freedom "
                    + "explicit.")),
            Paragraph(
                Text("Square brackets list standing assumptions, for example that a set is finite or carries "
                    + "the discrete topology. Writing "),
                M(OpenBracket, Op("DecidableEq"), Open, F.Id("I"), Close, CloseBracket),
                Text(" means that equality of indices can be decided; in ordinary mathematics this is always "
                    + "so.")),
            Definition("tower-coordinates-is-tower", "IsTower", "Towers",
                IsTowerFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The row "),
                    M(F.Id("i"), Underscore, Grp(D(0))),
                    Text(" of the layer "),
                    M(F.Id("k"), Plus, D(1)),
                    Text(" is called the window. It contains one readout for each row of the layer "),
                    M(F.Id("k")),
                    Text("."))),
            Definition("tower-coordinates-body", "Body", "Bodies",
                BodyFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("A body is a table that has all rows except the row "),
                    M(F.Id("i"), Underscore, Grp(D(0))),
                    Text("."))),
            Definition("tower-coordinates-body-map", "body", "The body of a tile",
                BodyMapFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The map "),
                    M(Beta),
                    Text(" forgets the window."))),
            Definition("tower-coordinates-body-fibre", "bodyFibre", "Towers over a given sequence of bodies",
                BodyFibreFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("These are the towers that look alike outside the windows."))),
            Theorem("tower-coordinates-card-body", "card_body", "The number of bodies",
                CardBodyFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("With "),
                    M(F.Id("m")),
                    Text(" indices a body has "),
                    M(F.Id("m"), Minus, D(1)),
                    Text(" rows of "),
                    M(F.Id("m")),
                    Text(" letters. For an infinite alphabet both sides follow the convention that an "
                        + "infinite set has size zero."))),
            Definition("tower-coordinates-feed", "feed", "The action of a body on one letter",
                FeedFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The word "),
                    M(F.Id("u")),
                    Text(" is the window that a tile with body "),
                    M(F.Id("b")),
                    Text(" hands to the next layer if its own window has the readout "),
                    M(F.Id("a")),
                    Text(". The value is the readout of that next window. Below, "),
                    M(F.Id("g"), Underscore, Grp(F.Id("b"))),
                    Text(" abbreviates the map "),
                    M(
                        F.Id("a"), Sp, Mapsto, Sp, Op("feed"), Underscore, Grp(F.Id("i"), Underscore, Grp(D(0)),
                        Comma, Sp, F.Id("q")), Open, F.Id("b"), Comma, Sp, F.Id("a"), Close),
                    Text("."))),
            Definition("tower-coordinates-assemble", "assemble", "The tower with given bodies and hidden letters",
                AssembleFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The body of the layer "),
                    M(F.Id("k")),
                    Text(" is "),
                    M(F.Id("b"), Underscore, Grp(F.Id("k"))),
                    Text(". Its window is read off the body one layer below, except for the corner "),
                    M(Open, F.Id("i"), Underscore, Grp(D(0)), Comma, Sp, F.Id("i"), Underscore, Grp(D(0)), Close),
                    Text(", which is a hidden letter."))),
            Theorem("tower-coordinates-inv-on-assemble", "invOn_assemble", "Towers are bodies with an orbit",
                InvOnAssembleFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("An orbit "),
                    M(F.Id("y"), Sp, InMacro, Sp, Op("Orb"), Underscore, Grp(F.Id("g")), Open, F.Id("b"), Close),
                    Text(" is a sequence of letters with "),
                    M(
                        F.Id("y"), Underscore, Grp(F.Id("k"), Plus, D(1)), Eq, F.Id("g"), Underscore, Grp(F.Id("b"),
                        Underscore, Grp(F.Id("k"))), Open, F.Id("y"), Underscore, Grp(F.Id("k")), Close),
                    Text(" for all "),
                    M(F.Id("k")),
                    Text(". The map "),
                    M(F.Id("C")),
                    Text(" sends a tower to its bodies and to the readouts "),
                    M(F.Id("y"), Underscore, Grp(F.Id("k"))),
                    Text(" of its windows. It is a bijection onto the pairs of a body sequence and an orbit "
                        + "over it, and "),
                    M(Op("InvOn")),
                    Text(" says that "),
                    M(Op("asm")),
                    Text(" is its two-sided inverse there. The bodies are arbitrary. The towers over a body "
                        + "sequence "),
                    M(F.Id("b")),
                    Text(" correspond one to one to the orbits over "),
                    M(F.Id("b")),
                    Text(".")),
                Paragraph(
                    Text("The general count of orbits therefore applies. Over a finite nonempty alphabet "
                        + "every body sequence belongs to at least one and at most "),
                    M(Lvert, Sp, F.Id("A"), Sp, Rvert),
                    Text(" towers, and their exact number is the largest number of hidden letters that all "
                        + "finite pasts allow at one time.")),
                Paragraph(
                    Text("By the tower law the cell "),
                    M(Open, F.Id("i"), Underscore, Grp(D(0)), Comma, Sp, F.Id("j"), Close),
                    Text(" of the layer "),
                    M(F.Id("k")),
                    Text(" is "),
                    M(
                        F.Id("q"), Open, F.Id("w"), Underscore, Grp(F.Id("k"), Minus, D(1)), Open, F.Id("j"), Comma,
                        Sp, Cdot, Close, Close),
                    Text(". For "),
                    M(F.Id("j"), Sp, Neq, Sp, F.Id("i"), Underscore, Grp(D(0))),
                    Text(" this is a readout of the body one layer below, and for "),
                    M(F.Id("j"), Eq, F.Id("i"), Underscore, Grp(D(0))),
                    Text(" it is "),
                    M(F.Id("y"), Underscore, Grp(F.Id("k"), Minus, D(1))),
                    Text(". Applying "),
                    M(F.Id("q")),
                    Text(" to the window gives the rule for "),
                    M(F.Id("y")),
                    Text("."))),
            Theorem("tower-coordinates-inj-on-body-iff", "injOn_body_iff", "When the bodies determine the tower",
                InjOnBodyIffFormula(), AssessedProvenance.FromRepo(DefiniteAutomata),
                Paragraph(
                    Text("For a list "),
                    M(
                        F.Id("u"), Eq, OpenBracket, F.Id("u"), Underscore, Grp(D(1)), Comma, Sp, Dot, Dot, Dot, Comma,
                        Sp, F.Id("u"), Underscore, Grp(F.Id("n")), CloseBracket),
                    Text(" of bodies, "),
                    M(F.Id("g"), Underscore, Grp(F.Id("u"))),
                    Text(" is the composite that applies "),
                    M(F.Id("g"), Underscore, Grp(F.Id("u"), Underscore, Grp(D(1)))),
                    Text(" first. Two different towers never have the same bodies exactly when all "
                        + "composites of "),
                    M(F.Id("n")),
                    Text(" maps "),
                    M(F.Id("g"), Underscore, Grp(F.Id("b"))),
                    Text(" are constant, for any one length "),
                    M(F.Id("n"), Sp, Geq, Sp, Lvert, Sp, F.Id("A"), Sp, Rvert, Minus, D(1)),
                    Text(". Then each layer is a function of the bodies of the layers "),
                    M(
                        F.Id("k"), Minus, Lvert, Sp, F.Id("A"), Sp, Rvert, Comma, Sp, Dot, Dot, Dot, Comma, Sp,
                        F.Id("k")),
                    Text(".")),
                Paragraph(
                    Text("Injectivity of the body map means that no body sequence carries two orbits of the "
                        + "hidden letter. The general criterion for orbits gives the first equivalence. The "
                        + "window of the layer "),
                    M(F.Id("k")),
                    Text(" needs the body "),
                    M(F.Id("b"), Underscore, Grp(F.Id("k"), Minus, D(1))),
                    Text(" and the letter "),
                    M(F.Id("y"), Underscore, Grp(F.Id("k"), Minus, D(1))),
                    Text(", and that letter depends on "),
                    M(Lvert, Sp, F.Id("A"), Sp, Rvert, Minus, D(1)),
                    Text(" further bodies."))),
            Theorem("tower-coordinates-exists-inj-on-body-and-nonconstant", "exists_injOn_body_and_nonconstant", "The length of the test cannot be shortened",
                ExistsInjOnBodyAndNonconstantFormula(), AssessedProvenance.FromRepo(DefiniteAutomata),
                Paragraph(
                    Text("Number the letters by "),
                    M(
                        D(0), Comma, Sp, D(1), Comma, Sp, Dot, Dot, Dot, Comma, Sp, Lvert, Sp, F.Id("A"), Sp, Rvert,
                        Minus, D(1)),
                    Text(" and let "),
                    M(
                        F.Id("q"), Open, F.Id("u"), Close, Eq, Max, Open, F.Id("u"), Open, F.Id("i"), Underscore,
                        Grp(D(0)), Close, Minus, D(1), Comma, Sp, D(0), Close),
                    Text(". Each body lowers the hidden letter by one until it reaches zero. After "),
                    M(Lvert, Sp, F.Id("A"), Sp, Rvert, Minus, D(2)),
                    Text(" steps the largest letter has become "),
                    M(D(1)),
                    Text(" and not yet "),
                    M(D(0)),
                    Text(", and one more step makes every composite constant."))),
            Definition("tower-coordinates-orbit-shift", "orbitShift", "The subshift of letter sequences with an orbit",
                OrbitShiftFormula(), AssessedProvenance.FromRepo(SymbolicDynamics),
                Paragraph(
                    Text("A sequence of pairs is identified with a pair of sequences. The set is closed and "
                        + "the shift maps it into itself."))),
            Definition("tower-coordinates-tower-shift", "towerShift", "The space of towers",
                TowerShiftFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("This is a two-sided subshift over the alphabet of tiles. The shift renumbers the "
                        + "layers."))),
            Theorem("tower-coordinates-tower-coordinates", "tower_coordinates", "The coordinates are a conjugacy",
                TowerCoordinatesFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("Here "),
                    M(Op("Homeo"), Open, F.Id("S"), Comma, Sp, F.Id("T"), Close),
                    Text(" is the set of homeomorphisms from "),
                    M(F.Id("S")),
                    Text(" onto "),
                    M(F.Id("T")),
                    Text(". The bijection between towers and bodies with an orbit is a homeomorphism that "
                        + "commutes with the shift "),
                    M(SigmaLower),
                    Text(". Its inverse has an explicit local formula, the one that defines "),
                    M(Op("asm")),
                    Text(". So the bodies of the layers "),
                    M(F.Id("k")),
                    Text(" and "),
                    M(F.Id("k"), Minus, D(1)),
                    Text(" determine every cell of the layer "),
                    M(F.Id("k")),
                    Text(" except the corner "),
                    M(
                        F.Id("w"), Underscore, Grp(F.Id("k")), Open, F.Id("i"), Underscore, Grp(D(0)), Comma, Sp,
                        F.Id("i"), Underscore, Grp(D(0)), Close, Eq, F.Id("y"), Underscore, Grp(F.Id("k"), Minus,
                        D(1))),
                    Text(".")),
                Paragraph(
                    Text("Every coordinate of either map depends on at most two consecutive layers, which "
                        + "gives continuity. In the language of dynamical systems, the space of towers is the "
                        + "space of two-sided orbits of a skew product over the full shift of bodies with "
                        + "fibre "),
                    M(F.Id("A")),
                    Text("."))),
            Theorem("tower-coordinates-exists-homeomorph-of-inj-on-body", "exists_homeomorph_of_injOn_body", "Towers determined by their bodies form a full shift",
                ExistsHomeomorphOfInjOnBodyFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("Every body sequence comes from a tower, so an injective body map is a bijection "
                        + "onto the full shift over the set of bodies. It acts letter by letter, hence it is "
                        + "a conjugacy."))))));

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

    private static Formula IsTowerFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("A"), Comma, Sp, F.Id("I"), Sp, Colon, Sp, Op("Type"), Close, Open, F.Id("i"),
            Underscore, Grp(D(0)), Sp, Colon, Sp, F.Id("I"), Close, Open, F.Id("q"), Sp, Colon, Sp, Open, F.Id("I"),
            Sp, To, Sp, F.Id("A"), Close, Sp, To, Sp, F.Id("A"), Close, Open, F.Id("w"), Sp, Colon, Sp, Mathbb,
            Grp(F.Id("Z")), Sp, To, Sp, F.Id("I"), Sp, To, Sp, F.Id("I"), Sp, To, Sp, F.Id("A"), Close, Comma),
        Row(
            Quad, Sp, Op("Tower"), Underscore, Grp(F.Id("i"), Underscore, Grp(D(0)), Comma, Sp, F.Id("q")), Open,
            F.Id("w"), Close, Sp, Leftrightarrow, Sp, Forall, Sp, Open, F.Id("k"), Sp, Colon, Sp, Mathbb,
            Grp(F.Id("Z")), Close, Open, F.Id("j"), Sp, Colon, Sp, F.Id("I"), Close, Comma, SemiSpace, F.Id("w"),
            Underscore, Grp(F.Id("k"), Plus, D(1)), Open, F.Id("i"), Underscore, Grp(D(0)), Comma, Sp, F.Id("j"),
            Close, Eq, F.Id("q"), Open, F.Id("w"), Underscore, Grp(F.Id("k")), Open, F.Id("j"), Comma, Sp, Cdot,
            Close, Close));

    private static Formula BodyFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("A"), Comma, Sp, F.Id("I"), Sp, Colon, Sp, Op("Type"), Close, Open, F.Id("i"),
            Underscore, Grp(D(0)), Sp, Colon, Sp, F.Id("I"), Close, Comma, SemiSpace, Op("Body"), Open, F.Id("A"),
            Comma, Sp, F.Id("i"), Underscore, Grp(D(0)), Close, Eq, OpenBrace, F.Id("i"), Sp, InMacro, Sp, F.Id("I"),
            Sp, Mid, Sp, F.Id("i"), Sp, Neq, Sp, F.Id("i"), Underscore, Grp(D(0)), CloseBrace, Sp, To, Sp, F.Id("I"),
            Sp, To, Sp, F.Id("A")));

    private static Formula BodyMapFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("A"), Comma, Sp, F.Id("I"), Sp, Colon, Sp, Op("Type"), Close, Open, F.Id("i"),
            Underscore, Grp(D(0)), Sp, Colon, Sp, F.Id("I"), Close, Open, F.Id("t"), Sp, Colon, Sp, F.Id("I"), Sp, To,
            Sp, F.Id("I"), Sp, To, Sp, F.Id("A"), Close, Open, F.Id("i"), Comma, Sp, F.Id("j"), Sp, Colon, Sp,
            F.Id("I"), Close, Comma, SemiSpace, F.Id("i"), Sp, Neq, Sp, F.Id("i"), Underscore, Grp(D(0)), Sp,
            Rightarrow, Sp, Beta, Open, F.Id("t"), Close, Open, F.Id("i"), Comma, Sp, F.Id("j"), Close, Eq, F.Id("t"),
            Open, F.Id("i"), Comma, Sp, F.Id("j"), Close));

    private static Formula BodyFibreFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("A"), Comma, Sp, F.Id("I"), Sp, Colon, Sp, Op("Type"), Close, Open, F.Id("i"),
            Underscore, Grp(D(0)), Sp, Colon, Sp, F.Id("I"), Close, Open, F.Id("q"), Sp, Colon, Sp, Open, F.Id("I"),
            Sp, To, Sp, F.Id("A"), Close, Sp, To, Sp, F.Id("A"), Close, Open, F.Id("b"), Sp, Colon, Sp, Mathbb,
            Grp(F.Id("Z")), Sp, To, Sp, Op("Body"), Open, F.Id("A"), Comma, Sp, F.Id("i"), Underscore, Grp(D(0)),
            Close, Close, Comma),
        Row(
            Quad, Sp, Op("Fib"), Underscore, Grp(F.Id("i"), Underscore, Grp(D(0)), Comma, Sp, F.Id("q")), Open,
            F.Id("b"), Close, Eq, OpenBrace, F.Id("w"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Sp, To, Sp, F.Id("I"),
            Sp, To, Sp, F.Id("I"), Sp, To, Sp, F.Id("A"), Sp, Mid, Sp, Op("Tower"), Underscore, Grp(F.Id("i"),
            Underscore, Grp(D(0)), Comma, Sp, F.Id("q")), Open, F.Id("w"), Close, Sp, Land, Sp, Forall, Sp, Open,
            F.Id("k"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Close, Comma, SemiSpace, Beta, Open, F.Id("w"),
            Underscore, Grp(F.Id("k")), Close, Eq, F.Id("b"), Underscore, Grp(F.Id("k")), CloseBrace));

    private static Formula CardBodyFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("A"), Comma, Sp, F.Id("I"), Sp, Colon, Sp, Op("Type"), Close, OpenBracket,
            Op("Finite"), Open, F.Id("I"), Close, CloseBracket, Open, F.Id("i"), Underscore, Grp(D(0)), Sp, Colon, Sp,
            F.Id("I"), Close, Comma, SemiSpace, Lvert, Sp, Op("Body"), Open, F.Id("A"), Comma, Sp, F.Id("i"),
            Underscore, Grp(D(0)), Close, Sp, Rvert, Eq, Lvert, Sp, F.Id("A"), Sp, Rvert, Caret, Grp(Lvert, Sp,
            F.Id("I"), Sp, Rvert, Sp, Open, Lvert, Sp, F.Id("I"), Sp, Rvert, Minus, D(1), Close)));

    private static Formula FeedFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("A"), Comma, Sp, F.Id("I"), Sp, Colon, Sp, Op("Type"), Close, OpenBracket,
            Op("DecidableEq"), Open, F.Id("I"), Close, CloseBracket, Open, F.Id("i"), Underscore, Grp(D(0)), Sp,
            Colon, Sp, F.Id("I"), Close, Open, F.Id("q"), Sp, Colon, Sp, Open, F.Id("I"), Sp, To, Sp, F.Id("A"),
            Close, Sp, To, Sp, F.Id("A"), Close, Open, F.Id("b"), Sp, Colon, Sp, Op("Body"), Open, F.Id("A"), Comma,
            Sp, F.Id("i"), Underscore, Grp(D(0)), Close, Close, Open, F.Id("a"), Sp, Colon, Sp, F.Id("A"), Close,
            Open, F.Id("u"), Sp, Colon, Sp, F.Id("I"), Sp, To, Sp, F.Id("A"), Close, Comma),
        Row(
            Quad, Sp, F.Id("u"), Open, F.Id("i"), Underscore, Grp(D(0)), Close, Eq, F.Id("a"), Sp, Land, Sp, Open,
            Forall, Sp, Open, F.Id("j"), Sp, Colon, Sp, F.Id("I"), Close, Comma, SemiSpace, F.Id("j"), Sp, Neq, Sp,
            F.Id("i"), Underscore, Grp(D(0)), Sp, Rightarrow, Sp, F.Id("u"), Open, F.Id("j"), Close, Eq, F.Id("q"),
            Open, F.Id("b"), Open, F.Id("j"), Comma, Sp, Cdot, Close, Close, Close, Sp, Rightarrow, Sp, Op("feed"),
            Underscore, Grp(F.Id("i"), Underscore, Grp(D(0)), Comma, Sp, F.Id("q")), Open, F.Id("b"), Comma, Sp,
            F.Id("a"), Close, Eq, F.Id("q"), Open, F.Id("u"), Close));

    private static Formula AssembleFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("A"), Comma, Sp, F.Id("I"), Sp, Colon, Sp, Op("Type"), Close, OpenBracket,
            Op("DecidableEq"), Open, F.Id("I"), Close, CloseBracket, Open, F.Id("i"), Underscore, Grp(D(0)), Sp,
            Colon, Sp, F.Id("I"), Close, Open, F.Id("q"), Sp, Colon, Sp, Open, F.Id("I"), Sp, To, Sp, F.Id("A"),
            Close, Sp, To, Sp, F.Id("A"), Close, Open, F.Id("b"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Sp, To, Sp,
            Op("Body"), Open, F.Id("A"), Comma, Sp, F.Id("i"), Underscore, Grp(D(0)), Close, Close, Open, F.Id("y"),
            Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Sp, To, Sp, F.Id("A"), Close, Open, F.Id("k"), Sp, Colon, Sp,
            Mathbb, Grp(F.Id("Z")), Close, Comma),
        Row(
            Quad, Sp, Open, Forall, Sp, Open, F.Id("i"), Comma, Sp, F.Id("j"), Sp, Colon, Sp, F.Id("I"), Close, Comma,
            SemiSpace, F.Id("i"), Sp, Neq, Sp, F.Id("i"), Underscore, Grp(D(0)), Sp, Rightarrow, Sp, Op("asm"), Open,
            F.Id("b"), Comma, Sp, F.Id("y"), Close, Underscore, Grp(F.Id("k")), Open, F.Id("i"), Comma, Sp, F.Id("j"),
            Close, Eq, F.Id("b"), Underscore, Grp(F.Id("k")), Open, F.Id("i"), Comma, Sp, F.Id("j"), Close, Close),
        Row(
            Quad, Sp, Land, Sp, Open, Forall, Sp, Open, F.Id("j"), Sp, Colon, Sp, F.Id("I"), Close, Comma, SemiSpace,
            F.Id("j"), Sp, Neq, Sp, F.Id("i"), Underscore, Grp(D(0)), Sp, Rightarrow, Sp, Op("asm"), Open, F.Id("b"),
            Comma, Sp, F.Id("y"), Close, Underscore, Grp(F.Id("k")), Open, F.Id("i"), Underscore, Grp(D(0)), Comma,
            Sp, F.Id("j"), Close, Eq, F.Id("q"), Open, F.Id("b"), Underscore, Grp(F.Id("k"), Minus, D(1)), Open,
            F.Id("j"), Comma, Sp, Cdot, Close, Close, Close),
        Row(
            Quad, Sp, Land, Sp, Op("asm"), Open, F.Id("b"), Comma, Sp, F.Id("y"), Close, Underscore, Grp(F.Id("k")),
            Open, F.Id("i"), Underscore, Grp(D(0)), Comma, Sp, F.Id("i"), Underscore, Grp(D(0)), Close, Eq, F.Id("y"),
            Underscore, Grp(F.Id("k"), Minus, D(1))));

    private static Formula InvOnAssembleFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("A"), Comma, Sp, F.Id("I"), Sp, Colon, Sp, Op("Type"), Close, OpenBracket,
            Op("DecidableEq"), Open, F.Id("I"), Close, CloseBracket, Open, F.Id("i"), Underscore, Grp(D(0)), Sp,
            Colon, Sp, F.Id("I"), Close, Open, F.Id("q"), Sp, Colon, Sp, Open, F.Id("I"), Sp, To, Sp, F.Id("A"),
            Close, Sp, To, Sp, F.Id("A"), Close, Open, F.Id("g"), Sp, Colon, Sp, Op("Body"), Open, F.Id("A"), Comma,
            Sp, F.Id("i"), Underscore, Grp(D(0)), Close, Sp, To, Sp, F.Id("A"), Sp, To, Sp, F.Id("A"), Close, Open,
            F.Id("C"), Sp, Colon, Sp, Open, Mathbb, Grp(F.Id("Z")), Sp, To, Sp, F.Id("I"), Sp, To, Sp, F.Id("I"), Sp,
            To, Sp, F.Id("A"), Close, Sp, To, Sp, Open, Mathbb, Grp(F.Id("Z")), Sp, To, Sp, Op("Body"), Open,
            F.Id("A"), Comma, Sp, F.Id("i"), Underscore, Grp(D(0)), Close, Close, Sp, Times, Sp, Open, Mathbb,
            Grp(F.Id("Z")), Sp, To, Sp, F.Id("A"), Close, Close, Comma),
        Row(
            Quad, Sp, F.Id("g"), Eq, Op("feed"), Underscore, Grp(F.Id("i"), Underscore, Grp(D(0)), Comma, Sp,
            F.Id("q")), Sp, Rightarrow, Sp, Open, Forall, Sp, Open, F.Id("w"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")),
            Sp, To, Sp, F.Id("I"), Sp, To, Sp, F.Id("I"), Sp, To, Sp, F.Id("A"), Close, Comma, SemiSpace, F.Id("C"),
            Open, F.Id("w"), Close, Eq, Open, Open, Beta, Open, F.Id("w"), Underscore, Grp(F.Id("k")), Close, Close,
            Underscore, Grp(F.Id("k"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("Z"))), Comma, Sp, Open, F.Id("q"), Open,
            F.Id("w"), Underscore, Grp(F.Id("k")), Open, F.Id("i"), Underscore, Grp(D(0)), Comma, Sp, Cdot, Close,
            Close, Close, Underscore, Grp(F.Id("k"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("Z"))), Close, Close, Sp,
            Rightarrow),
        Row(
            Quad, Sp, Op("BijOn"), Open, F.Id("C"), Comma, Sp, OpenBrace, F.Id("w"), Sp, Mid, Sp, Op("Tower"),
            Underscore, Grp(F.Id("i"), Underscore, Grp(D(0)), Comma, Sp, F.Id("q")), Open, F.Id("w"), Close,
            CloseBrace, Comma, Sp, OpenBrace, Open, F.Id("b"), Comma, Sp, F.Id("y"), Close, Sp, Mid, Sp, F.Id("y"),
            Sp, InMacro, Sp, Op("Orb"), Underscore, Grp(F.Id("g")), Open, F.Id("b"), Close, CloseBrace, Close),
        Row(
            Quad, Sp, Land, Sp, Op("InvOn"), Open, Op("asm"), Comma, Sp, F.Id("C"), Comma, Sp, OpenBrace, F.Id("w"),
            Sp, Mid, Sp, Op("Tower"), Underscore, Grp(F.Id("i"), Underscore, Grp(D(0)), Comma, Sp, F.Id("q")), Open,
            F.Id("w"), Close, CloseBrace, Comma, Sp, OpenBrace, Open, F.Id("b"), Comma, Sp, F.Id("y"), Close, Sp, Mid,
            Sp, F.Id("y"), Sp, InMacro, Sp, Op("Orb"), Underscore, Grp(F.Id("g")), Open, F.Id("b"), Close, CloseBrace,
            Close),
        Row(
            Quad, Sp, Land, Sp, Forall, Sp, Open, F.Id("b"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Sp, To, Sp,
            Op("Body"), Open, F.Id("A"), Comma, Sp, F.Id("i"), Underscore, Grp(D(0)), Close, Close, Comma, SemiSpace,
            Op("Fib"), Underscore, Grp(F.Id("i"), Underscore, Grp(D(0)), Comma, Sp, F.Id("q")), Open, F.Id("b"),
            Close, Eq, OpenBrace, Op("asm"), Open, F.Id("b"), Comma, Sp, F.Id("y"), Close, Sp, Mid, Sp, F.Id("y"), Sp,
            InMacro, Sp, Op("Orb"), Underscore, Grp(F.Id("g")), Open, F.Id("b"), Close, CloseBrace),
        Row(
            Quad, Sp, Quad, Sp, Land, Sp, Lvert, Sp, Op("Fib"), Underscore, Grp(F.Id("i"), Underscore, Grp(D(0)),
            Comma, Sp, F.Id("q")), Open, F.Id("b"), Close, Sp, Rvert, Eq, Lvert, Sp, Op("Orb"), Underscore,
            Grp(F.Id("g")), Open, F.Id("b"), Close, Sp, Rvert));

    private static Formula InjOnBodyIffFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("A"), Comma, Sp, F.Id("I"), Sp, Colon, Sp, Op("Type"), Close, OpenBracket,
            Op("Finite"), Open, F.Id("A"), Close, CloseBracket, OpenBracket, Op("DecidableEq"), Open, F.Id("I"),
            Close, CloseBracket, Open, F.Id("i"), Underscore, Grp(D(0)), Sp, Colon, Sp, F.Id("I"), Close, Open,
            F.Id("q"), Sp, Colon, Sp, Open, F.Id("I"), Sp, To, Sp, F.Id("A"), Close, Sp, To, Sp, F.Id("A"), Close,
            Open, F.Id("g"), Sp, Colon, Sp, Op("Body"), Open, F.Id("A"), Comma, Sp, F.Id("i"), Underscore, Grp(D(0)),
            Close, Sp, To, Sp, F.Id("A"), Sp, To, Sp, F.Id("A"), Close, Open, F.Id("n"), Sp, Colon, Sp, Mathbb,
            Grp(F.Id("N")), Close, Comma, SemiSpace, F.Id("g"), Eq, Op("feed"), Underscore, Grp(F.Id("i"), Underscore,
            Grp(D(0)), Comma, Sp, F.Id("q")), Sp, Rightarrow, Sp, Lvert, Sp, F.Id("A"), Sp, Rvert, Minus, D(1), Sp,
            Leq, Sp, F.Id("n"), Sp, Rightarrow),
        Row(
            Quad, Sp, Open, Op("InjOn"), Open, F.Id("w"), Sp, Mapsto, Sp, Open, Beta, Open, F.Id("w"), Underscore,
            Grp(F.Id("k")), Close, Close, Underscore, Grp(F.Id("k"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("Z"))), Comma,
            Sp, OpenBrace, F.Id("w"), Sp, Mid, Sp, Op("Tower"), Underscore, Grp(F.Id("i"), Underscore, Grp(D(0)),
            Comma, Sp, F.Id("q")), Open, F.Id("w"), Close, CloseBrace, Close, Sp, Leftrightarrow),
        Row(
            Quad, Sp, Quad, Sp, Forall, Sp, Open, F.Id("u"), Sp, Colon, Sp, Op("List"), Open, Op("Body"), Open,
            F.Id("A"), Comma, Sp, F.Id("i"), Underscore, Grp(D(0)), Close, Close, Close, Comma, SemiSpace, Lvert, Sp,
            F.Id("u"), Sp, Rvert, Eq, F.Id("n"), Sp, Rightarrow, Sp, Forall, Sp, Open, F.Id("a"), Comma, Sp,
            F.Id("c"), Sp, Colon, Sp, F.Id("A"), Close, Comma, SemiSpace, F.Id("g"), Underscore, Grp(F.Id("u")), Open,
            F.Id("a"), Close, Eq, F.Id("g"), Underscore, Grp(F.Id("u")), Open, F.Id("c"), Close, Close),
        Row(
            Quad, Sp, Land, Sp, Open, Op("InjOn"), Open, F.Id("w"), Sp, Mapsto, Sp, Open, Beta, Open, F.Id("w"),
            Underscore, Grp(F.Id("k")), Close, Close, Underscore, Grp(F.Id("k"), Sp, InMacro, Sp, Mathbb,
            Grp(F.Id("Z"))), Comma, Sp, OpenBrace, F.Id("w"), Sp, Mid, Sp, Op("Tower"), Underscore, Grp(F.Id("i"),
            Underscore, Grp(D(0)), Comma, Sp, F.Id("q")), Open, F.Id("w"), Close, CloseBrace, Close, Sp,
            Leftrightarrow),
        Row(
            Quad, Sp, Quad, Sp, Forall, Sp, Open, F.Id("w"), Comma, Sp, F.Id("w"), Apos, Sp, Colon, Sp, Mathbb,
            Grp(F.Id("Z")), Sp, To, Sp, F.Id("I"), Sp, To, Sp, F.Id("I"), Sp, To, Sp, F.Id("A"), Close, Comma,
            SemiSpace, Op("Tower"), Underscore, Grp(F.Id("i"), Underscore, Grp(D(0)), Comma, Sp, F.Id("q")), Open,
            F.Id("w"), Close, Sp, Rightarrow, Sp, Op("Tower"), Underscore, Grp(F.Id("i"), Underscore, Grp(D(0)),
            Comma, Sp, F.Id("q")), Open, F.Id("w"), Apos, Close, Sp, Rightarrow, Sp, Forall, Sp, Open, F.Id("k"), Sp,
            Colon, Sp, Mathbb, Grp(F.Id("Z")), Close, Comma),
        Row(
            Quad, Sp, Quad, Sp, Quad, Sp, Open, Forall, Sp, Open, F.Id("j"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")),
            Close, Comma, SemiSpace, F.Id("k"), Minus, Lvert, Sp, F.Id("A"), Sp, Rvert, Sp, Leq, Sp, F.Id("j"), Sp,
            Land, Sp, F.Id("j"), Sp, Leq, Sp, F.Id("k"), Sp, Rightarrow, Sp, Beta, Open, F.Id("w"), Underscore,
            Grp(F.Id("j")), Close, Eq, Beta, Open, F.Id("w"), Apos, Underscore, Grp(F.Id("j")), Close, Close, Sp,
            Rightarrow, Sp, F.Id("w"), Underscore, Grp(F.Id("k")), Eq, F.Id("w"), Apos, Underscore, Grp(F.Id("k")),
            Close));

    private static Formula ExistsInjOnBodyAndNonconstantFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("A"), Comma, Sp, F.Id("I"), Sp, Colon, Sp, Op("Type"), Close, OpenBracket,
            Op("DecidableEq"), Open, F.Id("I"), Close, CloseBracket, Open, F.Id("i"), Underscore, Grp(D(0)), Sp,
            Colon, Sp, F.Id("I"), Close, Comma, SemiSpace, D(2), Sp, Leq, Sp, Lvert, Sp, F.Id("A"), Sp, Rvert, Sp,
            Rightarrow, Sp, Exists, Sp, Open, F.Id("q"), Sp, Colon, Sp, Open, F.Id("I"), Sp, To, Sp, F.Id("A"), Close,
            Sp, To, Sp, F.Id("A"), Close, Open, F.Id("g"), Sp, Colon, Sp, Op("Body"), Open, F.Id("A"), Comma, Sp,
            F.Id("i"), Underscore, Grp(D(0)), Close, Sp, To, Sp, F.Id("A"), Sp, To, Sp, F.Id("A"), Close, Comma,
            SemiSpace, F.Id("g"), Eq, Op("feed"), Underscore, Grp(F.Id("i"), Underscore, Grp(D(0)), Comma, Sp,
            F.Id("q"))),
        Row(
            Quad, Sp, Land, Sp, Op("InjOn"), Open, F.Id("w"), Sp, Mapsto, Sp, Open, Beta, Open, F.Id("w"), Underscore,
            Grp(F.Id("k")), Close, Close, Underscore, Grp(F.Id("k"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("Z"))), Comma,
            Sp, OpenBrace, F.Id("w"), Sp, Mid, Sp, Op("Tower"), Underscore, Grp(F.Id("i"), Underscore, Grp(D(0)),
            Comma, Sp, F.Id("q")), Open, F.Id("w"), Close, CloseBrace, Close),
        Row(
            Quad, Sp, Land, Sp, Exists, Sp, Open, F.Id("u"), Sp, Colon, Sp, Op("List"), Open, Op("Body"), Open,
            F.Id("A"), Comma, Sp, F.Id("i"), Underscore, Grp(D(0)), Close, Close, Close, Comma, SemiSpace, Lvert, Sp,
            F.Id("u"), Sp, Rvert, Eq, Lvert, Sp, F.Id("A"), Sp, Rvert, Minus, D(2), Sp, Land, Sp, Exists, Sp, Open,
            F.Id("a"), Comma, Sp, F.Id("c"), Sp, Colon, Sp, F.Id("A"), Close, Comma, SemiSpace, F.Id("g"), Underscore,
            Grp(F.Id("u")), Open, F.Id("a"), Close, Sp, Neq, Sp, F.Id("g"), Underscore, Grp(F.Id("u")), Open,
            F.Id("c"), Close));

    private static Formula OrbitShiftFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("A"), Comma, Sp, F.Id("B"), Sp, Colon, Sp, Op("Type"), Close, OpenBracket,
            Op("Topology"), Open, F.Id("A"), Close, CloseBracket, OpenBracket, Op("Discrete"), Open, F.Id("A"), Close,
            CloseBracket, OpenBracket, Op("Topology"), Open, F.Id("B"), Close, CloseBracket, OpenBracket,
            Op("Discrete"), Open, F.Id("B"), Close, CloseBracket, Open, F.Id("g"), Sp, Colon, Sp, F.Id("B"), Sp, To,
            Sp, F.Id("A"), Sp, To, Sp, F.Id("A"), Close, Comma),
        Row(
            Quad, Sp, Op("OrbitShift"), Open, F.Id("g"), Close, Eq, OpenBrace, Open, F.Id("b"), Comma, Sp, F.Id("y"),
            Close, Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Sp, To, Sp, F.Id("B"), Sp, Times, Sp, F.Id("A"), Sp, Mid,
            Sp, F.Id("y"), Sp, InMacro, Sp, Op("Orb"), Underscore, Grp(F.Id("g")), Open, F.Id("b"), Close, CloseBrace));

    private static Formula TowerShiftFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("A"), Comma, Sp, F.Id("I"), Sp, Colon, Sp, Op("Type"), Close, OpenBracket,
            Op("Topology"), Open, F.Id("A"), Close, CloseBracket, OpenBracket, Op("Discrete"), Open, F.Id("A"), Close,
            CloseBracket, OpenBracket, Op("Finite"), Open, F.Id("I"), Close, CloseBracket, Open, F.Id("i"),
            Underscore, Grp(D(0)), Sp, Colon, Sp, F.Id("I"), Close, Open, F.Id("q"), Sp, Colon, Sp, Open, F.Id("I"),
            Sp, To, Sp, F.Id("A"), Close, Sp, To, Sp, F.Id("A"), Close, Comma, SemiSpace, Op("TowerShift"),
            Underscore, Grp(F.Id("i"), Underscore, Grp(D(0)), Comma, Sp, F.Id("q")), Eq, OpenBrace, F.Id("w"), Sp,
            Colon, Sp, Mathbb, Grp(F.Id("Z")), Sp, To, Sp, F.Id("I"), Sp, To, Sp, F.Id("I"), Sp, To, Sp, F.Id("A"),
            Sp, Mid, Sp, Op("Tower"), Underscore, Grp(F.Id("i"), Underscore, Grp(D(0)), Comma, Sp, F.Id("q")), Open,
            F.Id("w"), Close, CloseBrace));

    private static Formula TowerCoordinatesFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("A"), Comma, Sp, F.Id("I"), Sp, Colon, Sp, Op("Type"), Close, OpenBracket,
            Op("Topology"), Open, F.Id("A"), Close, CloseBracket, OpenBracket, Op("Discrete"), Open, F.Id("A"), Close,
            CloseBracket, OpenBracket, Op("Finite"), Open, F.Id("I"), Close, CloseBracket, OpenBracket,
            Op("DecidableEq"), Open, F.Id("I"), Close, CloseBracket, Open, F.Id("i"), Underscore, Grp(D(0)), Sp,
            Colon, Sp, F.Id("I"), Close, Open, F.Id("q"), Sp, Colon, Sp, Open, F.Id("I"), Sp, To, Sp, F.Id("A"),
            Close, Sp, To, Sp, F.Id("A"), Close, Open, F.Id("g"), Sp, Colon, Sp, Op("Body"), Open, F.Id("A"), Comma,
            Sp, F.Id("i"), Underscore, Grp(D(0)), Close, Sp, To, Sp, F.Id("A"), Sp, To, Sp, F.Id("A"), Close, Comma,
            SemiSpace, F.Id("g"), Eq, Op("feed"), Underscore, Grp(F.Id("i"), Underscore, Grp(D(0)), Comma, Sp,
            F.Id("q")), Sp, Rightarrow),
        Row(
            Quad, Sp, Exists, Sp, F.Id("e"), Sp, InMacro, Sp, Op("Homeo"), Open, Op("TowerShift"), Underscore,
            Grp(F.Id("i"), Underscore, Grp(D(0)), Comma, Sp, F.Id("q")), Comma, Sp, Op("OrbitShift"), Open, F.Id("g"),
            Close, Close, Comma),
        Row(
            Quad, Sp, Quad, Sp, Open, Forall, Sp, F.Id("w"), Sp, InMacro, Sp, Op("TowerShift"), Underscore,
            Grp(F.Id("i"), Underscore, Grp(D(0)), Comma, Sp, F.Id("q")), Comma, SemiSpace, Forall, Sp, Open,
            F.Id("k"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Close, Comma, SemiSpace, F.Id("e"), Open, F.Id("w"),
            Close, Underscore, Grp(F.Id("k")), Eq, Open, Beta, Open, F.Id("w"), Underscore, Grp(F.Id("k")), Close,
            Comma, Sp, F.Id("q"), Open, F.Id("w"), Underscore, Grp(F.Id("k")), Open, F.Id("i"), Underscore, Grp(D(0)),
            Comma, Sp, Cdot, Close, Close, Close, Close),
        Row(
            Quad, Sp, Quad, Sp, Land, Sp, Open, Forall, Sp, Open, F.Id("b"), Comma, Sp, F.Id("y"), Close, Sp, InMacro,
            Sp, Op("OrbitShift"), Open, F.Id("g"), Close, Comma, SemiSpace, F.Id("e"), Caret, Grp(Minus, D(1)), Open,
            F.Id("b"), Comma, Sp, F.Id("y"), Close, Eq, Op("asm"), Open, F.Id("b"), Comma, Sp, F.Id("y"), Close, Close),
        Row(
            Quad, Sp, Quad, Sp, Land, Sp, Forall, Sp, F.Id("w"), Sp, InMacro, Sp, Op("TowerShift"), Underscore,
            Grp(F.Id("i"), Underscore, Grp(D(0)), Comma, Sp, F.Id("q")), Comma, SemiSpace, F.Id("e"), Open,
            SigmaLower, Sp, F.Id("w"), Close, Eq, SigmaLower, Open, F.Id("e"), Open, F.Id("w"), Close, Close));

    private static Formula ExistsHomeomorphOfInjOnBodyFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("A"), Comma, Sp, F.Id("I"), Sp, Colon, Sp, Op("Type"), Close, OpenBracket,
            Op("Nonempty"), Open, F.Id("A"), Close, CloseBracket, OpenBracket, Op("Finite"), Open, F.Id("A"), Close,
            CloseBracket, OpenBracket, Op("Topology"), Open, F.Id("A"), Close, CloseBracket, OpenBracket,
            Op("Discrete"), Open, F.Id("A"), Close, CloseBracket, OpenBracket, Op("Finite"), Open, F.Id("I"), Close,
            CloseBracket, Open, F.Id("i"), Underscore, Grp(D(0)), Sp, Colon, Sp, F.Id("I"), Close, Open, F.Id("q"),
            Sp, Colon, Sp, Open, F.Id("I"), Sp, To, Sp, F.Id("A"), Close, Sp, To, Sp, F.Id("A"), Close, Comma,
            SemiSpace, Op("InjOn"), Open, F.Id("w"), Sp, Mapsto, Sp, Open, Beta, Open, F.Id("w"), Underscore,
            Grp(F.Id("k")), Close, Close, Underscore, Grp(F.Id("k"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("Z"))), Comma,
            Sp, OpenBrace, F.Id("w"), Sp, Mid, Sp, Op("Tower"), Underscore, Grp(F.Id("i"), Underscore, Grp(D(0)),
            Comma, Sp, F.Id("q")), Open, F.Id("w"), Close, CloseBrace, Close, Sp, Rightarrow),
        Row(
            Quad, Sp, Exists, Sp, F.Id("e"), Sp, InMacro, Sp, Op("Homeo"), Open, Op("TowerShift"), Underscore,
            Grp(F.Id("i"), Underscore, Grp(D(0)), Comma, Sp, F.Id("q")), Comma, Sp, Op("Body"), Open, F.Id("A"),
            Comma, Sp, F.Id("i"), Underscore, Grp(D(0)), Close, Caret, Grp(Mathbb, Grp(F.Id("Z"))), Close, Comma),
        Row(
            Quad, Sp, Quad, Sp, Open, Forall, Sp, F.Id("w"), Sp, InMacro, Sp, Op("TowerShift"), Underscore,
            Grp(F.Id("i"), Underscore, Grp(D(0)), Comma, Sp, F.Id("q")), Comma, SemiSpace, Forall, Sp, Open,
            F.Id("k"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Close, Comma, SemiSpace, F.Id("e"), Open, F.Id("w"),
            Close, Underscore, Grp(F.Id("k")), Eq, Beta, Open, F.Id("w"), Underscore, Grp(F.Id("k")), Close, Close,
            Sp, Land, Sp, Forall, Sp, F.Id("w"), Sp, InMacro, Sp, Op("TowerShift"), Underscore, Grp(F.Id("i"),
            Underscore, Grp(D(0)), Comma, Sp, F.Id("q")), Comma, SemiSpace, F.Id("e"), Open, SigmaLower, Sp,
            F.Id("w"), Close, Eq, SigmaLower, Open, F.Id("e"), Open, F.Id("w"), Close, Close));
}
