using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Dynamics.Symbolic;

internal sealed class SkewProductOrbitsDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S1/Dynamics/Symbolic/SkewProductOrbits.";
    private static readonly LibraryNoteRef SymbolicDynamics =
        LibraryNoteRef.Create("D5/L/ConceptDynamics/lindmarcus2021symbolic");
    private static readonly LibraryNoteRef DefiniteAutomata =
        LibraryNoteRef.Create("D5/L/ConceptDynamics/perlesrabinshamir1963definite");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The bi-infinite orbits of finitely many states under a bi-infinite sequence of maps are finite in "
        + "number, their number is computed exactly, and at most one orbit exists for every sequence exactly "
        + "when all long composites are constant.",
        H("Orbits driven by a bi-infinite sequence of maps"),
        Blocks(
            Paragraph(
                Text("A machine has a finite set "),
                M(F.Id("A")),
                Text(" of states. Each letter "),
                M(F.Id("c")),
                Text(" of a second set "),
                M(F.Id("B")),
                Text(" acts on the states by a map "),
                M(F.Id("g"), Underscore, Grp(F.Id("c")), Sp, Colon, Sp, F.Id("A"), Sp, To, Sp, F.Id("A")),
                Text(". A bi-infinite sequence "),
                M(
                    F.Id("b"), Eq, Open, Dot, Dot, Dot, Comma, Sp, F.Id("b"), Underscore, Grp(Minus, D(1)), Comma, Sp,
                    F.Id("b"), Underscore, Grp(D(0)), Comma, Sp, F.Id("b"), Underscore, Grp(D(1)), Comma, Sp, Dot,
                    Dot, Dot, Close),
                Text(" of letters is applied one after the other, without a beginning. Which bi-infinite "
                    + "sequences of states are possible, and how many are there?")),
            Paragraph(
                Text("For example, let "),
                M(F.Id("A"), Eq, OpenBrace, D(0), Comma, Sp, D(1), CloseBrace),
                Text(" and let the letters be the identity and the constant map with value "),
                M(D(0)),
                Text(". If the constant map occurs arbitrarily far in the past, then every state is known, "
                    + "so there is one orbit. If all letters below some position are the identity, then the "
                    + "state in the far past is free, so there are two orbits.")),
            Definition("skew-product-orbits-word-map", "wordMap", "The composite map of a word",
                WordMapFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("A word is a finite list "),
                    M(
                        F.Id("u"), Eq, OpenBracket, F.Id("u"), Underscore, Grp(D(1)), Comma, Sp, Dot, Dot, Dot, Comma,
                        Sp, F.Id("u"), Underscore, Grp(F.Id("n")), CloseBracket),
                    Text(" of letters. The map "),
                    M(F.Id("g"), Underscore, Grp(F.Id("u"))),
                    Text(" applies "),
                    M(F.Id("g"), Underscore, Grp(F.Id("u"), Underscore, Grp(D(1)))),
                    Text(" first and "),
                    M(F.Id("g"), Underscore, Grp(F.Id("u"), Underscore, Grp(F.Id("n")))),
                    Text(" last. The empty word "),
                    M(OpenBracket, CloseBracket),
                    Text(" acts as the identity, and the plus sign joins lists."))),
            Definition("skew-product-orbits-block", "block", "A finite piece of a letter sequence",
                BlockFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("This is the word of length "),
                    M(F.Id("n")),
                    Text(" that starts at position "),
                    M(F.Id("l")),
                    Text("."))),
            Definition("skew-product-orbits-orbits", "orbits", "Orbits over a letter sequence",
                OrbitsFormula(), AssessedProvenance.FromRepo(SymbolicDynamics),
                Paragraph(
                    Text("An orbit records the state at every integer time. There is no first state, so an "
                        + "orbit is not determined by an initial value."))),
            Definition("skew-product-orbits-past-image", "pastImage", "The states that every finite past allows",
                PastImageFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The set "),
                    M(
                        F.Id("g"), Underscore, Grp(F.Id("b"), OpenBracket, F.Id("k"), Minus, F.Id("n"), Comma, Sp,
                        F.Id("n"), CloseBracket), Open, F.Id("A"), Close),
                    Text(" contains the states that can occur at time "),
                    M(F.Id("k")),
                    Text(" if the machine is started "),
                    M(F.Id("n")),
                    Text(" steps earlier in an arbitrary state. These sets shrink as "),
                    M(F.Id("n")),
                    Text(" grows."))),
            Definition("skew-product-orbits-min-rank", "minRank", "The least number of values of a composite",
                MinRankFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The minimum runs over all words, including the empty word, whose image is "),
                    M(F.Id("A")),
                    Text(" itself. By convention an infinite image has size zero; below, "),
                    M(F.Id("A")),
                    Text(" is finite."))),
            Theorem("skew-product-orbits-exists-biinfinite", "exists_biinfinite", "Extending a point in both directions",
                ExistsBiinfiniteFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("Suppose every point of "),
                    M(F.Id("S"), Underscore, Grp(F.Id("k"))),
                    Text(" has a related point in "),
                    M(F.Id("S"), Underscore, Grp(F.Id("k"), Plus, D(1))),
                    Text(", and every point of "),
                    M(F.Id("S"), Underscore, Grp(F.Id("k"), Plus, D(1))),
                    Text(" is related to a point of "),
                    M(F.Id("S"), Underscore, Grp(F.Id("k"))),
                    Text(". Then every point of every "),
                    M(F.Id("S"), Underscore, Grp(F.Id("m"))),
                    Text(" lies on a related bi-infinite sequence.")),
                Paragraph(
                    Text("Starting from "),
                    M(F.Id("a")),
                    Text(", successors are chosen one after the other to the right and predecessors to the "
                        + "left. The set "),
                    M(F.Id("A")),
                    Text(" may be infinite."))),
            Theorem("skew-product-orbits-ncard-orbits", "ncard_orbits", "The number of orbits",
                NcardOrbitsFormula(), AssessedProvenance.FromRepo(SymbolicDynamics),
                Paragraph(
                    Text("The set "),
                    M(Op("E"), Underscore, Grp(F.Id("g")), Open, F.Id("b"), Comma, Sp, F.Id("k"), Close),
                    Text(" consists exactly of the states that orbits take at time "),
                    M(F.Id("k")),
                    Text(", and the number of orbits is the largest size of these sets. If "),
                    M(F.Id("A")),
                    Text(" is nonempty, there is at least one orbit over every sequence. The smallest "
                        + "possible number "),
                    M(Op("r"), Open, F.Id("g"), Close),
                    Text(" is attained exactly when words with "),
                    M(Op("r"), Open, F.Id("g"), Close),
                    Text(" values occur arbitrarily far in the past. The largest possible number "),
                    M(Lvert, Sp, F.Id("A"), Sp, Rvert),
                    Text(" is attained exactly when all maps below some position are bijections.")),
                Paragraph(
                    Text("A finite decreasing sequence of sets becomes constant, so "),
                    M(F.Id("g"), Underscore, Grp(F.Id("b"), Underscore, Grp(F.Id("k")))),
                    Text(" maps "),
                    M(Op("E"), Underscore, Grp(F.Id("g")), Open, F.Id("b"), Comma, Sp, F.Id("k"), Close),
                    Text(" onto "),
                    M(Op("E"), Underscore, Grp(F.Id("g")), Open, F.Id("b"), Comma, Sp, F.Id("k"), Plus, D(1), Close),
                    Text(". By the previous theorem every point of "),
                    M(Op("E"), Underscore, Grp(F.Id("g")), Open, F.Id("b"), Comma, Sp, F.Id("k"), Close),
                    Text(" lies on an orbit. The sizes of these sets decrease with "),
                    M(F.Id("k")),
                    Text(" and are therefore constant for all sufficiently negative "),
                    M(F.Id("k")),
                    Text(". Two orbits that agree at one time agree at all later times, so different orbits "
                        + "differ in the far past, and there the states at one time count them.")),
                Paragraph(
                    Text("In symbolic dynamics the map from orbits to letter sequences is a right-resolving "
                        + "code, and "),
                    M(Op("r"), Open, F.Id("g"), Close),
                    Text(" is its generic number of preimages."))),
            Theorem("skew-product-orbits-forall-subsingleton-orbits-iff", "forall_subsingleton_orbits_iff", "When the far past is forgotten",
                ForallSubsingletonOrbitsIffFormula(), AssessedProvenance.FromRepo(DefiniteAutomata),
                Paragraph(
                    Text("No letter sequence carries two orbits exactly when every composite of "),
                    M(F.Id("n")),
                    Text(" maps is constant. The test may be made with any length "),
                    M(F.Id("n"), Sp, Geq, Sp, Lvert, Sp, F.Id("A"), Sp, Rvert, Minus, D(1)),
                    Text(", in particular with "),
                    M(F.Id("n"), Eq, Lvert, Sp, F.Id("A"), Sp, Rvert, Minus, D(1)),
                    Text(". In that case the state at time "),
                    M(F.Id("k")),
                    Text(" is a function of the last "),
                    M(Lvert, Sp, F.Id("A"), Sp, Rvert, Minus, D(1)),
                    Text(" letters, although the condition on the left speaks of the infinite past.")),
                Paragraph(
                    Text("Call two states equivalent at stage "),
                    M(F.Id("n")),
                    Text(" if every composite of "),
                    M(F.Id("n")),
                    Text(" maps sends them to the same state. The relation at stage "),
                    M(F.Id("n"), Plus, D(1)),
                    Text(" is determined by the relation at stage "),
                    M(F.Id("n")),
                    Text(", so the number of classes decreases strictly until it is constant. This takes at "
                        + "most "),
                    M(Lvert, Sp, F.Id("A"), Sp, Rvert, Minus, D(1)),
                    Text(" stages. If two states were never merged, a compactness argument would give a "
                        + "letter sequence with two orbits.")),
                Paragraph(
                    Text("An automaton whose state depends only on a bounded number of recent inputs is "
                        + "called definite. The bound "),
                    M(Lvert, Sp, F.Id("A"), Sp, Rvert, Minus, D(1)),
                    Text(" belongs to the classical theory of definite automata."))))));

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

    private static Formula WordMapFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("A"), Comma, Sp, F.Id("B"), Sp, Colon, Sp, Op("Type"), Close, Open, F.Id("g"), Sp,
            Colon, Sp, F.Id("B"), Sp, To, Sp, F.Id("A"), Sp, To, Sp, F.Id("A"), Close, Open, F.Id("a"), Sp, Colon, Sp,
            F.Id("A"), Close, Comma, SemiSpace, F.Id("g"), Underscore, Grp(OpenBracket, CloseBracket), Open,
            F.Id("a"), Close, Eq, F.Id("a")),
        Row(
            Quad, Sp, Land, Sp, Forall, Sp, Open, F.Id("u"), Sp, Colon, Sp, Op("List"), Open, F.Id("B"), Close, Close,
            Open, F.Id("c"), Sp, Colon, Sp, F.Id("B"), Close, Comma, SemiSpace, F.Id("g"), Underscore, Grp(F.Id("u"),
            Plus, OpenBracket, F.Id("c"), CloseBracket), Open, F.Id("a"), Close, Eq, F.Id("g"), Underscore,
            Grp(F.Id("c")), Open, F.Id("g"), Underscore, Grp(F.Id("u")), Open, F.Id("a"), Close, Close));

    private static Formula BlockFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("B"), Sp, Colon, Sp, Op("Type"), Close, Open, F.Id("b"), Sp, Colon, Sp, Mathbb,
            Grp(F.Id("Z")), Sp, To, Sp, F.Id("B"), Close, Open, F.Id("l"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")),
            Close, Open, F.Id("n"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Comma, SemiSpace, F.Id("b"),
            OpenBracket, F.Id("l"), Comma, Sp, F.Id("n"), CloseBracket, Eq, OpenBracket, F.Id("b"), Underscore,
            Grp(F.Id("l")), Comma, Sp, F.Id("b"), Underscore, Grp(F.Id("l"), Plus, D(1)), Comma, Sp, Dot, Dot, Dot,
            Comma, Sp, F.Id("b"), Underscore, Grp(F.Id("l"), Plus, F.Id("n"), Minus, D(1)), CloseBracket));

    private static Formula OrbitsFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("A"), Comma, Sp, F.Id("B"), Sp, Colon, Sp, Op("Type"), Close, Open, F.Id("g"), Sp,
            Colon, Sp, F.Id("B"), Sp, To, Sp, F.Id("A"), Sp, To, Sp, F.Id("A"), Close, Open, F.Id("b"), Sp, Colon, Sp,
            Mathbb, Grp(F.Id("Z")), Sp, To, Sp, F.Id("B"), Close, Comma),
        Row(
            Quad, Sp, Op("Orb"), Underscore, Grp(F.Id("g")), Open, F.Id("b"), Close, Eq, OpenBrace, F.Id("y"), Sp,
            Colon, Sp, Mathbb, Grp(F.Id("Z")), Sp, To, Sp, F.Id("A"), Sp, Mid, Sp, Forall, Sp, Open, F.Id("k"), Sp,
            Colon, Sp, Mathbb, Grp(F.Id("Z")), Close, Comma, SemiSpace, F.Id("y"), Underscore, Grp(F.Id("k"), Plus,
            D(1)), Eq, F.Id("g"), Underscore, Grp(F.Id("b"), Underscore, Grp(F.Id("k"))), Open, F.Id("y"), Underscore,
            Grp(F.Id("k")), Close, CloseBrace));

    private static Formula PastImageFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("A"), Comma, Sp, F.Id("B"), Sp, Colon, Sp, Op("Type"), Close, Open, F.Id("g"), Sp,
            Colon, Sp, F.Id("B"), Sp, To, Sp, F.Id("A"), Sp, To, Sp, F.Id("A"), Close, Open, F.Id("b"), Sp, Colon, Sp,
            Mathbb, Grp(F.Id("Z")), Sp, To, Sp, F.Id("B"), Close, Open, F.Id("k"), Sp, Colon, Sp, Mathbb,
            Grp(F.Id("Z")), Close, Comma),
        Row(
            Quad, Sp, Op("E"), Underscore, Grp(F.Id("g")), Open, F.Id("b"), Comma, Sp, F.Id("k"), Close, Eq,
            OpenBrace, F.Id("a"), Sp, InMacro, Sp, F.Id("A"), Sp, Mid, Sp, Forall, Sp, Open, F.Id("n"), Sp, Colon, Sp,
            Mathbb, Grp(F.Id("N")), Close, Comma, SemiSpace, F.Id("a"), Sp, InMacro, Sp, F.Id("g"), Underscore,
            Grp(F.Id("b"), OpenBracket, F.Id("k"), Minus, F.Id("n"), Comma, Sp, F.Id("n"), CloseBracket), Open,
            F.Id("A"), Close, CloseBrace));

    private static Formula MinRankFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("A"), Comma, Sp, F.Id("B"), Sp, Colon, Sp, Op("Type"), Close, Open, F.Id("g"), Sp,
            Colon, Sp, F.Id("B"), Sp, To, Sp, F.Id("A"), Sp, To, Sp, F.Id("A"), Close, Comma, SemiSpace, Op("r"),
            Open, F.Id("g"), Close, Eq, Min, Sp, OpenBrace, Lvert, Sp, F.Id("g"), Underscore, Grp(F.Id("u")), Open,
            F.Id("A"), Close, Sp, Rvert, Sp, Mid, Sp, F.Id("u"), Sp, InMacro, Sp, Op("List"), Open, F.Id("B"), Close,
            CloseBrace));

    private static Formula ExistsBiinfiniteFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("A"), Sp, Colon, Sp, Op("Type"), Close, Open, F.Id("S"), Sp, Colon, Sp, Mathbb,
            Grp(F.Id("Z")), Sp, To, Sp, Op("Set"), Open, F.Id("A"), Close, Close, Open, F.Id("R"), Sp, Colon, Sp,
            Mathbb, Grp(F.Id("Z")), Sp, To, Sp, F.Id("A"), Sp, To, Sp, F.Id("A"), Sp, To, Sp, Op("Prop"), Close, Comma),
        Row(
            Quad, Sp, Open, Forall, Sp, Open, F.Id("k"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Close, Comma,
            SemiSpace, Forall, Sp, F.Id("a"), Sp, InMacro, Sp, F.Id("S"), Underscore, Grp(F.Id("k")), Comma,
            SemiSpace, Exists, Sp, F.Id("c"), Sp, InMacro, Sp, F.Id("S"), Underscore, Grp(F.Id("k"), Plus, D(1)),
            Comma, SemiSpace, F.Id("R"), Underscore, Grp(F.Id("k")), Open, F.Id("a"), Comma, Sp, F.Id("c"), Close,
            Close),
        Row(
            Quad, Sp, Rightarrow, Sp, Open, Forall, Sp, Open, F.Id("k"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Close,
            Comma, SemiSpace, Forall, Sp, F.Id("c"), Sp, InMacro, Sp, F.Id("S"), Underscore, Grp(F.Id("k"), Plus,
            D(1)), Comma, SemiSpace, Exists, Sp, F.Id("a"), Sp, InMacro, Sp, F.Id("S"), Underscore, Grp(F.Id("k")),
            Comma, SemiSpace, F.Id("R"), Underscore, Grp(F.Id("k")), Open, F.Id("a"), Comma, Sp, F.Id("c"), Close,
            Close),
        Row(
            Quad, Sp, Rightarrow, Sp, Forall, Sp, Open, F.Id("m"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Close,
            Comma, SemiSpace, Forall, Sp, F.Id("a"), Sp, InMacro, Sp, F.Id("S"), Underscore, Grp(F.Id("m")), Comma,
            SemiSpace, Exists, Sp, Open, F.Id("y"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Sp, To, Sp, F.Id("A"),
            Close, Comma),
        Row(
            Quad, Sp, Quad, Sp, F.Id("y"), Underscore, Grp(F.Id("m")), Eq, F.Id("a"), Sp, Land, Sp, Forall, Sp, Open,
            F.Id("k"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Close, Comma, SemiSpace, F.Id("y"), Underscore,
            Grp(F.Id("k")), Sp, InMacro, Sp, F.Id("S"), Underscore, Grp(F.Id("k")), Sp, Land, Sp, F.Id("R"),
            Underscore, Grp(F.Id("k")), Open, F.Id("y"), Underscore, Grp(F.Id("k")), Comma, Sp, F.Id("y"), Underscore,
            Grp(F.Id("k"), Plus, D(1)), Close));

    private static Formula NcardOrbitsFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("A"), Comma, Sp, F.Id("B"), Sp, Colon, Sp, Op("Type"), Close, OpenBracket,
            Op("Finite"), Open, F.Id("A"), Close, CloseBracket, Open, F.Id("g"), Sp, Colon, Sp, F.Id("B"), Sp, To, Sp,
            F.Id("A"), Sp, To, Sp, F.Id("A"), Close, Open, F.Id("b"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Sp, To,
            Sp, F.Id("B"), Close, Comma),
        Row(Quad, Sp, Op("Finite"), Open, Op("Orb"), Underscore, Grp(F.Id("g")), Open, F.Id("b"), Close, Close),
        Row(
            Quad, Sp, Land, Sp, Open, Forall, Sp, Open, F.Id("k"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Close,
            Comma, SemiSpace, Op("E"), Underscore, Grp(F.Id("g")), Open, F.Id("b"), Comma, Sp, F.Id("k"), Close, Eq,
            OpenBrace, F.Id("y"), Underscore, Grp(F.Id("k")), Sp, Mid, Sp, F.Id("y"), Sp, InMacro, Sp, Op("Orb"),
            Underscore, Grp(F.Id("g")), Open, F.Id("b"), Close, CloseBrace, Close),
        Row(
            Quad, Sp, Land, Sp, Lvert, Sp, Op("Orb"), Underscore, Grp(F.Id("g")), Open, F.Id("b"), Close, Sp, Rvert,
            Eq, Max, Sp, OpenBrace, Lvert, Sp, Op("E"), Underscore, Grp(F.Id("g")), Open, F.Id("b"), Comma, Sp,
            F.Id("k"), Close, Sp, Rvert, Sp, Mid, Sp, F.Id("k"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("Z")), CloseBrace),
        Row(
            Quad, Sp, Land, Sp, Open, D(1), Sp, Leq, Sp, Op("r"), Open, F.Id("g"), Close, Sp, Leftrightarrow, Sp,
            F.Id("A"), Sp, Neq, Sp, Varnothing, Close),
        Row(
            Quad, Sp, Land, Sp, Op("r"), Open, F.Id("g"), Close, Sp, Leq, Sp, Lvert, Sp, Op("Orb"), Underscore,
            Grp(F.Id("g")), Open, F.Id("b"), Close, Sp, Rvert, Sp, Land, Sp, Lvert, Sp, Op("Orb"), Underscore,
            Grp(F.Id("g")), Open, F.Id("b"), Close, Sp, Rvert, Sp, Leq, Sp, Lvert, Sp, F.Id("A"), Sp, Rvert),
        Row(
            Quad, Sp, Land, Sp, Open, Lvert, Sp, Op("Orb"), Underscore, Grp(F.Id("g")), Open, F.Id("b"), Close, Sp,
            Rvert, Eq, Op("r"), Open, F.Id("g"), Close, Sp, Leftrightarrow, Sp, Forall, Sp, Open, F.Id("K"), Sp,
            Colon, Sp, Mathbb, Grp(F.Id("Z")), Close, Comma, SemiSpace, Exists, Sp, Open, F.Id("l"), Sp, Colon, Sp,
            Mathbb, Grp(F.Id("Z")), Close, Open, F.Id("n"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Comma),
        Row(
            Quad, Sp, Quad, Sp, F.Id("l"), Plus, F.Id("n"), Sp, Leq, Sp, F.Id("K"), Sp, Land, Sp, Lvert, Sp,
            F.Id("g"), Underscore, Grp(F.Id("b"), OpenBracket, F.Id("l"), Comma, Sp, F.Id("n"), CloseBracket), Open,
            F.Id("A"), Close, Sp, Rvert, Eq, Op("r"), Open, F.Id("g"), Close, Close),
        Row(
            Quad, Sp, Land, Sp, Open, Lvert, Sp, Op("Orb"), Underscore, Grp(F.Id("g")), Open, F.Id("b"), Close, Sp,
            Rvert, Eq, Lvert, Sp, F.Id("A"), Sp, Rvert, Sp, Leftrightarrow, Sp, Exists, Sp, Open, F.Id("m"), Sp,
            Colon, Sp, Mathbb, Grp(F.Id("Z")), Close, Comma, SemiSpace, Forall, Sp, Open, F.Id("k"), Sp, Colon, Sp,
            Mathbb, Grp(F.Id("Z")), Close, Comma, SemiSpace, F.Id("k"), Sp, Lt, Sp, F.Id("m"), Sp, Rightarrow, Sp,
            Op("Bijective"), Open, F.Id("g"), Underscore, Grp(F.Id("b"), Underscore, Grp(F.Id("k"))), Close, Close));

    private static Formula ForallSubsingletonOrbitsIffFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("A"), Comma, Sp, F.Id("B"), Sp, Colon, Sp, Op("Type"), Close, OpenBracket,
            Op("Finite"), Open, F.Id("A"), Close, CloseBracket, Open, F.Id("g"), Sp, Colon, Sp, F.Id("B"), Sp, To, Sp,
            F.Id("A"), Sp, To, Sp, F.Id("A"), Close, Open, F.Id("n"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close,
            Comma, SemiSpace, Lvert, Sp, F.Id("A"), Sp, Rvert, Minus, D(1), Sp, Leq, Sp, F.Id("n"), Sp, Rightarrow),
        Row(
            Quad, Sp, Open, Open, Forall, Sp, Open, F.Id("b"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Sp, To, Sp,
            F.Id("B"), Close, Comma, SemiSpace, Lvert, Sp, Op("Orb"), Underscore, Grp(F.Id("g")), Open, F.Id("b"),
            Close, Sp, Rvert, Sp, Leq, Sp, D(1), Close, Sp, Leftrightarrow),
        Row(
            Quad, Sp, Quad, Sp, Forall, Sp, Open, F.Id("u"), Sp, Colon, Sp, Op("List"), Open, F.Id("B"), Close, Close,
            Comma, SemiSpace, Lvert, Sp, F.Id("u"), Sp, Rvert, Eq, F.Id("n"), Sp, Rightarrow, Sp, Forall, Sp, Open,
            F.Id("a"), Comma, Sp, F.Id("c"), Sp, Colon, Sp, F.Id("A"), Close, Comma, SemiSpace, F.Id("g"), Underscore,
            Grp(F.Id("u")), Open, F.Id("a"), Close, Eq, F.Id("g"), Underscore, Grp(F.Id("u")), Open, F.Id("c"), Close,
            Close),
        Row(
            Quad, Sp, Land, Sp, Open, Open, Forall, Sp, Open, F.Id("b"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Sp,
            To, Sp, F.Id("B"), Close, Comma, SemiSpace, Lvert, Sp, Op("Orb"), Underscore, Grp(F.Id("g")), Open,
            F.Id("b"), Close, Sp, Rvert, Sp, Leq, Sp, D(1), Close, Sp, Leftrightarrow),
        Row(
            Quad, Sp, Quad, Sp, Forall, Sp, Open, F.Id("b"), Comma, Sp, F.Id("b"), Apos, Sp, Colon, Sp, Mathbb,
            Grp(F.Id("Z")), Sp, To, Sp, F.Id("B"), Close, Open, F.Id("y"), Comma, Sp, F.Id("y"), Apos, Sp, Colon, Sp,
            Mathbb, Grp(F.Id("Z")), Sp, To, Sp, F.Id("A"), Close, Comma, SemiSpace, F.Id("y"), Sp, InMacro, Sp,
            Op("Orb"), Underscore, Grp(F.Id("g")), Open, F.Id("b"), Close, Sp, Rightarrow, Sp, F.Id("y"), Apos, Sp,
            InMacro, Sp, Op("Orb"), Underscore, Grp(F.Id("g")), Open, F.Id("b"), Apos, Close, Sp, Rightarrow, Sp,
            Forall, Sp, Open, F.Id("k"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Close, Comma),
        Row(
            Quad, Sp, Quad, Sp, Quad, Sp, Open, Forall, Sp, Open, F.Id("j"), Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")),
            Close, Comma, SemiSpace, F.Id("k"), Minus, Lvert, Sp, F.Id("A"), Sp, Rvert, Sp, Lt, Sp, F.Id("j"), Sp,
            Land, Sp, F.Id("j"), Sp, Lt, Sp, F.Id("k"), Sp, Rightarrow, Sp, F.Id("b"), Underscore, Grp(F.Id("j")), Eq,
            F.Id("b"), Apos, Underscore, Grp(F.Id("j")), Close, Sp, Rightarrow, Sp, F.Id("y"), Underscore,
            Grp(F.Id("k")), Eq, F.Id("y"), Apos, Underscore, Grp(F.Id("k")), Close));
}
