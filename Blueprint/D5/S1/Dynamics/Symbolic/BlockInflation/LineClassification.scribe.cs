using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Dynamics.Symbolic.BlockInflation;

internal sealed class LineClassificationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Dynamics/Symbolic/BlockInflation/LineClassification.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A binary cellular automaton on the line with two multiplicatively independent scales is constant, an "
            + "OR or an AND over an interval, or a complemented shift; the set of scales of a binary automaton on "
            + "the line has one of four shapes.",
        H("The Scales of Binary Cellular Automata"),
        Blocks(
            Paragraph(Text("A cellular automaton computes the new symbol of every cell from the old symbols in a finite "
                + "window around it, by the same rule everywhere. On the line, with two symbols, this page shows "
                + "that the set of scales has one of four shapes, and it finds all automata with more scales than "
                + "the powers of one integer.")),
            Paragraph(Text("The hypothesis is as weak as possible in the following sense. The sum modulo 2 of a cell and "
                + "its right neighbour satisfies the scale law at every power of 2, and it is not in the list "
                + "below. So one scale, or all powers of one scale, is not enough. The scales 2 and 3 together "
                + "are enough.")),
            Definition("cellular-automata", "IsCellularAutomaton", "Cellular automata",
                StatementSource.FromAuthor(Rows(
                    Seq(Forall, Sp, F.Id("V"), Colon, Sp, Op("AddGroup"), Comma, Sp, SemiSpace, F.Id("A"), Colon, Sp,
                        Op("Type"), Comma, Sp, SemiSpace, F.Id("F"), Colon, Sp, Open, F.Id("V"), Sp, To, Sp,
                        F.Id("A"), Close, Sp, To, Sp, Open, F.Id("V"), Sp, To, Sp, F.Id("A"), Close, Comma, Sp, Quad,
                        Sp, Fn("IsCellularAutomaton", F.Id("F")), Sp, Leftrightarrow),
                    Seq(Quad, Sp, Exists, Sp, F.Id("U"), Sp, Subseteq, Sp, F.Id("V"), Comma, Sp, SemiSpace,
                        Fn("Finite", F.Id("U")), Sp, Land, Sp, Exists, Sp, Varphi, Sp, Colon, Sp, F.Id("A"), Caret,
                        F.Id("U"), Sp, To, Sp, F.Id("A"), Comma, Sp, SemiSpace, Sp, Forall, Sp, F.Id("x"), Colon, Sp,
                        F.Id("V"), Sp, To, Sp, F.Id("A"), Comma, Sp, SemiSpace, F.Id("v"), Sp, InMacro, Sp, F.Id("V"),
                        Comma, Sp, SemiSpace, F.Id("F"), Open, F.Id("x"), Close, Open, F.Id("v"), Close, Eq, Varphi,
                        Sp, Open, Open, F.Id("x"), Open, F.Id("v"), Plus, F.Id("u"), Close, Close, Underscore,
                        Grp(F.Id("u"), Sp, InMacro, Sp, F.Id("U")), Close))),
                "The finite set U is the window and phi is the table of the rule. On the line this is the same as to "
                + "commute with shifts and to have some finite radius."),
            Theorem("two-independent-scales", "window_or_complement_of_multIndep", "Two independent scales are enough",
                Rows(
                    Seq(Forall, Sp, F.Id("F"), Colon, Sp, OpenBrace, D(0), Comma, Sp, D(1), CloseBrace, Caret, Grp(Z),
                        Sp, To, Sp, OpenBrace, D(0), Comma, Sp, D(1), CloseBrace, Caret, Grp(Z), Comma, Sp, SemiSpace,
                        Fn("IsCellularAutomaton", F.Id("F")), Sp, Rightarrow),
                    Seq(Quad, Sp, Forall, Sp, Alpha, Sp, Comma, Sp, Beta, Sp, InMacro, Sp, F.Id("S"), Open, F.Id("F"),
                        Close, Comma, Sp, SemiSpace, Fn("MultIndep", Alpha, Beta), Sp, Rightarrow),
                    Seq(Quad, Sp, Quad, Sp, Fn("IsWindowRule", F.Id("F")), Sp, Lor, Sp, Open,
                        Fn("IsComplementShift", F.Id("F")), Sp, Land, Sp, Fn("Odd", Alpha), Sp, Land, Sp,
                        Fn("Odd", Beta), Close)),
                AssessedProvenance.FromRepo(),
                "Two independent scales generate close pairs of scales, and the classification under close scales "
                + "applies. The scale 1 is not independent of anything, so both scales are at least 2. A complemented "
                + "shift satisfies the law exactly at the odd integers, since an even number of exchanges of the "
                + "colours has no effect.",
                "In particular an automaton that satisfies the law at 2 and at 3 is constant, or an OR or an AND over "
                + "an interval of shifts, and then it satisfies the law at every scale."),
            Theorem("four-sets-of-scales", "scaleSet_classification", "Classification by the set of scales",
                Rows(
                    Seq(Forall, Sp, F.Id("F"), Colon, Sp, OpenBrace, D(0), Comma, Sp, D(1), CloseBrace, Caret, Grp(Z),
                        Sp, To, Sp, OpenBrace, D(0), Comma, Sp, D(1), CloseBrace, Caret, Grp(Z), Comma, Sp, SemiSpace,
                        Fn("IsCellularAutomaton", F.Id("F")), Sp, Rightarrow),
                    Seq(Quad, Sp, Open, F.Id("S"), Open, F.Id("F"), Close, Eq, OpenBrace, F.Id("b"), Sp, InMacro, Sp,
                        N, Sp, Mid, Sp, D(1), Sp, Leq, Sp, F.Id("b"), CloseBrace, Sp, Leftrightarrow, Sp,
                        Fn("IsWindowRule", F.Id("F")), Close),
                    Seq(Quad, Sp, Land, Sp, Open, F.Id("S"), Open, F.Id("F"), Close, Eq, OpenBrace, F.Id("b"), Sp,
                        InMacro, Sp, N, Sp, Mid, Sp, Fn("Odd", F.Id("b")), CloseBrace, Sp, Leftrightarrow, Sp,
                        Fn("IsComplementShift", F.Id("F")), Close),
                    Seq(Quad, Sp, Land, Sp, Exists, Sp, Bang, F.Id("k"), Sp, InMacro, Sp, OpenBrace, D(1), Comma, Sp,
                        D(2), Comma, Sp, D(3), Comma, Sp, D(4), CloseBrace, Comma, Sp, SemiSpace, Open, F.Id("k"), Eq,
                        D(1), Sp, Land, Sp, F.Id("S"), Open, F.Id("F"), Close, Eq, OpenBrace, F.Id("b"), Sp, InMacro,
                        Sp, N, Sp, Mid, Sp, D(1), Sp, Leq, Sp, F.Id("b"), CloseBrace, Close),
                    Seq(Quad, Sp, Quad, Sp, Lor, Sp, Open, F.Id("k"), Eq, D(2), Sp, Land, Sp, F.Id("S"), Open,
                        F.Id("F"), Close, Eq, OpenBrace, F.Id("b"), Sp, InMacro, Sp, N, Sp, Mid, Sp,
                        Fn("Odd", F.Id("b")), CloseBrace, Close),
                    Seq(Quad, Sp, Quad, Sp, Lor, Sp, Open, F.Id("k"), Eq, D(3), Sp, Land, Sp, Exists, Sp, F.Id("g"),
                        Sp, InMacro, Sp, N, Comma, Sp, SemiSpace, D(2), Sp, Leq, Sp, F.Id("g"), Sp, Land, Sp,
                        F.Id("S"), Open, F.Id("F"), Close, Eq, OpenBrace, F.Id("g"), Caret, F.Id("m"), Sp, Mid, Sp,
                        F.Id("m"), Sp, InMacro, Sp, N, CloseBrace, Close),
                    Seq(Quad, Sp, Quad, Sp, Lor, Sp, Open, F.Id("k"), Eq, D(4), Sp, Land, Sp, F.Id("S"), Open,
                        F.Id("F"), Close, Eq, OpenBrace, D(1), CloseBrace, Close)),
                AssessedProvenance.FromRepo(),
                "By the theorem on the three shapes, the scales are 1 alone, or the powers of one integer, or contain "
                + "two independent integers, and in the last case the automaton is known. The four cases exclude each "
                + "other: all positive integers and all odd integers contain two independent members, while the powers "
                + "of g do not.",
                "The third case occurs for g = 2, with the sum modulo 2 above. The theorem does not say which other "
                + "values of g occur for two symbols."),
            Definition("induced-rules", "axisRule", "The rule induced on an axis",
                StatementSource.FromAuthor(Rows(
                    Seq(Forall, Sp, Iota, Sp, Colon, Sp, Op("Type"), Comma, Sp, SemiSpace, F.Id("F"), Colon, Sp, Open,
                        Z, Caret, Iota, Sp, To, Sp, OpenBrace, D(0), Comma, Sp, D(1), CloseBrace, Close, Sp, To, Sp,
                        Open, Z, Caret, Iota, Sp, To, Sp, OpenBrace, D(0), Comma, Sp, D(1), CloseBrace, Close, Comma,
                        Sp, SemiSpace, F.Id("i"), Sp, InMacro, Sp, Iota, Sp, Comma, Sp, SemiSpace, F.Id("x"), Colon,
                        Sp, Z, Sp, To, Sp, OpenBrace, D(0), Comma, Sp, D(1), CloseBrace, Comma, Sp, SemiSpace,
                        F.Id("n"), Sp, InMacro, Sp, Z, Comma),
                    Seq(Quad, Sp, F.Id("F"), Underscore, F.Id("i"), Open, F.Id("x"), Close, Open, F.Id("n"), Close,
                        Eq, F.Id("F"), Open, F.Id("v"), Sp, Mapsto, Sp, F.Id("x"), Open, F.Id("v"), Underscore,
                        F.Id("i"), Close, Close, Open, Open, F.Id("n"), Close, Underscore,
                        Grp(F.Id("k"), Sp, InMacro, Sp, Iota), Close))),
                "A picture on the line is spread to a picture in several dimensions that depends only on the "
                + "coordinate i. The rule F is applied, and the result is read at the point with all coordinates equal "
                + "to n."),
            Theorem("several-dimensions", "axisRule_spec", "Several dimensions",
                Rows(
                    Seq(Forall, Sp, Iota, Sp, Colon, Sp, Op("Type"), Comma, Sp, SemiSpace, F.Id("F"), Colon, Sp, Open,
                        Z, Caret, Iota, Sp, To, Sp, OpenBrace, D(0), Comma, Sp, D(1), CloseBrace, Close, Sp, To, Sp,
                        Open, Z, Caret, Iota, Sp, To, Sp, OpenBrace, D(0), Comma, Sp, D(1), CloseBrace, Close, Comma,
                        Sp, SemiSpace, Fn("IsCellularAutomaton", F.Id("F")), Sp, Rightarrow, Sp, Forall, Sp,
                        F.Id("i"), Sp, InMacro, Sp, Iota, Sp, Comma),
                    Seq(Quad, Sp, Fn("IsCellularAutomaton", Seq(F.Id("F"), Underscore, F.Id("i"))), Sp, Land, Sp,
                        Open, Forall, Sp, F.Id("x"), Colon, Sp, Z, Sp, To, Sp, OpenBrace, D(0), Comma, Sp, D(1),
                        CloseBrace, Comma, Sp, SemiSpace, F.Id("v"), Sp, InMacro, Sp, Z, Caret, Iota, Sp, Comma, Sp,
                        SemiSpace, F.Id("F"), Open, F.Id("w"), Sp, Mapsto, Sp, F.Id("x"), Open, F.Id("w"), Underscore,
                        F.Id("i"), Close, Close, Open, F.Id("v"), Close, Eq, F.Id("F"), Underscore, F.Id("i"), Open,
                        F.Id("x"), Close, Open, F.Id("v"), Underscore, F.Id("i"), Close, Close),
                    Seq(Quad, Sp, Land, Sp, F.Id("S"), Open, F.Id("F"), Close, Sp, Subseteq, Sp, F.Id("S"), Open,
                        F.Id("F"), Underscore, F.Id("i"), Close),
                    Seq(Quad, Sp, Land, Sp, Forall, Sp, Alpha, Sp, Comma, Sp, Beta, Sp, InMacro, Sp, F.Id("S"), Open,
                        F.Id("F"), Close, Comma, Sp, SemiSpace, Fn("MultIndep", Alpha, Beta), Sp, Rightarrow),
                    Seq(Quad, Sp, Quad, Sp, Fn("IsWindowRule", Seq(F.Id("F"), Underscore, F.Id("i"))), Sp, Lor, Sp,
                        Open, Fn("IsComplementShift", Seq(F.Id("F"), Underscore, F.Id("i"))), Sp, Land, Sp,
                        Fn("Odd", Alpha), Sp, Land, Sp, Fn("Odd", Beta), Close)),
                AssessedProvenance.FromRepo(),
                "Pictures that depend on the coordinate i only are sent to pictures of the same kind, because the "
                + "rule commutes with shifts along the other axes. The enlargement also preserves this kind of "
                + "pictures. So every scale of F is a scale of the induced rule, and the classification on the line "
                + "applies to it.",
                "In two or more dimensions this is a necessary condition. There are rules with all scales that are "
                + "neither an OR nor an AND over a set of shifts, for instance a maximum over one axis of minima over "
                + "two neighbouring cells on another axis. On each axis they induce an OR or an AND over an interval.")),
        [
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S1/Dynamics/Symbolic/BlockInflation/ScaleSets")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S1/Dynamics/Symbolic/BlockInflation/NestedExtrema")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S1/Dynamics/Symbolic/BlockInflation/CloseScales")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S1/Dynamics/Symbolic/BlockInflation/WallImages")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S1/Dynamics/Symbolic/BlockInflation/CloseScaleRules")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S1/Dynamics/Symbolic/LatticeGardenOfEden")),
        ]));

    private static DocumentBlock Definition(string id, string name, string title, StatementSource source,
        params string[] prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name), H(title), source,
            AssessedProvenance.FromRepo(), Blocks([.. prose.Select(text => Paragraph(Text(text)))]),
            DescribeRole.Definition);

    private static DocumentBlock Theorem(string id, string name, string title, Formula formula,
        AssessedProvenance provenance, params string[] prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name), H(title),
            StatementSource.FromAuthor(formula), provenance,
            Blocks([.. prose.Select(text => Paragraph(Text(text)))]), DescribeRole.Theorem);

    private static Formula Rows(params Formula[] rows) =>
        Disp(new Formula.Aligned([.. rows.Select(row => Seq(Amp, row))]));

    private static Formula N => Seq(Mathbb, Grp(F.Id("N")));

    private static Formula Z => Seq(Mathbb, Grp(F.Id("Z")));

    private static Formula Op(string name) => Seq(Operatorname, Grp(F.Id(name)));

    private static Formula Fn(string name, params Formula[] arguments) =>
        new Formula.Apply(Op(name), [.. arguments]);
}
