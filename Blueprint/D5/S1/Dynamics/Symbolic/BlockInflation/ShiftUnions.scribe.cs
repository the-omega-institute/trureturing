using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Dynamics.Symbolic.BlockInflation;

internal sealed class ShiftUnionsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Dynamics/Symbolic/BlockInflation/ShiftUnions.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The step from X to X + N commutes with block inflation at one scale b at least 2 exactly when N is "
            + "empty or a product of intervals, and among the symmetric steps of radius one only three commute.",
        H("Unions of Shifts at Two Scales"),
        Blocks(
            Paragraph(Text("A set N of vectors gives a rule of growth on sets of lattice cells: every cell v of the set X "
                + "lights all cells v + n with n in N. For N = {0, 1} on the line, every interval grows by one "
                + "cell to the right. This page decides for which N the growth looks the same after an "
                + "enlargement by b, when b steps of the enlarged set are compared with one step of the original "
                + "set.")),
            Paragraph(Text("In the plane there are two familiar ways to grow in all directions: to the four nearest "
                + "neighbours, or to all eight neighbours. Start from one cell. After b steps of the first kind "
                + "on a block of side b the lit region has the shape of a diamond with cut corners, while the "
                + "enlarged result of one step is a cross made of five blocks. These are different sets for every "
                + "b at least 2. For the second kind both are squares of side 3 b, and the law holds. The "
                + "theorems below say that this is the general picture: only steps to boxes look the same at "
                + "another scale.")),
            Definition("translate-union", "translateUnion", "The step given by a set of shifts",
                StatementSource.FromAuthor(Rows(
                    Seq(Forall, Sp, F.Id("V"), Colon, Sp, Op("AddGroup"), Comma, Sp, SemiSpace, F.Id("N"), Comma, Sp,
                        F.Id("X"), Sp, Subseteq, Sp, F.Id("V"), Comma, Sp, Quad, Sp, F.Id("T"), Underscore, F.Id("N"),
                        Open, F.Id("X"), Close, Eq, F.Id("X"), Plus, F.Id("N"), Eq, OpenBrace, F.Id("x"), Plus,
                        F.Id("n"), Sp, Mid, Sp, F.Id("x"), Sp, InMacro, Sp, F.Id("X"), Comma, Sp, SemiSpace,
                        F.Id("n"), Sp, InMacro, Sp, F.Id("N"), CloseBrace))),
                "The set N may be finite or infinite. If N is empty, every set is sent to the empty set."),
            Definition("inflated-set", "inflateSet", "Inflation of a set",
                StatementSource.FromAuthor(Rows(
                    Seq(Forall, Sp, F.Id("V"), Colon, Sp, Op("Type"), Comma, Sp, SemiSpace, F.Id("b"), Sp, InMacro,
                        Sp, N, Comma, Sp, SemiSpace, F.Id("X"), Sp, Subseteq, Sp, F.Id("V"), Comma, Sp, Quad, Sp,
                        F.Id("I"), Underscore, F.Id("b"), Open, F.Id("X"), Close, Eq, OpenBrace, F.Id("v"), Sp,
                        InMacro, Sp, F.Id("V"), Sp, Mid, Sp, Lfloor, Sp, F.Id("v"), Slash, F.Id("b"), Sp, Rfloor, Sp,
                        InMacro, Sp, F.Id("X"), CloseBrace))),
                "Every cell of X is replaced by a full block of side b."),
            Definition("set-scale-law", "SetScaleLaw", "The scale law for sets",
                StatementSource.FromAuthor(Rows(
                    Seq(Forall, Sp, F.Id("V"), Colon, Sp, Op("Type"), Comma, Sp, SemiSpace, F.Id("F"), Colon, Sp,
                        Fn("Set", F.Id("V")), Sp, To, Sp, Fn("Set", F.Id("V")), Comma, Sp, SemiSpace, F.Id("b"), Sp,
                        InMacro, Sp, N, Comma),
                    Seq(Quad, Sp, Fn("SetScaleLaw", F.Id("F"), F.Id("b")), Sp, Leftrightarrow, Sp, Forall, Sp,
                        F.Id("X"), Sp, Subseteq, Sp, F.Id("V"), Comma, Sp, SemiSpace, F.Id("F"), Caret, F.Id("b"),
                        Open, F.Id("I"), Underscore, F.Id("b"), Open, F.Id("X"), Close, Close, Eq, F.Id("I"),
                        Underscore, F.Id("b"), Open, F.Id("F"), Open, F.Id("X"), Close, Close))),
                "A set is a picture whose symbols are the two truth values, and this is the scale law for that "
                + "alphabet."),
            Theorem("one-inclusion", "inflate_translateUnion_subset", "One inclusion holds for every set of shifts",
                Rows(
                    Seq(Forall, Sp, Iota, Sp, Colon, Sp, Op("Type"), Comma, Sp, SemiSpace, F.Id("N"), Comma, Sp,
                        F.Id("X"), Sp, Subseteq, Sp, Z, Caret, Iota, Sp, Comma, Sp, SemiSpace, F.Id("b"), Sp, InMacro,
                        Sp, N, Comma, Sp, SemiSpace, D(1), Sp, Leq, Sp, F.Id("b"), Sp, Rightarrow, Sp, F.Id("I"),
                        Underscore, F.Id("b"), Open, F.Id("X"), Plus, F.Id("N"), Close, Sp, Subseteq, Sp, Open,
                        F.Id("T"), Underscore, F.Id("N"), Close, Caret, F.Id("b"), Open, F.Id("I"), Underscore,
                        F.Id("b"), Open, F.Id("X"), Close, Close)),
                AssessedProvenance.FromRepo(),
                "A cell of the block over x + n is reached from the corresponding cell of the block over x by b steps "
                + "along the same vector n. So the prediction made on the coarse lattice is never too large. Whether "
                + "the law holds is the question whether steps along different vectors reach anything else."),
            Theorem("boxes", "scaleLaw_translateUnion_iff", "The law at one scale holds exactly for boxes",
                Rows(
                    Seq(Forall, Sp, Iota, Sp, Colon, Sp, Op("Finite"), Comma, Sp, SemiSpace, F.Id("N"), Sp, Subseteq,
                        Sp, Z, Caret, Iota, Sp, Comma, Sp, SemiSpace, F.Id("b"), Sp, InMacro, Sp, N, Comma, Sp,
                        SemiSpace, D(2), Sp, Leq, Sp, F.Id("b"), Sp, Rightarrow),
                    Seq(Quad, Sp, Open, Fn("SetScaleLaw", Seq(F.Id("T"), Underscore, F.Id("N")), F.Id("b")), Sp,
                        Leftrightarrow, Sp, F.Id("N"), Eq, Sp, Emptyset, Sp, Lor, Sp, Exists, Sp, F.Id("J"), Colon,
                        Sp, Iota, Sp, To, Sp, Fn("Set", Z), Comma),
                    Seq(Quad, Sp, Quad, Sp, Open, Forall, Sp, F.Id("i"), Sp, InMacro, Sp, Iota, Sp, Comma, Sp,
                        SemiSpace, F.Id("J"), Underscore, F.Id("i"), Sp, Neq, Sp, Emptyset, Sp, Land, Sp, Forall, Sp,
                        F.Id("a"), Comma, Sp, F.Id("c"), Sp, InMacro, Sp, F.Id("J"), Underscore, F.Id("i"), Comma, Sp,
                        SemiSpace, F.Id("t"), Sp, InMacro, Sp, Z, Comma, Sp, SemiSpace, F.Id("a"), Sp, Leq, Sp,
                        F.Id("t"), Sp, Land, Sp, F.Id("t"), Sp, Leq, Sp, F.Id("c"), Sp, Rightarrow, Sp, F.Id("t"), Sp,
                        InMacro, Sp, F.Id("J"), Underscore, F.Id("i"), Close),
                    Seq(Quad, Sp, Quad, Sp, Land, Sp, F.Id("N"), Eq, Sp, Prod, Sp, Underscore,
                        Grp(F.Id("i"), Sp, InMacro, Sp, Iota), F.Id("J"), Underscore, F.Id("i"), Close)),
                AssessedProvenance.FromRepo(),
                "The sets J in the statement are the nonempty intervals of integers. They may be bounded, half-lines, "
                + "or all of the integers. The condition on N does not mention b, so a step that satisfies the law at a "
                + "single scale at least 2 satisfies it at every scale.",
                "That boxes work is a computation in each coordinate: b steps along an interval cover the interval "
                + "with b times the ends.",
                "For the converse, let n and m be two points of N. Make b - 1 steps along n and one step along m, "
                + "starting from a suitable cell of a block. The law says that the block in which the walk ends belongs "
                + "to a point of N. In this way N contains the points that lie one b-th of the way from n to m, rounded "
                + "up or down in every coordinate independently. If n and m differ by at most 1 in every coordinate, "
                + "these points fill the whole box between n and m. If not, one of them, say q, lies strictly between n "
                + "and m. By induction on the distance N contains the box between n and q and the box between q and m. "
                + "Let p be any point of the box between n and m. Replace those coordinates of p that do not lie between "
                + "n and q by the coordinates of q. This gives a point of the first box, and in the same way p gives a "
                + "point of the second box. The point p lies in the box between these two points, their distance is "
                + "again smaller, and a third use of the induction shows that p is in N. So N contains, with any two "
                + "points, the box between them, and a set with this property is a product of intervals.",
                "The distance in this induction is the sum of the distances of all coordinates, so the number of "
                + "coordinates has to be finite. For infinitely many coordinates the statement is false: the set of "
                + "all vectors with finitely many nonzero entries satisfies the law at every b at least 1 and is not "
                + "a product of intervals."),
            Definition("signed-permutations", "signedPerm", "Signed permutations of the axes",
                StatementSource.FromAuthor(Rows(
                    Seq(Forall, Sp, Iota, Sp, Colon, Sp, Op("Type"), Comma, Sp, SemiSpace, Pi, Sp, InMacro, Sp,
                        Fn("Perm", Iota), Comma, Sp, SemiSpace, Varepsilon, Sp, Colon, Sp, Iota, Sp, To, Sp,
                        OpenBrace, Minus, D(1), Comma, Sp, D(1), CloseBrace, Comma, Sp, SemiSpace, F.Id("v"), Sp,
                        InMacro, Sp, Z, Caret, Iota, Sp, Comma, Sp, SemiSpace, F.Id("i"), Sp, InMacro, Sp, Iota, Sp,
                        Comma),
                    Seq(Quad, Sp, F.Id("P"), Underscore, Grp(Pi, Sp, Comma, Sp, Varepsilon), Open, F.Id("v"), Close,
                        Underscore, F.Id("i"), Eq, Varepsilon, Sp, Underscore, F.Id("i"), Sp, Cdot, Sp, F.Id("v"),
                        Underscore, Grp(Pi, Sp, Open, F.Id("i"), Close)))),
                "These maps permute the coordinates and change some signs. In the plane they are the eight symmetries "
                + "of the square around the origin."),
            Theorem("symmetric-steps", "scaleLaw_symmetric_iff", "Symmetric steps of radius one",
                Rows(
                    Seq(Forall, Sp, Iota, Sp, Colon, Sp, Op("Finite"), Comma, Sp, SemiSpace, F.Id("F"), Colon, Sp,
                        Fn("Set", Seq(Z, Caret, Iota)), Sp, To, Sp, Fn("Set", Seq(Z, Caret, Iota)), Comma),
                    Seq(Quad, Sp, Open, Forall, Sp, F.Id("p"), Sp, InMacro, Sp, Z, Caret, Iota, Sp, Comma, Sp,
                        SemiSpace, F.Id("X"), Sp, Subseteq, Sp, Z, Caret, Iota, Sp, Comma, Sp, SemiSpace, F.Id("F"),
                        Open, F.Id("X"), Plus, F.Id("p"), Close, Eq, F.Id("F"), Open, F.Id("X"), Close, Plus,
                        F.Id("p"), Close),
                    Seq(Quad, Sp, Land, Sp, Open, Forall, Sp, F.Id("C"), Sp, Subseteq, Sp,
                        Fn("Set", Seq(Z, Caret, Iota)), Comma, Sp, SemiSpace, F.Id("F"), Open, Cup, Sp, Underscore,
                        Grp(F.Id("X"), Sp, InMacro, Sp, F.Id("C")), F.Id("X"), Close, Eq, Sp, Cup, Sp, Underscore,
                        Grp(F.Id("X"), Sp, InMacro, Sp, F.Id("C")), F.Id("F"), Open, F.Id("X"), Close, Close),
                    Seq(Quad, Sp, Land, Sp, Open, Forall, Sp, Pi, Sp, InMacro, Sp, Fn("Perm", Iota), Comma, Sp,
                        SemiSpace, Varepsilon, Sp, Colon, Sp, Iota, Sp, To, Sp, OpenBrace, Minus, D(1), Comma, Sp,
                        D(1), CloseBrace, Comma, Sp, SemiSpace, F.Id("X"), Sp, Subseteq, Sp, Z, Caret, Iota, Sp, Comma),
                    Seq(Quad, Sp, Quad, Sp, F.Id("F"), Open, F.Id("P"), Underscore,
                        Grp(Pi, Sp, Comma, Sp, Varepsilon), Open, F.Id("X"), Close, Close, Eq, F.Id("P"), Underscore,
                        Grp(Pi, Sp, Comma, Sp, Varepsilon), Open, F.Id("F"), Open, F.Id("X"), Close, Close, Close),
                    Seq(Quad, Sp, Land, Sp, F.Id("F"), Open, OpenBrace, D(0), CloseBrace, Close, Sp, Subseteq, Sp,
                        OpenBrace, Minus, D(1), Comma, Sp, D(0), Comma, Sp, D(1), CloseBrace, Caret, Iota, Sp,
                        Rightarrow),
                    Seq(Quad, Sp, Quad, Sp, Forall, Sp, F.Id("b"), Sp, InMacro, Sp, N, Comma, Sp, SemiSpace, D(2), Sp,
                        Leq, Sp, F.Id("b"), Sp, Rightarrow, Sp, Open, Fn("SetScaleLaw", F.Id("F"), F.Id("b")), Sp,
                        Leftrightarrow, Sp, Open, Forall, Sp, F.Id("X"), Sp, Subseteq, Sp, Z, Caret, Iota, Sp, Comma,
                        Sp, SemiSpace, F.Id("F"), Open, F.Id("X"), Close, Eq, Sp, Emptyset, Close),
                    Seq(Quad, Sp, Quad, Sp, Quad, Sp, Lor, Sp, Open, Forall, Sp, F.Id("X"), Sp, Subseteq, Sp, Z,
                        Caret, Iota, Sp, Comma, Sp, SemiSpace, F.Id("F"), Open, F.Id("X"), Close, Eq, F.Id("X"),
                        Close, Sp, Lor, Sp, Open, Forall, Sp, F.Id("X"), Sp, Subseteq, Sp, Z, Caret, Iota, Sp, Comma,
                        Sp, SemiSpace, F.Id("F"), Open, F.Id("X"), Close, Eq, F.Id("X"), Plus, OpenBrace, Minus, D(1),
                        Comma, Sp, D(0), Comma, Sp, D(1), CloseBrace, Caret, Iota, Close, Close)),
                AssessedProvenance.FromRepo(),
                "The unions range over all families of sets, including the empty family, so F sends the empty set to "
                + "itself. A step that commutes with shifts and with unions is determined by the image N of one cell, "
                + "and it is the step from X to X + N. The symmetries of the axes act on N. If N is a box, its sides "
                + "are equal intervals that are symmetric about 0, and inside the cube of side 3 only the single point "
                + "and the whole cube remain.",
                "In dimension at least 2, the step to the nearest neighbours in the directions of the axes, with or "
                + "without the cell itself, is symmetric and is none of the three. So it fails the law at every b at "
                + "least 2.",
                "Here too the number of coordinates has to be finite. With infinitely many coordinates, the vectors "
                + "with entries -1, 0 and 1 of which finitely many are nonzero give a fourth step that satisfies all "
                + "conditions and the law.")),
        [
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S1/Dynamics/Symbolic/BlockInflation/ScaleSets")),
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
