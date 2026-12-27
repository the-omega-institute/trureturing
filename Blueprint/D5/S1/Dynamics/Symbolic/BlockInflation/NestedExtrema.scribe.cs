using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Dynamics.Symbolic.BlockInflation;

internal sealed class NestedExtremaDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Dynamics/Symbolic/BlockInflation/NestedExtrema.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A nested rule of maxima and minima over intervals along distinct axes satisfies the scale law at one "
            + "b at least 2 exactly when every window outside the first block of equal quantifiers has two points.",
        H("Nested Maxima and Minima at Two Scales"),
        Blocks(
            Paragraph(Text("Two players look at a picture with numbers in the cells. The first player wants to end at a "
                + "large number, the second at a small one. The first moves along the first axis by an amount of "
                + "free choice from an interval, then the second moves along the second axis by an amount from "
                + "another interval, and so on. The value of this game, as a function of the starting cell, is a "
                + "rule on pictures: a maximum over one axis of a minimum over the next axis, and so on.")),
            Paragraph(Text("After an enlargement by b the same game is played for b rounds with small moves. The question "
                + "is whether the value stays the same. The players now see part of the other moves before they "
                + "finish their own, and this can help them. The theorem says exactly when it does not: the "
                + "windows after the first change of players must have two points.")),
            Definition("quantifiers", "Quantifier", "One quantifier",
                StatementSource.FromAuthor(Rows(
                    Seq(Forall, Sp, Iota, Sp, Colon, Sp, Op("Type"), Comma, Sp, Quad, Sp, Fn("Quantifier", Iota), Eq,
                        OpenBrace, Open, F.Id("k"), Comma, Sp, F.Id("m"), Comma, Sp, F.Id("s"), Comma, Sp, F.Id("t"),
                        Close, Sp, Mid, Sp, F.Id("k"), Sp, InMacro, Sp, Iota, Sp, Comma, Sp, SemiSpace, F.Id("m"), Sp,
                        InMacro, Sp, OpenBrace, Op("max"), Comma, Sp, Op("min"), CloseBrace, Comma, Sp, SemiSpace,
                        F.Id("s"), Comma, Sp, F.Id("t"), Sp, InMacro, Sp, Z, Comma, Sp, SemiSpace, F.Id("s"), Sp, Leq,
                        Sp, F.Id("t"), CloseBrace))),
                "A quantifier names an axis k, a maximum or a minimum, and a window, the nonempty interval of the "
                + "integers from s to t."),
            Definition("quantifier-step", "quantifierStep", "The rule of one quantifier",
                StatementSource.FromAuthor(Rows(
                    Seq(Forall, Sp, Iota, Sp, Colon, Sp, Op("Type"), Comma, Sp, SemiSpace, F.Id("A"), Colon, Sp,
                        Op("Lattice"), Comma, Sp, SemiSpace, F.Id("k"), Sp, InMacro, Sp, Iota, Sp, Comma, Sp,
                        SemiSpace, F.Id("s"), Comma, Sp, F.Id("t"), Sp, InMacro, Sp, Z, Comma, Sp, SemiSpace,
                        F.Id("s"), Sp, Leq, Sp, F.Id("t"), Sp, Rightarrow, Sp, Forall, Sp, F.Id("x"), Colon, Sp, Z,
                        Caret, Iota, Sp, To, Sp, F.Id("A"), Comma, Sp, SemiSpace, F.Id("v"), Sp, InMacro, Sp, Z,
                        Caret, Iota, Sp, Comma),
                    Seq(Quad, Sp,
                        Fn("step", Seq(Open, F.Id("k"), Comma, Sp, Op("max"), Comma, Sp, F.Id("s"), Comma, Sp, F.Id("t"), Close), F.Id("x")),
                        Open, F.Id("v"), Close, Eq, Sp, Max, Sp, Underscore,
                        Grp(F.Id("s"), Sp, Leq, Sp, F.Id("i"), Sp, Leq, Sp, F.Id("t")), F.Id("x"), Open, F.Id("v"),
                        Plus, F.Id("i"), Sp, Cdot, Sp, F.Id("e"), Underscore, F.Id("k"), Close),
                    Seq(Quad, Sp, Land, Sp,
                        Fn("step", Seq(Open, F.Id("k"), Comma, Sp, Op("min"), Comma, Sp, F.Id("s"), Comma, Sp, F.Id("t"), Close), F.Id("x")),
                        Open, F.Id("v"), Close, Eq, Sp, Min, Sp, Underscore,
                        Grp(F.Id("s"), Sp, Leq, Sp, F.Id("i"), Sp, Leq, Sp, F.Id("t")), F.Id("x"), Open, F.Id("v"),
                        Plus, F.Id("i"), Sp, Cdot, Sp, F.Id("e"), Underscore, F.Id("k"), Close))),
                "The vector e_k is the unit vector of the axis k. In a general lattice of symbols the maximum is the "
                + "join and the minimum is the meet."),
            Definition("nested-rule", "nestedRule", "Nested rules",
                StatementSource.FromAuthor(Rows(
                    Seq(Forall, Sp, Iota, Sp, Colon, Sp, Op("Type"), Comma, Sp, SemiSpace, F.Id("A"), Colon, Sp,
                        Op("Lattice"), Comma, Sp, SemiSpace, F.Id("q"), Sp, InMacro, Sp, Fn("Quantifier", Iota),
                        Comma, Sp, SemiSpace, F.Id("Q"), Sp, InMacro, Sp, Fn("List", Fn("Quantifier", Iota)), Comma,
                        Sp, SemiSpace, F.Id("x"), Colon, Sp, Z, Caret, Iota, Sp, To, Sp, F.Id("A"), Comma),
                    Seq(Quad, Sp, Fn("nestedRule", Seq(OpenBracket, SemiSpace, CloseBracket), F.Id("x")), Eq,
                        F.Id("x"), Sp, Land, Sp,
                        Fn("nestedRule", Seq(OpenBracket, F.Id("q"), Comma, Sp, F.Id("Q"), CloseBracket), F.Id("x")),
                        Eq, Fn("step", F.Id("q"), Fn("nestedRule", F.Id("Q"), F.Id("x")))))),
                "The first quantifier of the list is the outermost one and corresponds to the first move of a round. "
                + "The brackets around q and Q denote the list with the first member q, followed by the members of Q. "
                + "The empty list gives the identity."),
            Definition("outside-first-block", "outsideFirstBlock", "Outside the first block",
                StatementSource.FromAuthor(Rows(
                    Seq(Forall, Sp, Iota, Sp, Colon, Sp, Op("Type"), Comma, Sp, SemiSpace, F.Id("Q"), Sp, InMacro, Sp,
                        Fn("List", Fn("Quantifier", Iota)), Comma, Sp, Quad, Sp, Fn("outsideFirstBlock", F.Id("Q")),
                        Eq, OpenBracket, F.Id("L"), Underscore, F.Id("i"), Sp, Mid, Sp, Exists, Sp, F.Id("j"), Sp,
                        Leq, Sp, F.Id("i"), Comma, Sp, SemiSpace, Fn("type", Seq(F.Id("L"), Underscore, F.Id("j"))),
                        Sp, Neq, Sp, Fn("type", Seq(F.Id("L"), Underscore, D(0))), CloseBracket),
                    Seq(Quad, Sp, Op("where"), Sp, Quad, Sp, F.Id("L"), Eq, OpenBracket, Open, F.Id("k"), Comma, Sp,
                        F.Id("m"), Comma, Sp, F.Id("s"), Comma, Sp, F.Id("t"), Close, Sp, InMacro, Sp, F.Id("Q"), Sp,
                        Mid, Sp, F.Id("s"), Sp, Lt, Sp, F.Id("t"), CloseBracket, Comma, Sp, Quad, Sp,
                        Fn("type", Seq(Open, F.Id("k"), Comma, Sp, F.Id("m"), Comma, Sp, F.Id("s"), Comma, Sp, F.Id("t"), Close)),
                        Eq, F.Id("m")))),
                "The members of the list L are written L_0, L_1 and so on, and the square brackets keep the order of "
                + "the list.",
                "In words: delete from a list of quantifiers those whose window is a single point, since they only "
                + "shift the picture. In the remaining list the first block is the longest initial run of equal "
                + "quantifiers: all maxima or all minima. The function returns the quantifiers after this run. For the "
                + "list max, max, min, max with windows of more than one point it returns the last two quantifiers."),
            Theorem("nested-rules", "scaleLaw_nestedRule_iff", "The criterion for nested rules",
                Rows(
                    Seq(Forall, Sp, Iota, Sp, Colon, Sp, Op("Type"), Comma, Sp, SemiSpace, F.Id("A"), Colon, Sp,
                        Op("Lattice"), Comma, Sp, SemiSpace, Open, Exists, Sp, F.Id("a"), Comma, Sp, F.Id("c"), Sp,
                        InMacro, Sp, F.Id("A"), Comma, Sp, SemiSpace, F.Id("a"), Sp, Neq, Sp, F.Id("c"), Close, Sp,
                        Rightarrow),
                    Seq(Quad, Sp, Forall, Sp, F.Id("Q"), Sp, InMacro, Sp, Fn("List", Fn("Quantifier", Iota)), Comma,
                        Sp, SemiSpace, Fn("Distinct", Fn("axes", F.Id("Q"))), Sp, Rightarrow, Sp, Forall, Sp,
                        F.Id("b"), Sp, InMacro, Sp, N, Comma, Sp, SemiSpace, D(2), Sp, Leq, Sp, F.Id("b"), Sp,
                        Rightarrow),
                    Seq(Quad, Sp, Quad, Sp, Open, Fn("ScaleLaw", Fn("nestedRule", F.Id("Q")), F.Id("b")), Sp,
                        Leftrightarrow, Sp, Forall, Sp, Open, F.Id("k"), Comma, Sp, F.Id("m"), Comma, Sp, F.Id("s"),
                        Comma, Sp, F.Id("t"), Close, Sp, InMacro, Sp, Fn("outsideFirstBlock", F.Id("Q")), Comma, Sp,
                        SemiSpace, F.Id("t"), Eq, F.Id("s"), Plus, D(1), Close)),
                AssessedProvenance.FromRepo(),
                "The axes of the quantifiers in the list have to be different from each other. The list may use only "
                + "some of the axes, and the alphabet is any lattice with at least two elements, for instance the two "
                + "colours 0 and 1 with their order. The condition does not mention b, so the law at one scale at least "
                + "2 gives the law at all scales.",
                "If only maxima occur, the rule is a maximum over a box and the condition is empty. The first rules "
                + "that mix the two are the maxima over s from 0 to h of the minima over t in {0, 1}: they satisfy the "
                + "law at every scale, for every h.",
                "For sufficiency, the players of the first block repeat the same move in every round. The owner of a "
                + "later axis has a window of two points. This player makes small steps until the position on the axis "
                + "is the last cell of the first block, and waits there. In the last round both blocks can still be "
                + "reached, and the final blocks of all earlier axes are known, as in the original game. So each player "
                + "can secure the value of the original game.",
                "For necessity, let a minimum over at least three points come after a maximum over at least two. "
                + "There is a picture on these two axes in which the first player loses the original game. In the game "
                + "with b rounds this player starts in the last cell of a block and waits until the last round. By then "
                + "it is visible whether the opponent has left the first block, and the first player goes to the row in "
                + "which the opponent can no longer reach a zero.")),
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
