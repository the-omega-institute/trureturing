using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Dynamics.Symbolic.BlockInflation;

internal sealed class MaxMinRulesDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Dynamics/Symbolic/BlockInflation/MaxMinRules.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "In every dimension at least two there are infinitely many binary rules that satisfy the scale law at "
            + "every scale and are neither an OR nor an AND over a finite set of shifts.",
        H("Exact Rules Beyond OR and AND"),
        Blocks(
            Paragraph(Text("An OR over a box of shifts and an AND over a box satisfy the scale law at every scale. Shifts "
                + "are the special case of one point. On the line these and the constant rules are the only "
                + "binary cellular automata with all scales. In the plane there are more, and there are "
                + "infinitely many of them.")),
            Definition("maxmin-rules", "maxMinRule", "The rules",
                StatementSource.FromAuthor(Rows(
                    Seq(Forall, Sp, Iota, Sp, Colon, Sp, Op("Type"), Comma, Sp, SemiSpace, F.Id("i"), Comma, Sp,
                        F.Id("j"), Sp, InMacro, Sp, Iota, Sp, Comma, Sp, SemiSpace, F.Id("h"), Sp, InMacro, Sp, N,
                        Comma, Sp, SemiSpace, F.Id("x"), Colon, Sp, Z, Caret, Iota, Sp, To, Sp, OpenBrace, D(0),
                        Comma, Sp, D(1), CloseBrace, Comma, Sp, SemiSpace, F.Id("v"), Sp, InMacro, Sp, Z, Caret, Iota,
                        Sp, Comma),
                    Seq(Quad, Sp, F.Id("M"), Underscore, Grp(F.Id("i"), Comma, Sp, F.Id("j"), Comma, Sp, F.Id("h")),
                        Open, F.Id("x"), Close, Open, F.Id("v"), Close, Eq, Sp, Max, Sp, Underscore,
                        Grp(D(0), Sp, Leq, Sp, F.Id("s"), Sp, Leq, Sp, F.Id("h")), Sp, Min, Sp, Underscore,
                        Grp(D(0), Sp, Leq, Sp, F.Id("t"), Sp, Leq, Sp, D(1)), F.Id("x"), Open, F.Id("v"), Plus,
                        F.Id("s"), Sp, Cdot, Sp, F.Id("e"), Underscore, F.Id("i"), Plus, F.Id("t"), Sp, Cdot, Sp,
                        F.Id("e"), Underscore, F.Id("j"), Close))),
                "In the plane, with i horizontal and j vertical, the new value of a cell is 1 when one of the h + 1 "
                + "vertical dominoes that start in the row of the cell, at the horizontal distances 0, 1, up to h, is "
                + "filled with ones."),
            Theorem("maxmin-exact", "maxMinRule_exact", "Infinitely many exact rules",
                Rows(
                    Seq(Forall, Sp, Iota, Sp, Colon, Sp, Op("Type"), Comma, Sp, SemiSpace, F.Id("i"), Comma, Sp,
                        F.Id("j"), Sp, InMacro, Sp, Iota, Sp, Comma, Sp, SemiSpace, F.Id("i"), Sp, Neq, Sp, F.Id("j"),
                        Sp, Rightarrow, Sp, Open, Forall, Sp, F.Id("h"), Comma, Sp, F.Id("k"), Sp, InMacro, Sp, N,
                        Comma, Sp, SemiSpace, F.Id("M"), Underscore,
                        Grp(F.Id("i"), Comma, Sp, F.Id("j"), Comma, Sp, F.Id("h")), Eq, F.Id("M"), Underscore,
                        Grp(F.Id("i"), Comma, Sp, F.Id("j"), Comma, Sp, F.Id("k")), Sp, Rightarrow, Sp, F.Id("h"), Eq,
                        F.Id("k"), Close),
                    Seq(Quad, Sp, Land, Sp, Forall, Sp, F.Id("h"), Sp, InMacro, Sp, N, Comma, Sp, SemiSpace, D(1), Sp,
                        Leq, Sp, F.Id("h"), Sp, Rightarrow, Sp, Open, Forall, Sp, F.Id("b"), Sp, InMacro, Sp, N,
                        Comma, Sp, SemiSpace, D(1), Sp, Leq, Sp, F.Id("b"), Sp, Rightarrow, Sp,
                        Fn("ScaleLaw", Seq(F.Id("M"), Underscore, Grp(F.Id("i"), Comma, Sp, F.Id("j"), Comma, Sp, F.Id("h"))), F.Id("b")),
                        Close),
                    Seq(Quad, Sp, Quad, Sp, Land, Sp, Forall, Sp, F.Id("N"), Sp, Subseteq, Sp, Z, Caret, Iota, Sp,
                        Comma, Sp, SemiSpace, Fn("Finite", F.Id("N")), Sp, Rightarrow),
                    Seq(Quad, Sp, Quad, Sp, Quad, Sp, Open, Exists, Sp, F.Id("x"), Colon, Sp, Z, Caret, Iota, Sp, To,
                        Sp, OpenBrace, D(0), Comma, Sp, D(1), CloseBrace, Comma, Sp, SemiSpace, F.Id("v"), Sp,
                        InMacro, Sp, Z, Caret, Iota, Sp, Comma, Sp, SemiSpace, F.Id("M"), Underscore,
                        Grp(F.Id("i"), Comma, Sp, F.Id("j"), Comma, Sp, F.Id("h")), Open, F.Id("x"), Close, Open,
                        F.Id("v"), Close, Sp, Neq, Sp, Max, Sp, Underscore,
                        Grp(F.Id("n"), Sp, InMacro, Sp, F.Id("N")), F.Id("x"), Open, F.Id("v"), Plus, F.Id("n"),
                        Close, Close),
                    Seq(Quad, Sp, Quad, Sp, Quad, Sp, Land, Sp, Open, Exists, Sp, F.Id("x"), Colon, Sp, Z, Caret,
                        Iota, Sp, To, Sp, OpenBrace, D(0), Comma, Sp, D(1), CloseBrace, Comma, Sp, SemiSpace,
                        F.Id("v"), Sp, InMacro, Sp, Z, Caret, Iota, Sp, Comma, Sp, SemiSpace, F.Id("M"), Underscore,
                        Grp(F.Id("i"), Comma, Sp, F.Id("j"), Comma, Sp, F.Id("h")), Open, F.Id("x"), Close, Open,
                        F.Id("v"), Close, Sp, Neq, Sp, Min, Sp, Underscore,
                        Grp(F.Id("n"), Sp, InMacro, Sp, F.Id("N")), F.Id("x"), Open, F.Id("v"), Plus, F.Id("n"),
                        Close, Close)),
                AssessedProvenance.FromRepo(),
                "The maximum over an empty set is 0 and the minimum over an empty set is 1, so the constant rules are "
                + "excluded as well.",
                "The law follows from the criterion for nested rules: the only quantifier after the first one has a "
                + "window of two points. The rule is not an OR, because a single 1 never produces a 1, while an OR over "
                + "a nonempty set turns some single 1 into a 1, and the OR over the empty set is constantly 0. It is "
                + "not an AND, because each of the first two dominoes alone produces a 1. They have no cell in common, "
                + "so the AND would be over the empty set, and it would be constantly 1. Two rules with different h are "
                + "distinguished by one filled domino at the larger distance.")),
        [
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S1/Dynamics/Symbolic/BlockInflation/ScaleSets")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S1/Dynamics/Symbolic/BlockInflation/NestedExtrema")),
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
