using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Dynamics.Symbolic.BlockInflation;

internal sealed class CloseScaleRulesDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Dynamics/Symbolic/BlockInflation/CloseScaleRules.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A binary rule of finite radius on the line whose scales contain close pairs is constant, a maximum "
            + "or a minimum over an interval of shifts, or a shift followed by the complement.",
        H("Rules on the Line with Close Scales"),
        Blocks(
            Paragraph(Text("A rule on the line with two colours that looks the same at two scales b and b + t, with t much "
                + "smaller than b, has very little freedom. This page shows that it is one of a few explicit "
                + "rules: constant, a maximum over an interval, a minimum over an interval, or a shift with "
                + "exchanged colours.")),
            Definition("window-rules", "IsWindowRule", "Constants, maxima and minima over intervals",
                StatementSource.FromAuthor(Rows(
                    Seq(Forall, Sp, F.Id("F"), Colon, Sp, OpenBrace, D(0), Comma, Sp, D(1), CloseBrace, Caret, Grp(Z),
                        Sp, To, Sp, OpenBrace, D(0), Comma, Sp, D(1), CloseBrace, Caret, Grp(Z), Comma, Sp, Quad, Sp,
                        Fn("IsWindowRule", F.Id("F")), Sp, Leftrightarrow),
                    Seq(Quad, Sp, Open, Exists, Sp, F.Id("a"), Sp, InMacro, Sp, OpenBrace, D(0), Comma, Sp, D(1),
                        CloseBrace, Comma, Sp, SemiSpace, Sp, Forall, Sp, F.Id("x"), Colon, Sp, Z, Sp, To, Sp,
                        OpenBrace, D(0), Comma, Sp, D(1), CloseBrace, Comma, Sp, SemiSpace, F.Id("F"), Open,
                        F.Id("x"), Close, Eq, Overline, Grp(F.Id("a")), Close),
                    Seq(Quad, Sp, Lor, Sp, Exists, Sp, F.Id("m"), Comma, Sp, F.Id("n"), Sp, InMacro, Sp, Z, Comma, Sp,
                        SemiSpace, F.Id("m"), Sp, Leq, Sp, F.Id("n"), Sp, Land, Sp, Open, Open, Forall, Sp, F.Id("x"),
                        Colon, Sp, Z, Sp, To, Sp, OpenBrace, D(0), Comma, Sp, D(1), CloseBrace, Comma, Sp, SemiSpace,
                        F.Id("i"), Sp, InMacro, Sp, Z, Comma, Sp, SemiSpace, F.Id("F"), Open, F.Id("x"), Close, Open,
                        F.Id("i"), Close, Eq, Sp, Max, Sp, Underscore,
                        Grp(F.Id("m"), Sp, Leq, Sp, F.Id("j"), Sp, Leq, Sp, F.Id("n")), F.Id("x"), Open, F.Id("i"),
                        Plus, F.Id("j"), Close, Close),
                    Seq(Quad, Sp, Quad, Sp, Lor, Sp, Open, Forall, Sp, F.Id("x"), Colon, Sp, Z, Sp, To, Sp, OpenBrace,
                        D(0), Comma, Sp, D(1), CloseBrace, Comma, Sp, SemiSpace, F.Id("i"), Sp, InMacro, Sp, Z, Comma,
                        Sp, SemiSpace, F.Id("F"), Open, F.Id("x"), Close, Open, F.Id("i"), Close, Eq, Sp, Min, Sp,
                        Underscore, Grp(F.Id("m"), Sp, Leq, Sp, F.Id("j"), Sp, Leq, Sp, F.Id("n")), F.Id("x"), Open,
                        F.Id("i"), Plus, F.Id("j"), Close, Close, Close))),
                "For m = n the maximum and the minimum are the same rule, a shift."),
            Definition("complement-shifts", "IsComplementShift", "Shifts followed by the complement",
                StatementSource.FromAuthor(Rows(
                    Seq(Forall, Sp, F.Id("F"), Colon, Sp, OpenBrace, D(0), Comma, Sp, D(1), CloseBrace, Caret, Grp(Z),
                        Sp, To, Sp, OpenBrace, D(0), Comma, Sp, D(1), CloseBrace, Caret, Grp(Z), Comma, Sp, Quad, Sp,
                        Fn("IsComplementShift", F.Id("F")), Sp, Leftrightarrow),
                    Seq(Quad, Sp, Exists, Sp, F.Id("p"), Sp, InMacro, Sp, Z, Comma, Sp, SemiSpace, Sp, Forall, Sp,
                        F.Id("x"), Colon, Sp, Z, Sp, To, Sp, OpenBrace, D(0), Comma, Sp, D(1), CloseBrace, Comma, Sp,
                        SemiSpace, F.Id("i"), Sp, InMacro, Sp, Z, Comma, Sp, SemiSpace, F.Id("F"), Open, F.Id("x"),
                        Close, Open, F.Id("i"), Close, Eq, D(1), Minus, F.Id("x"), Open, F.Id("i"), Plus, F.Id("p"),
                        Close))),
                "The picture is moved and its two colours are exchanged."),
            Theorem("close-scales-classification", "window_or_complement", "The classification under close scales",
                Rows(
                    Seq(Forall, Sp, F.Id("r"), Sp, InMacro, Sp, N, Comma, Sp, SemiSpace, F.Id("F"), Colon, Sp,
                        OpenBrace, D(0), Comma, Sp, D(1), CloseBrace, Caret, Grp(Z), Sp, To, Sp, OpenBrace, D(0),
                        Comma, Sp, D(1), CloseBrace, Caret, Grp(Z), Comma, Sp, SemiSpace,
                        Fn("HasRadius", F.Id("r"), F.Id("F")), Sp, Land, Sp,
                        Fn("HasClosePairs", Seq(F.Id("S"), Open, F.Id("F"), Close)), Sp, Rightarrow),
                    Seq(Quad, Sp, Fn("IsWindowRule", F.Id("F")), Sp, Lor, Sp, Fn("IsComplementShift", F.Id("F")))),
                AssessedProvenance.FromRepo(),
                "The images of the constant pictures and of the pictures with one wall are known, and they are the "
                + "images under exactly one rule G of the list. If all runs of a picture are at least as long as the "
                + "window of the rule, every window sees at most one wall, so F and G agree on this picture. An "
                + "enlargement by a large scale b has such long runs.",
                "If G is constant, one step is enough, and if G is a shift or a complemented shift, it keeps the "
                + "length of all runs and the argument can be repeated for b steps. Then F and G have the same enlarged "
                + "image, and F = G.",
                "The remaining case is a maximum over at least two shifts, or a minimum, which is the same after an "
                + "exchange of the colours. Now the runs of zeros become shorter, by a fixed number h of cells in every "
                + "step. A run of length b l with l > h survives b steps with a length of at least b. A run with l at "
                + "most h becomes too short for the comparison. Here the two close scales are used once more: the "
                + "number of zeros in the image, counted at the scale b + t, is at most the number counted at the scale "
                + "b, so there are none, and the run closes. After its closing time the picture is constant near it. "
                + "Different runs of zeros stay farther apart than the window, so they do not influence each other, and "
                + "F agrees with G on every enlargement.")),
        [
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S1/Dynamics/Symbolic/BlockInflation/ScaleSets")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S1/Dynamics/Symbolic/BlockInflation/CloseScales")),
            DocumentEdge.Dependency.Create(GidRef.Create("D5/S1/Dynamics/Symbolic/BlockInflation/WallImages")),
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
