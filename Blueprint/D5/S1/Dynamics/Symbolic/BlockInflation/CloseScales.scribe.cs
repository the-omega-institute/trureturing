using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Dynamics.Symbolic.BlockInflation;

internal sealed class CloseScalesDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Dynamics/Symbolic/BlockInflation/CloseScales.";

    private static readonly LibraryNoteRef Semigroups =
        LibraryNoteRef.Create("D5/L/Scale/manners2015pyjama");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A set of positive integers that contains 1, is closed under multiplication and has two "
            + "multiplicatively independent members contains large pairs with a relatively small gap divisible by a "
            + "prescribed integer.",
        H("Close Pairs in a Multiplicative Set of Integers"),
        Blocks(
            Paragraph(Text("The powers of 2 become sparse: each one is twice the one before, so the relative gap never "
                + "gets small. The numbers of the form 2^m 3^n behave differently. Among them are 8 and 9, 243 "
                + "and 256, 2048 and 2187, and the ratio of neighbours tends to 1. This difference between one "
                + "generator and two independent ones is the reason why two independent scales restrict a rule so "
                + "much more than one.")),
            Paragraph(Text("For the application the gap has to satisfy a congruence as well, and this can be arranged by "
                + "an argument with pigeonholes.")),
            Definition("close-pairs", "HasClosePairs", "Sets with close pairs",
                StatementSource.FromAuthor(Rows(
                    Seq(Forall, Sp, F.Id("S"), Sp, Leq, Sp, Open, N, Comma, Sp, Cdot, Close, Comma, Sp, Quad, Sp,
                        Fn("HasClosePairs", F.Id("S")), Sp, Leftrightarrow, Sp, Forall, Sp, F.Id("K"), Comma, Sp,
                        F.Id("B"), Comma, Sp, F.Id("h"), Sp, InMacro, Sp, N, Comma, Sp, SemiSpace, D(0), Sp, Lt, Sp,
                        F.Id("h"), Sp, Rightarrow),
                    Seq(Quad, Sp, Exists, Sp, F.Id("b"), Sp, InMacro, Sp, F.Id("S"), Comma, Sp, SemiSpace, F.Id("t"),
                        Sp, InMacro, Sp, N, Comma, Sp, SemiSpace, D(1), Sp, Leq, Sp, F.Id("t"), Sp, Land, Sp,
                        F.Id("b"), Plus, F.Id("t"), Sp, InMacro, Sp, F.Id("S"), Sp, Land, Sp, F.Id("B"), Sp, Leq, Sp,
                        F.Id("b"), Sp, Land, Sp, F.Id("h"), Sp, Mid, Sp, F.Id("t"), Sp, Land, Sp, F.Id("K"), Sp, Cdot,
                        Sp, F.Id("t"), Sp, Leq, Sp, F.Id("b")))),
                "Here S is a set of natural numbers that contains 1 and is closed under multiplication. The pair is b "
                + "and b + t. The number K controls the relative size of the gap, B is a lower bound for the pair, and "
                + "h is a prescribed divisor of the gap."),
            Theorem("existence-of-close-pairs", "exists_close_pair", "Two independent members give close pairs",
                Rows(
                    Seq(Forall, Sp, F.Id("S"), Sp, Leq, Sp, Open, N, Comma, Sp, Cdot, Close, Comma, Sp, SemiSpace,
                        Alpha, Sp, Comma, Sp, Beta, Sp, InMacro, Sp, F.Id("S"), Comma, Sp, SemiSpace, D(2), Sp, Leq,
                        Sp, Alpha, Sp, Land, Sp, D(2), Sp, Leq, Sp, Beta, Sp, Land, Sp, Fn("MultIndep", Alpha, Beta),
                        Sp, Rightarrow),
                    Seq(Quad, Sp, Forall, Sp, F.Id("h"), Comma, Sp, F.Id("K"), Comma, Sp, F.Id("B"), Sp, InMacro, Sp,
                        N, Comma, Sp, SemiSpace, D(0), Sp, Lt, Sp, F.Id("h"), Sp, Rightarrow),
                    Seq(Quad, Sp, Quad, Sp, Exists, Sp, F.Id("b"), Sp, InMacro, Sp, F.Id("S"), Comma, Sp, SemiSpace,
                        F.Id("t"), Sp, InMacro, Sp, N, Comma, Sp, SemiSpace, D(1), Sp, Leq, Sp, F.Id("t"), Sp, Land,
                        Sp, F.Id("b"), Plus, F.Id("t"), Sp, InMacro, Sp, F.Id("S"), Sp, Land, Sp, F.Id("B"), Sp, Leq,
                        Sp, F.Id("b"), Sp, Land, Sp, F.Id("h"), Sp, Mid, Sp, F.Id("t"), Sp, Land, Sp, F.Id("K"), Sp,
                        Cdot, Sp, F.Id("t"), Sp, Leq, Sp, F.Id("b"))),
                AssessedProvenance.FromRepo(Semigroups),
                "The quotient of the logarithms of alpha and beta is irrational. So there are products of integer "
                + "powers of alpha and beta that are larger than 1 and as close to 1 as one likes. Write such a product "
                + "as u / v with u and v in S. Multiply the h + 1 numbers u^i v^(h-i), for i from 0 to h, by a large "
                + "member of S. They increase with i, and the quotient of any two of them is close to 1. Two of them "
                + "have the same remainder modulo h, and these two are the pair.",
                "Without the condition on h, and for the numbers 2^r 3^s, the statement also follows from the lemma "
                + "cited here, which is related to a lemma of Furstenberg: small multiples of the set of these numbers "
                + "come close to every point of the unit interval.")),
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

    private static Formula Op(string name) => Seq(Operatorname, Grp(F.Id(name)));

    private static Formula Fn(string name, params Formula[] arguments) =>
        new Formula.Apply(Op(name), [.. arguments]);
}
