using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Digit;

internal sealed class WordCutCountDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Digit/WordCutCount.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Coincidences and exact number of distinct prefix-suffix cuts of a word written in a fixed number of digits.",
        H("Distinct cuts of a word"),
        Blocks(
            Paragraph(Text(
                "A word of N base-B digits is a natural number w below B^N, with leading zeros allowed. "
                + "Cutting it after c digits gives two numbers, the value of the first c digits "
                + "and the value of the last N − c digits. All variables are natural numbers.")),
            Describe.Lean(
                DescribeId.Create("word-cut-count-cut"),
                DeclarationHandle.Create(Prefix + "cut"),
                H("The cut after c digits"),
                StatementSource.FromAuthor(CutFormula()),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The first entry is the prefix and the second is the suffix. The definition is used for c ≤ N."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("word-cut-count-classification"),
                DeclarationHandle.Create(Prefix + "cut_coincidences_and_count"),
                H("Which cuts coincide, and how many are distinct"),
                StatementSource.FromAuthor(Statement()),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Here s(B,w) is the number of base-B digits of w without leading zeros, with s(B,0) = 0. "
                        + "The first clause says that exactly the cuts 0, 1, …, N − s(B,w) coincide with one another. "
                        + "The second counts the distinct pairs. The third says that all N + 1 cuts differ "
                        + "exactly when the leading digit of the N-digit word is nonzero.")),
                    Paragraph(Text(
                        "For c < d the prefix at d is the prefix at c followed by d − c further digits, so the prefix at c "
                        + "is the quotient of the prefix at d by B^(d−c). A positive number is strictly larger than its "
                        + "quotient by a number above one. Two equal prefixes are therefore both zero, "
                        + "and the prefix at d is zero exactly when w < B^(N−d), that is s(B,w) ≤ N − d. "
                        + "Conversely every cut with prefix zero is the pair (0, w).")),
                    Paragraph(Text(
                        "Every cut before N − s(B,w) equals the cut at N − s(B,w), and the cuts from there up to N "
                        + "are pairwise different, which leaves s(B,w) + 1 pairs. Zero digits after the first nonzero "
                        + "digit cause no coincidence. No condition on the base is needed. For B = 0 and B = 1 the bound "
                        + "w < B^N leaves only w = 0, and B = 0 also forces N = 0, so the first and third clauses are then empty. The condition 1 ≤ N in the third clause is needed, because for "
                        + "N = 0 the single cut is trivially distinct while w = 0 lies below B^0 = 1. "
                        + "The other two hypotheses are needed as well, as two examples checked by hand show. "
                        + "The bound w < B^N is needed for the count: for B = 2, N = 0 and w = 1 there is one cut while "
                        + "s(B,w) = 1. The condition d ≤ N is needed in the first clause: a cut beyond N equals the cut "
                        + "at N, so for N = 0 and w = 0 the cuts 0 and 1 agree although 1 > N − s(B,w)."))),
                DescribeRole.Theorem))));

    private static Formula Call(string name, params Formula[] args)
    {
        var items = new List<Formula> { Operatorname, Grp(F.Id(name)), Open };
        for (var i = 0; i < args.Length; i++)
        {
            if (i > 0) { items.Add(Comma); }
            items.Add(args[i]);
        }
        items.Add(Close);
        return Seq([.. items]);
    }

    private static Formula Pow(Formula exponent) => Seq(F.Id("B"), Caret, Grp(exponent));

    private static Formula Cut(Formula c) => Call("cut", F.Id("B"), F.Id("N"), F.Id("w"), c);

    private static Formula CutFormula()
    {
        var c = F.Id("c");
        var w = F.Id("w");
        var power = Pow(Seq(F.Id("N"), Minus, c));
        return Disp(Seq(Cut(c), Eq, Open, Lfloor, Sp, w, Slash, power, Rfloor, Comma, Sp,
            w, Sp, Operatorname, Grp(F.Id("mod")), Sp, power, Close));
    }

    private static Formula Statement()
    {
        var b = F.Id("B");
        var n = F.Id("N");
        var w = F.Id("w");
        var c = F.Id("c");
        var d = F.Id("d");
        var s = Call("s", b, w);
        return Disp(new Formula.Aligned([
            Seq(Amp, Forall, Sp, b, Comma, n, Comma, w, InMacro, Mathbb, Grp(F.Id("N")), Comma, Quad, Sp,
                w, Lt, Pow(n), Implies),
            Seq(Amp, Open, Forall, Sp, c, Comma, d, InMacro, Mathbb, Grp(F.Id("N")), Comma, Sp,
                c, Lt, d, Land, Sp, d, Le, Sp, n, Implies, Sp,
                Open, Cut(c), Eq, Cut(d), Iff, Sp, d, Le, Sp, n, Minus, s, Close, Close),
            Seq(Amp, Land, Sp, Lvert, OpenBrace, Cut(c), Mid, Sp, D(0), Le, Sp, c, Le, Sp, n, CloseBrace, Rvert,
                Eq, s, Plus, D(1)),
            Seq(Amp, Land, Sp, Open, D(1), Le, Sp, n, Implies, Sp, Open, Open, Forall, Sp, c, Comma, d, Le, Sp, n,
                Comma, Sp, Cut(c), Eq, Cut(d), Implies, Sp, c, Eq, d, Close, Iff, Sp,
                Pow(Seq(n, Minus, D(1))), Le, Sp, w, Close, Close),
        ]));
    }
}
