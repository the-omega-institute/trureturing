using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Words.Permutations.Mamede;

internal sealed class ExcursionSpikesDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The prescribed three-run excursion forces a strict peak in the segment lengths.",
        H("Segment lengths of a prescribed excursion"),
        Blocks(Describe.Lean(
            DescribeId.Create("mamede-consecutive-chain"),
            DeclarationHandle.Create("D5/S1/Words/Permutations/Mamede/ExcursionSpikes.consecutive_chain"),
            H("Consecutive words as list chains"),
            StatementSource.FromAuthor(ConsecutiveChain()),
            AssessedProvenance.FromRepo(
                LibraryNoteRef.Create("D5/L/Words/mamede2026commutation")),
            Blocks(Paragraph(Text("IsChain checks the relation between successive letters of the list. "
                + "The relation says that either letter is exactly one greater than the other. "
                + "The equivalence covers every natural-number word, including the empty word and "
                + "singletons where both conditions hold vacuously. The list-chain form is used "
                + "in the quotient, run and length arguments."))),
            DescribeRole.Theorem),
            Describe.Lean(
            DescribeId.Create("mamede-interior-excursion-nonoscillation"),
            DeclarationHandle.Create(
                "D5/S1/Words/Permutations/Mamede/ExcursionSpikes.shaped_word_nonoscillating"),
            H("A prescribed excursion is nonoscillating"),
            StatementSource.FromAuthor(Statement()),
            AssessedProvenance.FromRepo(
                LibraryNoteRef.Create("D5/L/Words/mamede2026commutation")),
            Blocks(Paragraph(Text("The source shape prescribes a descent from j to m, an ascent "
                + "from m to M and a final descent, with support bounds on the outer words. "
                + "Write k = min(i,M−1). If i is below M, the final descent ends at i. "
                + "For i at least M, natural-number subtraction truncates the final run to the "
                + "single letter M−1, and the bounds force q to be empty. In both cases, "
                + "the source-shape factorization is p followed by the descent from j to m, "
                + "the ascent to M, the descent to k, and q. Every letter of p is below j, "
                + "so a nonempty p joins the descent at a strict local maximum j. Every letter "
                + "of q is above k, so a nonempty q joins the final descent at a strict local "
                + "minimum k. The strict turns at m and M follow from the three inequalities "
                + "and the clamped endpoint. When p or q is empty, the corresponding spike is "
                + "a padded word endpoint. Thus j, m, M and k are four successive spikes. "
                + "The corresponding contiguous length block j−m, M−m, M−k has a strict middle maximum. "
                + "The proof allows arbitrary neighboring letters in the outer words, including equal "
                + "letters at their endpoints. Lengths(w) is the list of segment lengths between successive "
                + "spikes, Infix denotes a contiguous sublist, and Increasing denotes weak increase.")),
                Paragraph(Text("Each strict inequality is necessary. With p and q empty, "
                + "(m,M,i,j) = (1,3,1,2) gives the word [2,1,2,3,2,1] and lengths [1,2,2] "
                + "when m < i is omitted. Omitting m < j permits (1,3,2,1), the word "
                + "[1,2,3,2] and lengths [2,1]. Omitting j < M permits (1,3,2,3), "
                + "the word [3,2,1,2,3,2] and lengths [2,2,1]. All three satisfy the remaining "
                + "inequalities and sourceShape, and each length list is monotone in one direction. "
                + "The sourceShape hypothesis is also necessary, since its omission allows the "
                + "empty word with an empty, weakly increasing length list."))),
            DescribeRole.Theorem))));

    private static Formula ConsecutiveChain()
    {
        var w = F.Id("w");
        var x = F.Id("x");
        var y = F.Id("y");
        var relation = Seq(Operatorname, Grp(F.Id("fun")), Sp,
            Open, x, Colon, Sp, F.Id("Nat"), Close, Sp,
            Open, y, Colon, Sp, F.Id("Nat"), Close, Sp, Mapsto, Sp,
            x, Sp, Plus, Sp, D(1), Sp, Eq, Sp, y, Sp, Lor, Sp,
            y, Sp, Plus, Sp, D(1), Sp, Eq, Sp, x);
        return Disp(All("w", Call("List", F.Id("Nat")), Seq(
            Call("consecutive", w), Sp, Iff, Sp, Call("IsChain", w, relation))));
    }

    private static Formula Statement()
    {
        var m = F.Id("m");
        var max = F.Id("M");
        var i = F.Id("i");
        var j = F.Id("j");
        var w = F.Id("w");
        var p = F.Id("p");
        var q = F.Id("q");
        var lengths = Call("Lengths", w);
        var block = Seq(OpenBracket, j, Sp, Minus, Sp, m, Comma, Sp,
            max, Sp, Minus, Sp, m, Comma, Sp, max, Sp, Minus, Sp,
            Call("min", i, Seq(max, Sp, Minus, Sp, D(1))), CloseBracket);
        Formula result = Seq(m, Sp, Lt, Sp, i,
            Sp, Land, Sp, m, Sp, Lt, Sp, j, Sp, Land, Sp, j, Sp, Lt, Sp, max,
            Sp, Land, Sp, Call("sourceShape", m, max, i, j, w, p, q),
            Sp, Implies, Sp, Open, Call("Infix", block, lengths), Sp, Land, Sp,
            Neg, Sp, Open, Call("Increasing", lengths), Sp, Lor, Sp,
            Call("Increasing", Call("reverse", lengths)), Close, Close);
        foreach (var name in new[] { "q", "p", "w" })
            result = All(name, Call("List", F.Id("Nat")), result);
        foreach (var name in new[] { "j", "i", "M", "m" })
            result = All(name, F.Id("Nat"), result);
        return Disp(result);
    }

    private static Formula All(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), domain, body);

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);
}
