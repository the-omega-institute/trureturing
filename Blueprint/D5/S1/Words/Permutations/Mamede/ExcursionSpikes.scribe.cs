using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Words.Permutations.Mamede;

internal sealed class ExcursionSpikesDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An interior three-run excursion forces nonoscillation.",
        H("Segment lengths of an interior excursion"),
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
            H("An interior excursion is nonoscillating"),
            StatementSource.FromAuthor(Statement()),
            AssessedProvenance.FromRepo(
                LibraryNoteRef.Create("D5/L/Words/mamede2026commutation")),
            Blocks(Paragraph(Text("The source shape records a descent from j to m, an ascent "
                + "from m to M, and a descent from M to i, with support bounds on the outer words. "
                + "When both i and j are interior to the support interval, j, m, M, and i are "
                + "four successive spikes, including word endpoints where applicable. "
                + "The corresponding lengths j−m, M−m, and M−i have "
                + "a strict middle maximum. Lengths(w) is the list of segment lengths between "
                + "successive spikes, and Increasing denotes weak increase."))),
            DescribeRole.Theorem))));

    private static Formula ConsecutiveChain()
    {
        var w = F.Id("w");
        var x = F.Id("x");
        var y = F.Id("y");
        var relation = Seq(Operatorname, Grp(F.Id("fun")), Sp,
            Parenthesized(Seq(x, Colon, Sp, F.Id("Nat"))), Sp,
            Parenthesized(Seq(y, Colon, Sp, F.Id("Nat"))), Sp, Mapsto, Sp,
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
        Formula result = Seq(m, Sp, Lt, Sp, i, Sp, Land, Sp, i, Sp, Lt, Sp, max,
            Sp, Land, Sp, m, Sp, Lt, Sp, j, Sp, Land, Sp, j, Sp, Lt, Sp, max,
            Sp, Land, Sp, Call("sourceShape", m, max, i, j, w, p, q),
            Sp, Land, Sp, Call("consecutive", w), Sp, Implies, Sp,
            Neg, Sp, Open, Call("Increasing", lengths), Sp, Lor, Sp,
            Call("Increasing", Call("reverse", lengths)), Close);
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
