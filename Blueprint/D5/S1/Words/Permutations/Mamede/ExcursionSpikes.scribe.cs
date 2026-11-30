using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Words.Permutations.Mamede;

internal sealed class ExcursionSpikesDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An interior three-run excursion forces nonoscillation.",
        H("Segment lengths of an interior excursion"),
        Blocks(Describe.Lean(
            DescribeId.Create("mamede-interior-excursion-nonoscillation"),
            DeclarationHandle.Create(
                "D5/S1/Words/Permutations/Mamede/ExcursionSpikes.shaped_word_nonoscillating"),
            H("An interior excursion is nonoscillating"),
            StatementSource.FromAuthor(Statement()),
            AssessedProvenance.FromRepo(
                LibraryNoteRef.Create("D5/L/Words/mamede2026commutation")),
            Blocks(Paragraph(Text("The source shape records a descent from j to m, an ascent "
                + "from m to M, and a descent from M to i, with support bounds on the outer words. "
                + "When both i and j are interior, the four turning letters occur consecutively "
                + "among the spikes. The corresponding lengths j−m, M−m, and M−i have "
                + "a strict middle maximum, obstructing both monotonicity directions."))),
            DescribeRole.Theorem))));

    private static Formula Statement()
    {
        var m = Id("m");
        var max = Id("M");
        var i = Id("i");
        var j = Id("j");
        var w = Id("w");
        var p = Id("p");
        var q = Id("q");
        Formula result = Seq(m, Sp, Lt, Sp, i, Sp, Land, Sp, i, Sp, Lt, Sp, max,
            Sp, Land, Sp, m, Sp, Lt, Sp, j, Sp, Land, Sp, j, Sp, Lt, Sp, max,
            Sp, Land, Sp, Call("sourceShape", m, max, i, j, w, p, q),
            Sp, Land, Sp, Call("consecutive", w), Sp, Implies, Sp,
            Neg, Sp, Call("oscillation", w));
        foreach (var name in new[] { "q", "p", "w" })
            result = All(name, Call("List", Id("Nat")), result);
        foreach (var name in new[] { "j", "i", "M", "m" })
            result = All(name, Id("Nat"), result);
        return Disp(result);
    }

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(Id(name))), [.. args]);
}
