using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Games.HetyeiFlatBernoulli;

internal sealed class GameDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Games/HetyeiFlatBernoulli/Game";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/PermutationPatterns/hetyei2010stronglybernoulli");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The flat Bernoulli game and its losing-position counts.",
        H("The flat Bernoulli truncation game"),
        Blocks(
            Node("Word", "Positions",
                "At rank n a position is a word of length n. At zero-based index i the stored digit lies "
                + "between zero and i. Adding one to both the index and the digit gives the index and "
                + "label in Hetyei, arXiv:0912.0573v1, §6. That section credits his earlier paper "
                + "for the flat game and its generating function."),
            Node("Legal", "Legal cuts",
                "A cut leaves a prefix of length k with 0 < k < n. The first deleted digit, at index k, "
                + "is strictly smaller than each subsequent digit. The rank-zero and rank-one words "
                + "are terminal. The cut that deletes only the last letter is always legal at rank at least two."),
            Node("Losing", "Normal play",
                "A word is losing if every legal cut reaches a position that is winning. Recursion on the "
                + "remaining rank accounts for all successive cuts and makes terminal positions losing."),
            Node("kappa", "Counting kernel positions",
                "The count κ at rank n is the cardinality of the words whose normal-play outcome is losing."),
            Node("kappa_recurrence", "Partition by the winning cut",
                "A winning word has a unique cut to a losing word. If two cuts worked, the shorter "
                + "would still be legal from the longer prefix and would contradict its losing status. "
                + "For each fixed losing prefix of length k, the legal extensions at rank N are "
                + "counted by (N−k−1)! times the binomial coefficient choosing N−k of N. "
                + "Summing these counts for 1 ≤ k < N and adding the losing words gives N!.",
                DescribeRole.Theorem))));

    private static DocumentBlock Node(string name, string title, string prose,
        DescribeRole role = DescribeRole.Definition) =>
        Describe.Lean(DescribeId.Create("hetyei-flat-bernoulli-" + name.ToLowerInvariant().Replace('_', '-')),
            DeclarationHandle.Create(Module + "." + name), H(title),
            role == DescribeRole.Theorem
                ? StatementSource.FromAuthor(F.Disp(Recurrence()))
                : StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text(prose))), role);

    private static Formula Recurrence()
    {
        var n = F.Id("n");
        var j = F.Id("j");
        var one = F.D(1);
        var rank = Add(n, one);
        var prefix = Add(j, one);
        var factorial = F.Seq(F.Open, Subtract(n, prefix), F.Close, F.Bang);
        var binomial = Call("choose", rank, Subtract(n, j));
        var index = F.Seq(j, F.InMacro, F.Sp, Call("Fin", n));
        var sum = F.Seq(new Formula.Subscript(F.Sum, index), F.Thin,
            F.Seq(F.Kappa, F.Open, prefix, F.Close), F.Thin, factorial, F.Thin, binomial);
        return F.Seq(F.Forall, F.Sp, n, F.InMacro, F.Mathbb, F.Grp(F.Id("N")), F.Comma, F.Sp,
            F.Open, rank, F.Close, F.Bang, F.Eq,
            F.Kappa, F.Open, rank, F.Close, F.Plus, sum);
    }
}
