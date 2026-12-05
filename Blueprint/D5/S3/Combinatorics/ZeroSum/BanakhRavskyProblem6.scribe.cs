using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.ZeroSum;

internal sealed class BanakhRavskyProblem6Document : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/ZeroSum/BanakhRavskyProblem6";
    private static LibraryNoteRef Source =>
        LibraryNoteRef.Create("D5/L/Algebra/banakhravsky2019zerosum");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A fifteen-element counterexample to Aryabhata's bound.",
        H("A fifteen-element counterexample to Aryabhata's bound"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("claim"), DeclarationHandle.Create(Module + ".claim"),
                H("Banakh and Ravsky's Problem 6"),
                StatementSource.FromAuthor(Disp(Claim())), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "Problem 6 asks whether the least size of a nonempty zero-sum subset is at most seven for every decomposable integer set of size fifteen.")))),
            Describe.Lean(
                DescribeId.Create("result"), DeclarationHandle.Create(Module + ".result"),
                H("Refutation of Problem 6"),
                StatementSource.FromAuthor(Disp(new Formula.Not(F.Id("claim")))), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "Take the integer construction at k = 8. All fifteen elements decompose inside the set."
                    + " The smallest nonempty zero-sum subset has eleven elements."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("banakh-ravsky-2019-problem-6"), ResolutionKind.Refuted)))));

    private static Formula Claim()
    {
        var d = F.Id("D");
        var z = Call("z", d);
        var card = new Formula.Norm(d);
        var prefix = Seq(Forall, Sp, Par(Seq(d, Colon, Call("Finset", Seq(Mathbb, Grp(F.Id("Z")))))),
            Comma, Sp, Call("Decomposable", d), Implies, Sp);
        return Seq(prefix, card, Eq, D(1, 5), Sp, Implies, Sp, z, Leq, Sp, D(7));
    }

    private static Formula Par(Formula f) => Seq(Open, f, Close);

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);
}
