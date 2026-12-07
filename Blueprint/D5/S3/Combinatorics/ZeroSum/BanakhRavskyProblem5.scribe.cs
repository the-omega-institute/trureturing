using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.ZeroSum;

internal sealed class BanakhRavskyProblem5Document : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/ZeroSum/BanakhRavskyProblem5";
    private static LibraryNoteRef Source =>
        LibraryNoteRef.Create("D5/L/Algebra/banakhravsky2019zerosum");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A ten-element counterexample to the half-cardinality bound.",
        H("A ten-element counterexample to the half-cardinality bound"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("claim"), DeclarationHandle.Create(Module + ".claim"),
                H("Banakh and Ravsky's Problem 5"),
                StatementSource.FromAuthor(Disp(Claim())), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "Problem 5 asks for a universal half-cardinality bound over finite decomposable real sets. The singleton containing zero already violates the literal bound. The construction below gives a zero-free counterexample.")))),
            Describe.Lean(
                DescribeId.Create("result"), DeclarationHandle.Create(Module + ".result"),
                H("Refutation of Problem 5"),
                StatementSource.FromAuthor(Disp(new Formula.Not(F.Id("claim")))), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "Take the real image of the integer construction at k = 3. Its ten distinct elements"
                    + " form a decomposable set. The least size of a nonempty zero-sum subset is six,"
                    + " which exceeds half the cardinality of the set."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("banakh-ravsky-2019-problem-5"), ResolutionKind.Refuted)))));

    private static Formula Claim()
    {
        var d = F.Id("D");
        var z = Call("z", d);
        var card = new Formula.Norm(d);
        var prefix = Seq(Forall, Sp, Par(Seq(d, Colon, Call("Finset", Reals))),
            Comma, Sp, Call("Decomposable", d), Implies, Sp);
        return Seq(prefix, z, Leq, Sp, new Formula.Fraction(card, D(2)));
    }

    private static Formula Reals => Seq(Mathbb, Grp(F.Id("R")));

    private static Formula Par(Formula f) => Seq(Open, f, Close);

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);
}
