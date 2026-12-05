using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.ZeroSum;

internal sealed class BanakhRavskyProblem9Document : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/ZeroSum/BanakhRavskyProblem9";
    private static LibraryNoteRef Source =>
        LibraryNoteRef.Create("D5/L/Algebra/banakhravsky2019zerosum");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A real midpoint example outside the proposed classification.",
        H("A real midpoint example outside the proposed classification"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("paper-set"), DeclarationHandle.Create(Module + ".paperSet"),
                H("The set in Example 3"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "Use the real images of the powers of two with exponents from zero through n minus one "
                    + "and their translates by one minus two to the power n.")))),
            Describe.Lean(
                DescribeId.Create("dilate"), DeclarationHandle.Create(Module + ".dilate"),
                H("Real dilation"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "Multiply each element by r and take the finite image.")))),
            Describe.Lean(
                DescribeId.Create("claim"), DeclarationHandle.Create(Module + ".claim"),
                H("Banakh and Ravsky's Problem 9"),
                StatementSource.FromAuthor(Disp(Claim())), AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "Problem 9 asks for a real dilation of the set in Example 3 whenever the least nonempty zero-sum size is n, the cardinality is 2n and n is at least two.")))),
            Describe.Lean(
                DescribeId.Create("result"), DeclarationHandle.Create(Module + ".result"),
                H("Refutation of Problem 9"),
                StatementSource.FromAuthor(Disp(new Formula.Not(F.Id("claim")))), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "The real image of the construction at k = 1 has eight elements and least nonempty"
                    + " zero-sum size four. Its five positive and three negative elements rule out"
                    + " every nonzero scale of the comparison set, which has four elements of each sign."
                    + " The scale zero gives the singleton containing zero."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("banakh-ravsky-2019-problem-9"), ResolutionKind.Refuted)))));

    private static Formula Claim()
    {
        var d = F.Id("D");
        var z = Call("z", d);
        var card = new Formula.Norm(d);
        var n = F.Id("n");
        var r = F.Id("r");
        return Seq(Forall, Sp, Par(Seq(d, Colon, Call("Finset", Reals))), Sp,
            Par(Seq(n, Colon, Mathbb, Grp(F.Id("N")))), Comma, Sp,
            Call("Decomposable", d), Implies, Sp, D(2), Leq, Sp, n, Implies, Sp,
            z, Eq, n, Implies, Sp, n, Eq, new Formula.Fraction(card, D(2)), Implies, Sp,
            Exists, Sp, Par(Seq(r, Colon, Reals)), Comma, Sp, d, Eq,
            Call("dilate", Call("paperSet", n), r));
    }

    private static Formula Reals => Seq(Mathbb, Grp(F.Id("R")));

    private static Formula Par(Formula f) => Seq(Open, f, Close);

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);
}
