using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Games;

internal sealed class SubtractionGameConjectureSixteenDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Games/SubtractionGameConjectureSixteen";
    private static LibraryNoteRef Source =>
        LibraryNoteRef.Create("D5/L/bhagatkulkarnilarssonmurali2026tiebreaking");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Either spacing condition in Conjecture 16 gives score agreement at every heap.",
        H("Zero-sum scores and antagonistic play with three moves"),
        Blocks(Describe.Lean(DescribeId.Create("conjecture16"),
            DeclarationHandle.Create(Module + ".conjecture16"), H("Agreement at every heap"),
            StatementSource.FromAuthor(Disp(Statement())), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(
                "The zero-sum recurrence maximizes the move minus the continuation score. "
                + "The antagonistic recurrence maximizes the mover's payoff, then minimizes "
                + "the opponent's payoff among ties. A legal move realizing both extrema "
                + "gives scoreAt as the integer difference of firstAt and secondAt by induction. "
                + "For a legal move of size s, the payoff candidate is s plus the opponent's "
                + "payoff at the smaller heap, paired with the mover's payoff there. "
                + "The payoff table selects an optimal legal candidate, using zero only at terminal heaps.")),
                Paragraph(Text(
                    "The proof follows AlyciaBHZ's block induction and two-move comparison. "
                    + "The narrower moves and the largest move determine the two alternating phases. "
                    + "In the intermediate spacing range, add the difference between the largest "
                    + "and middle move repeatedly until the remainder reaches the middle-move cutoff. "
                    + "The first crossing determines the profile used in the induction."))),
            DescribeRole.Theorem,
            new OpenProblemResolutionClaim(
                ProblemSlugRef.Create("bhagat-kulkarni-larsson-murali-conjecture-16"),
                ResolutionKind.Proved)))));

    private static Formula Statement()
    {
        var a = F.Id("a");
        var b = F.Id("b");
        var c = F.Id("c");
        var heap = F.Id("h");
        var moves = Seq(OpenBracket, a, Comma, Sp, b, Comma, Sp, c, CloseBracket);
        var spacing = Seq(Open, new Formula.Logic(Seq(b, Sp, Le, Sp, D(2), Sp, Times, Sp, a),
            FormulaLogicOperator.Or, Seq(b, Plus, a, Sp, Le, Sp, c)), Close);
        var equality = Seq(Call("scoreAt", moves, heap), Eq, Integer(Call("firstAt", moves, heap)),
            Minus, Integer(Call("secondAt", moves, heap)));
        var hypotheses = Seq(D(0), Lt, a, Implies, Sp, a, Lt, b, Implies, Sp,
            b, Lt, c, Implies, Sp, spacing, Implies, Sp, equality);
        return Seq(Forall, Sp, a, Comma, b, Comma, c, Comma, heap, Colon, Sp,
            Mathbb, Grp(F.Id("N")), Comma, Sp, hypotheses);
    }

    private static Formula Integer(Formula payoff) =>
        Seq(Open, payoff, Sp, Colon, Sp, Mathbb, Grp(F.Id("Z")), Close);

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);
}
