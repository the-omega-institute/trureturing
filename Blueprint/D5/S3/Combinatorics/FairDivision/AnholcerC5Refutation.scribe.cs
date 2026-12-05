using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.FairDivision;

internal sealed class AnholcerC5RefutationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/FairDivision/AnholcerC5Refutation.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/PermutationPatterns/anholcer2026fairdrafts");
    private static readonly LibraryNoteRef Companion =
        LibraryNoteRef.Create("D5/L/PermutationPatterns/anholcer2026pickingorders");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Every fixed thirteen-turn word on the five-cycle fails EFX for some positive Borda profile.",
        H("Anholcer et al., Problem 7.4, second question"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("anholcer-cfive-claim"),
                DeclarationHandle.Create(Prefix + "claim"),
                H("A universal thirteen-turn word on the five-cycle"),
                StatementSource.FromAuthor(Disp(PositiveClaim())),
                AssessedProvenance.FromLiterature(Source),
                Blocks(Paragraph(Text(
                    "Problem 7.4 (Menus), printed page 14, asks “Is 13 ∈ σ(C₅)?” as its second question. "
                    + "A word assigns an agent to each of the thirteen turns and is fixed before the profile. "
                    + "A profile gives each of the five agents a permutation of the thirteen goods, "
                    + "with score 13 minus the zero-based rank. All agents may choose their rankings independently. "
                    + "The permutation q lists the goods in picking order. Sincere means that each picked good "
                    + "outranks all goods at later turns for the agent picking it. The sincere run is unique. "
                    + "C₅ is the cycle on labels zero through four, including the closing edge. EFX requires, "
                    + "in both directions along every edge and for each good in the target bundle, that the "
                    + "observer's own bundle have at least the additive score of the target bundle after deleting that good. "
                    + "An empty target has no deletion."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("anholcer-cfive-result"),
                DeclarationHandle.Create(Prefix + "result"),
                H("No universal thirteen-turn word on the five-cycle"),
                StatementSource.FromAuthor(Disp(new Formula.Not(Parenthesized(PositiveClaim())))),
                AssessedProvenance.FromRepo(Source, Companion),
                Blocks(Paragraph(Text(
                    "This is the negative answer to the second question of Problem 7.4. "
                    + "Use the companion paper's top-block rankings to force any proposed universal word "
                    + "to give two agents two picks each and three agents three picks each. On an edge between "
                    + "two three-pick agents, both must take their second turn by turn eight. "
                    + "Each two-pick neighbor of such an endpoint must also finish by turn eight. "
                    + "When the two two-pick agents are adjacent, all five agents would need two turns in those eight positions. "
                    + "When those agents are separated, four agents fill the first eight turns. The remaining agent has "
                    + "three late picks totaling at most 12 under a ranking that gives a retained good of a neighboring agent "
                    + "score 13. This violates EFX. The published five-rotation menu allows a choice of word after the profile "
                    + "and supplies the upper bound of five on menu size."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("anholcer-2026-problem-7-4-c5-universality"),
                    ResolutionKind.Proved)))));

    private static Formula PositiveClaim()
    {
        var w = F.Id("w");
        var p = F.Id("p");
        var q = F.Id("q");
        var five = Call("Fin", D(5));
        var thirteen = Call("Fin", D(1, 3));
        var rankings = Call("Perm", thirteen);
        return Bind(FormulaQuantifier.Exists, "w", Arrow(thirteen, five),
            Bind(FormulaQuantifier.ForAll, "p", Arrow(five, rankings),
                Bind(FormulaQuantifier.Exists, "q", rankings,
                    new Formula.Logic(Call("Sincere", w, p, q), FormulaLogicOperator.And,
                        Call("EFX", new Formula.Subscript(F.Id("C"), D(5)), w, p, q)))));
    }

    private static Formula Bind(FormulaQuantifier quantifier, string name, Formula domain, Formula body) =>
        new Formula.Bind(quantifier, FormulaIdentifier.Create(name), domain, body);

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);

    private static Formula Parenthesized(Formula body) => Seq(Open, body, Close);

    private static Formula Arrow(Formula domain, Formula codomain) =>
        Seq(domain, Sp, To, Sp, codomain);
}
