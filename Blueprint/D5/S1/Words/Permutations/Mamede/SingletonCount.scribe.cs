using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Words.Permutations.Mamede;

internal sealed class SingletonCountDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Words/mamede2026commutation");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Each singleton commutation-class count belongs to {0,1,2,4}.",
        H("Mamede–Santos–Soares Conjecture 5.1"),
        Blocks(Describe.Lean(
            DescribeId.Create("mamede-singleton-commutation-class-count"),
            DeclarationHandle.Create(
                "D5/S1/Words/Permutations/Mamede/SingletonCount.singleton_commutation_class_count"),
            H("Singleton commutation class count"),
            StatementSource.FromAuthor(Statement()),
            AssessedProvenance.FromRepo(Source),
            Blocks(
                Paragraph(Text("For every natural n and every permutation sigma of Fin(n+1), Classes(n,sigma) "
                    + "is the finite subtype of commutation classes with exactly one reduced representative. "
                    + "Its cardinality belongs to {0,1,2,4}. This includes the paper's positive-rank "
                    + "conjecture and rank zero. The empty reduced word represents the identity and "
                    + "forms one singleton class under the definitions. At rank one, both permutations "
                    + "have one singleton class by these definitions, whereas v1 Table 1 lists one "
                    + "permutation with zero and one with one. Both counts belong to the conjectured set.")),
                Paragraph(Text("Reversal sends a singleton word for sigma to one for its inverse. The "
                    + "smallest and largest strands force oriented runs. For exchanged extreme positions "
                    + "every word has at least one eligible endpoint slot, each with at most one word. "
                    + "Choosing an eligible slot for each word gives an injection into the four slots. "
                    + "Exactly three words force two opposing extremes at the same end. If the pair "
                    + "is at the final end, reverse both words for the inverse permutation and apply the "
                    + "same starting-extreme argument. Either case forces the permutation to be an involution. "
                    + "Reversal on three words then fixes a palindrome, which represents the outer transposition. "
                    + "In that fibre every word starts at an extreme, so there are at most two.")),
                Paragraph(Text("In the remaining orientation, an endpoint run of one letter forces "
                    + "uniqueness. Interior runs yield the source excursion. If j<i, the independent outer "
                    + "words are uniquely determined. If i≤j, the excursion is nonoscillating and deletion "
                    + "equates the whole fibre with a strictly shorter one. Induction on representative "
                    + "length transfers both the upper bound and the exclusion of three."))),
            DescribeRole.Theorem,
            openProblemResolutionClaim: new OpenProblemResolutionClaim(
                ProblemSlugRef.Create("mamede-santos-soares-2026-conjecture-five-one"),
                ResolutionKind.Proved)))));

    private static Formula Statement()
    {
        var n = F.Id("n");
        var sigma = F.Id("sigma");
        var size = Seq(n, Sp, Plus, Sp, D(1));
        var perm = Call("Perm", Call("Fin", size));
        var values = Seq(OpenBrace, D(0), Comma, Sp, D(1), Comma, Sp, D(2),
            Comma, Sp, D(4), CloseBrace);
        return Disp(All("n", F.Id("Nat"), All("sigma", perm,
            Seq(Call("card", Call("Classes", n, sigma)), Sp, InMacro, Sp, values))));
    }

    private static Formula All(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), domain, body);

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);
}
