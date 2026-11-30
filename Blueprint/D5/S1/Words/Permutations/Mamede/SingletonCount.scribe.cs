using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Words.Permutations.Mamede;

internal sealed class SingletonCountDocument : IScribeDocumentDefinition
{
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Words/mamede2026commutation");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The possible numbers of singleton commutation classes are zero, one, two, and four.",
        H("Mamede–Santos–Soares Conjecture 5.1"),
        Blocks(Describe.Lean(
            DescribeId.Create("mamede-singleton-commutation-class-count"),
            DeclarationHandle.Create(
                "D5/S1/Words/Permutations/Mamede/SingletonCount.singleton_commutation_class_count"),
            H("Singleton commutation class count"),
            StatementSource.FromAuthor(Statement()),
            AssessedProvenance.FromRepo(Source),
            Blocks(
                Paragraph(Text("For positive n and every permutation sigma of Fin(n+1), Classes(n,sigma) "
                    + "is the finite subtype of commutation classes with exactly one reduced representative. "
                    + "Its cardinality belongs to {0,1,2,4}.")),
                Paragraph(Text("Reversal sends a singleton word for sigma to one for its inverse. The "
                    + "smallest and largest strands force oriented runs. For exchanged extreme positions "
                    + "every word occupies one of four endpoint slots, each of which has at most one word. "
                    + "Three occupied slots force opposite starters on one side and hence an involution. "
                    + "Reversal on three words fixes a palindrome, which represents the outer transposition. "
                    + "In that fibre every word starts at an extreme, so there are at most two.")),
                Paragraph(Text("In the remaining orientation, an endpoint run of one letter forces "
                    + "uniqueness. Interior runs yield the source excursion. If j<i, the independent outer "
                    + "words are uniquely determined. If i≤j, the excursion is nonoscillating and deletion "
                    + "equates the whole fibre with a strictly shorter one. Induction on representative "
                    + "length transfers both the upper bound and the exclusion of three."))),
            DescribeRole.Theorem))));

    private static Formula Statement()
    {
        var n = F.Id("n");
        var sigma = F.Id("sigma");
        var size = Seq(n, Sp, Plus, Sp, D(1));
        var perm = Call("Perm", Call("Fin", size));
        var values = Seq(OpenBrace, D(0), Comma, Sp, D(1), Comma, Sp, D(2),
            Comma, Sp, D(4), CloseBrace);
        return Disp(All("n", F.Id("Nat"), All("sigma", perm,
            Seq(D(1), Sp, Le, Sp, n, Sp, Implies, Sp,
                Call("card", Call("Classes", n, sigma)), Sp, InMacro, Sp, values))));
    }

    private static Formula All(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), domain, body);

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);
}
