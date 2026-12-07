using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.IntegralCirculant;

internal sealed class SoSeventyFiveDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/IntegralCirculant/SoSeventyFive.";
    private static readonly LibraryNoteRef So = LibraryNoteRef.Create("D5/L/Fourier/so2006integralcirculant");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For prime t ≥ 7, the adjacency spectrum at order 75t determines the proper-divisor set.",
        H("Ordinary adjacency spectra at order 75t"), Blocks(
            Describe.Lean(DescribeId.Create("spectruminjective-75-mul-prime"), DeclarationHandle.Create(Prefix + "spectrumInjective_75_mul_prime"),
                H("Spectral injectivity at 75t"), StatementSource.FromAuthor(Disp(Statement())), AssessedProvenance.FromRepo(So),
                Blocks(Paragraph(Text("Here adjacency(n,D) has entries 1 exactly where the gcd of the cyclic vertex difference with n lies in D. Its real characteristic-polynomial roots are a multiset, with every root counted at its algebraic multiplicity. Both divisor sets are arbitrary finite subsets of the proper positive divisors, including the empty set. For t > 76, the base slice spectra are recovered from the top layer. The other 18 primes are covered by kernel-checked moment certificates on all 2048 masks at each order."))), DescribeRole.Theorem)), []));

    private static Formula Statement()
    {
        var t = F.Id("t");
        var d = F.Id("D");
        var e = F.Id("E");
        var naturals = Seq(Mathbb, Grp(F.Id("N")));
        var divsets = Call("Finset", naturals);
        var order = Seq(F.D(7, 5), Sp, Cdot, Sp, t);
        var rootEquality = Eq(Roots(order, d), Roots(order, e));
        var hypotheses = Imp(SubsetOf(d, Call("ProperDivisors", order)),
            Imp(SubsetOf(e, Call("ProperDivisors", order)), Imp(rootEquality, Eq(d, e))));
        return All(t, naturals, Imp(Call("Prime", t), Imp(Seq(F.D(7), Sp, Leq, Sp, t),
            All(d, divsets, All(e, divsets, hypotheses)))));
    }

    private static Formula Roots(Formula order, Formula divisorSet) =>
        Call("roots", Call("charpoly", Call("adjacency", order, divisorSet)));

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);

    private static Formula All(Formula variable, Formula type, Formula body) =>
        Seq(Forall, Sp, variable, Sp, Colon, Sp, type, Comma, Sp, body);

    private static Formula Eq(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.Equal, b);

    private static Formula SubsetOf(Formula a, Formula b) => Seq(a, Sp, Subseteq, Sp, b);

    private static Formula Imp(Formula a, Formula b) =>
        new Formula.Logic(Seq(Open, a, Close), FormulaLogicOperator.Implies, Seq(Open, b, Close));

}
