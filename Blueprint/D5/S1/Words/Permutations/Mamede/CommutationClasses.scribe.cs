using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Words.Permutations.Mamede;

internal sealed class CommutationClassesDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S1/Words/Permutations/Mamede/CommutationClasses";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Words/mamede2026commutation");
    private static readonly Formula N = F.Id("n");
    private static readonly Formula Sigma = F.Id("sigma");
    private static readonly Formula Words = Call("ReducedWords", N, Sigma);
    private static readonly Formula Classes = Call("ClassQuotient", N, Sigma);
    private static readonly Formula Singletons = Call("SingletonClasses", N, Sigma);
    private static readonly Formula W = F.Id("w");
    private static readonly Formula V = F.Id("v");
    private static readonly Formula C = F.Id("c");
    private static readonly Formula P = F.Id("p");
    private static readonly Formula Q = F.Id("q");
    private static readonly Formula I = F.Id("i");
    private static readonly Formula J = F.Id("j");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The finite quotient by elementary commutations and its singleton classes.",
        H("Singleton commutation classes of reduced words"),
        Blocks(
            DescribeDefinition("ReducedWords", "mamede-reduced-word-fibre", "Reduced word fibre",
                AtPermutation(Equal(Words, Set(W, Call("List", F.Id("Nat")), Seq(
                    Call("reducedWord", N, W), Sp, Land, Sp,
                    Equal(Call("wordProduct", N, W), Sigma))))),
                "The fibre consists of shortest valid adjacent-swap words for sigma."),
            DescribeDefinition("commutationStep", "mamede-commutation-step", "Elementary commutation",
                AtPermutation(All("w", Words, All("v", Words, Seq(
                    Call("commutationStep", W, V), Sp, Iff, Sp, Neighbors())))),
                "The operation join concatenates p, the indicated two letters, and q. A move swaps those letters when their indices differ by more than one."),
            DescribeDefinition("ClassQuotient", "mamede-commutation-quotient", "Commutation quotient",
                AtPermutation(Equal(Classes, Call("Quot", Call("commutationStep", N, Sigma)))),
                "The quotient identifies two reduced words when an elementary sequence of commutations connects them."),
            DescribeDefinition("SingletonClasses", "mamede-singleton-class-type", "One-element classes",
                AtPermutation(Equal(Singletons, Set(C, Classes, Equal(Call("card", Set(
                    W, Words, Equal(Call("class", W), C))), D(1))))),
                "The cardinality condition counts actual reduced representatives of each quotient class."),
            Describe.Lean(
                DescribeId.Create("mamede-adjacent-position"),
                DeclarationHandle.Create(Module + ".adjacent_position"),
                H("Adjacent generator in position coordinates"),
                StatementSource.FromAuthor(AdjacentPosition()),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Both sides are permutations of Fin(n+1). The zero-based coordinate "
                    + "position(n,k) is Fin.ofNat(n+1,k−1), with natural-number subtraction and reduction "
                    + "modulo n+1. The identity holds for all natural n and k, including rank zero, "
                    + "zero and out-of-range generator indices. It identifies the two positions used by "
                    + "an adjacent generator in the commutation and extreme-run proofs."))),
                DescribeRole.Theorem),
            DescribeDefinition("finiteReducedWords", "mamede-finite-reduced-words", "Finite reduced word fibre",
                AtPermutation(Call("Finite", Words)),
                "Every representative in a nonempty reduced fibre has the same length and uses a finite alphabet."),
            DescribeDefinition("finiteSingletonClasses", "mamede-finite-singleton-classes", "Finite class fibre",
                AtPermutation(Call("Finite", Singletons)),
                "The class quotient is the image of the finite reduced word fibre."),
            DescribeDefinition("singletonClassEquiv", "mamede-singleton-class-equivalence",
                "Consecutive words and singleton classes",
                AtPermutation(Call("Equiv", Set(W, Call("List", F.Id("Nat")),
                    Call("singletonWord", N, Sigma, W)), Singletons)),
                "The map sends a word to its quotient class. Consecutive words have no first "
                + "commutation available. Any reduced word with a nonconsecutive neighboring pair "
                + "admits a commutation to a distinct representative."))));

    private static Formula Neighbors()
    {
        Formula body = Seq(Equal(Call("val", W), Call("join", P, I, J, Q)), Sp, Land, Sp,
            Equal(Call("val", V), Call("join", P, J, I, Q)), Sp, Land, Sp, Open,
            I, Sp, Plus, Sp, D(1), Sp, Lt, Sp, J, Sp, Lor, Sp,
            J, Sp, Plus, Sp, D(1), Sp, Lt, Sp, I, Close);
        foreach (var name in new[] { "j", "i" })
            body = new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name), F.Id("Nat"), body);
        foreach (var name in new[] { "q", "p" })
            body = new Formula.Bind(FormulaQuantifier.Exists, FormulaIdentifier.Create(name),
                Call("List", F.Id("Nat")), body);
        return body;
    }

    private static Formula AdjacentPosition()
    {
        var k = F.Id("k");
        return Disp(All("n", F.Id("Nat"), All("k", F.Id("Nat"),
            Equal(Call("adjacent", N, k), Call("swap", Call("position", N, k),
                Call("position", N, Seq(k, Sp, Plus, Sp, D(1))))))));
    }

    private static DocumentBlock DescribeDefinition(string name, string id, string title, Formula formula, string body) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + "." + name),
            H(title), StatementSource.FromAuthor(formula), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(body))), DescribeRole.Definition);

    private static Formula AtPermutation(Formula body) => Disp(All("n", F.Id("Nat"),
        All("sigma", Call("Perm", Call("Fin", Seq(N, Sp, Plus, Sp, D(1)))), body)));

    private static Formula Set(Formula name, Formula type, Formula predicate) =>
        Seq(OpenBrace, name, Colon, Sp, type, Sp, Mid, Sp, predicate, CloseBrace);

    private static Formula Equal(Formula left, Formula right) => Seq(left, Sp, Eq, Sp, right);

    private static Formula All(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), domain, body);

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);
}
