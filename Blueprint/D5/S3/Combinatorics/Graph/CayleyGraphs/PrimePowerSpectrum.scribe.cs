using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.CayleyGraphs;

internal sealed class PrimePowerSpectrumDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/CayleyGraphs/PrimePowerSpectrum.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/CayleyGrowth/meaghermonterdenguyen2026sedentary");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Ordered tuples in a finite integral normal Cayley graph determine prime-power spectral divisibility and, with the determinant, exact common finite valuation.",
        H("Prime-power divisibility in integral normal Cayley graphs"),
        Blocks(
            Theorem("cayley-prime-power-divisibility", "Prime-power divisibility of the adjacency spectrum",
                "complex_cayley_iff", Criterion(false), Blocks(
                    Paragraph(Text("Let G be a finite group and S an inverse-closed, conjugation-invariant subset omitting the identity. "
                        + "The matrix is the adjacency matrix of Mathlib's multiplicative Cayley graph. IntegralSpectrum requires each complex eigenvalue to be the cast of an integer. "
                        + "SpectrumDivisible requires that integer to be a multiple of the given prime power. "
                        + "The count at g is the number of ordered tuples of elements of S whose product in list order is g.")),
                    Paragraph(Text("For a prime p and a positive integer exponent r, let v be the p-adic valuation of the group order and m = v + 1. "
                        + "The trace of the m-th adjacency power composed with translation by the inverse of the endpoint is the group order times the tuple count. "
                        + "When the eigenvalues are divisible by the prime power, the twisted trace is divisible by its m-th power. "
                        + "This follows by scaling the adjacency matrix and using the integrality of the twisted trace for a commuting finite-order translation. "
                        + "Removing the valuation of the group order leaves the divisibility exponent rm minus v.")),
                    Paragraph(Text("Conversely, divisibility of every endpoint count gives the same divisibility of every entry of the adjacency power by translation invariance. "
                        + "The divided matrix has integer entries, so each eigenvalue of the divided matrix is an algebraic integer. "
                        + "For an integer adjacency eigenvalue the corresponding divided eigenvalue is rational, hence an integer. "
                        + "Since m = v + 1, the resulting divisibility of the m-th power forces divisibility of the eigenvalue by the original prime power.")))),
            Theorem("cayley-exact-common-valuation", "Exact common finite valuation",
                "complex_cayley_equal_valuation_iff", Criterion(true), Blocks(
                    Paragraph(Text("Under the same hypotheses, FiniteEqualValuation requires every complex eigenvalue to be the cast of a nonzero integer whose p-adic valuation equals r. "
                        + "This is equivalent to all the tuple congruences together with nonvanishing of the integer adjacency determinant and valuation r times the group order.")),
                    Paragraph(Text("The determinant is the product of the integer characteristic roots with multiplicities. "
                        + "The tuple congruences bound each root valuation below by r, and the nonzero determinant rules out zero roots. "
                        + "The valuation of the determinant equals the sum of the root valuations, so equality with r times the number of vertices forces equality at each root.")))))));

    private static DocumentBlock Theorem(string id, string title, string declaration, Formula statement,
        BlockSequence body) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(Source), body,
            DescribeRole.Theorem);

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);

    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);

    private static Formula Instance(Formula type) => Seq(OpenBracket, type, CloseBracket, Sp);

    private static Formula Parenthesized(Formula formula) => Seq(Open, formula, Close);

    private static Formula Criterion(bool exactValuation)
    {
        var group = F.Id("G");
        var generators = F.Id("S");
        var endpoint = F.Id("g");
        var generator = F.Id("s");
        var prime = F.Id("p");
        var exponent = F.Id("r");
        var naturals = Seq(Mathbb, Grp(F.Id("N")));
        var order = Call("FintypeCard", group);
        var valuation = Call("padicValNat", prime, order);
        var length = Seq(valuation, Sp, Plus, Sp, D(1));
        var power = Seq(prime, Caret,
            Grp(exponent, Sp, Times, Sp, Parenthesized(length), Sp, Minus, Sp, valuation));
        var tuples = All("g", group, new Formula.Relation(power, FormulaRelationOperator.Divides,
            Call("tupleCount", generators, length, endpoint)));
        var graph = Call("mulCayley", generators);
        var complexMatrix = Call("adjMatrix", graph, Seq(Mathbb, Grp(F.Id("C"))));
        var integerDet = Call("det", Call("adjMatrix", graph, Seq(Mathbb, Grp(F.Id("Z")))));
        var noIdentity = new Formula.Not(Seq(D(1), Sp, InMacro, Sp, generators));
        var inverseClosed = All("s", group, Seq(generator, Sp, InMacro, Sp, generators,
            Sp, Rightarrow, Sp, Call("inv", generator), Sp, InMacro, Sp, generators));
        var normal = All("g", group, All("s", group, Seq(generator, Sp, InMacro, Sp, generators,
            Sp, Rightarrow, Sp, endpoint, Sp, Times, Sp, generator, Sp, Times, Sp,
            Call("inv", endpoint), Sp, InMacro, Sp, generators)));
        Formula right = exactValuation
            ? Seq(Parenthesized(tuples), Sp, Land, Sp, integerDet, Sp, Neq, Sp, D(0), Sp, Land, Sp,
                Call("padicValInt", prime, integerDet), Sp, Eq, Sp, exponent, Sp, Times, Sp, order)
            : tuples;
        var left = Call(exactValuation ? "FiniteEqualValuation" : "SpectrumDivisible",
            complexMatrix, prime, exponent);
        var conclusion = new Formula.Logic(left, FormulaLogicOperator.Iff, Parenthesized(right));
        var arithmetic = All("p", naturals, All("r", naturals,
            Seq(Instance(Call("Fact", Call("Prime", prime))), D(1), Sp, Leq, Sp, exponent, Sp,
                Rightarrow, Sp, Call("IntegralSpectrum", complexMatrix), Sp, Rightarrow, Sp,
                Parenthesized(conclusion))));
        return All("G", F.Id("Type"), Seq(Instance(Call("Group", group)), Instance(Call("Fintype", group)),
            Instance(Call("DecidableEq", group)),
            All("S", Call("Set", group), Seq(
                Instance(Call("DecidablePred", Seq(Lambda, Sp, F.Id("x"), Mapsto, Sp,
                    F.Id("x"), Sp, InMacro, Sp, generators))),
                noIdentity, Sp, Rightarrow, Sp, Parenthesized(inverseClosed), Sp, Rightarrow, Sp,
                Parenthesized(normal), Sp, Rightarrow, Sp, arithmetic))));
    }
}
