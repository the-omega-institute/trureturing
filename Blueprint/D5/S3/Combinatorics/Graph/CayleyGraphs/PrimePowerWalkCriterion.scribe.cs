using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.CayleyGraphs;

internal sealed class PrimePowerWalkCriterionDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/CayleyGraphs/PrimePowerWalkCriterion.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/CayleyGrowth/meaghermonterdenguyen2026sedentary");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Ordered generator tuples detect prime-power divisibility in every finite integral Cayley graph.",
        H("A prime-power walk criterion for integral Cayley graphs"),
        Blocks(Describe.Lean(
            DescribeId.Create("cayley-prime-power-walk-criterion"),
            DeclarationHandle.Create(Owner + "complex_cayley_prime_power_iff"),
            H("Prime-power divisibility from ordered tuple counts"),
            StatementSource.FromAuthor(Disp(Criterion())), AssessedProvenance.FromRepo(Source),
            Blocks(
                Paragraph(Text("Let G be a finite group and S an inverse-closed subset omitting the "
                    + "identity. The Cayley graph has an edge from x to y exactly when the left "
                    + "difference of x and y lies in S. The count at g is the number of ordered "
                    + "tuples of elements of S whose product in list order is g. IntegralSpectrum "
                    + "requires each complex adjacency eigenvalue to be the cast of an integer. "
                    + "SpectrumDivisible requires that integer to be a multiple of the given prime power.")),
                Paragraph(Text("For group order n, prime p and positive exponent r, set "
                    + "m = r(n − 1) + 1 and k = r(m − n + 1). Every entry of the m-th adjacency "
                    + "power is the tuple count at the left difference of its two vertices. "
                    + "For the induction step write the first intermediate vertex as x times "
                    + "the first generator. Summing over its allowed values gives the same "
                    + "recurrence as splitting the first generator off a tuple. At length zero "
                    + "the empty tuple has product the identity.")),
                Paragraph(Text("The integer-matrix criterion identifies divisibility by p to the r "
                    + "across the integral spectrum with entrywise divisibility by p to the k. "
                    + "Every tuple count occurs in the identity row, which determines the "
                    + "remaining entries through the same left differences. For n = 1 the test "
                    + "uses length 1 and exponent r. For r = 1 it uses length n and exponent 1.")),
                Paragraph(Text("For conjugation-invariant S, the normal-case trace criterion "
                    + "uses length one plus the p-adic valuation of the group order. "
                    + "The arbitrary-set criterion concerns divisibility, which also allows zero "
                    + "eigenvalues. The determinant supplies separate information for "
                    + "checking exact common finite valuation."))),
            DescribeRole.Theorem))));

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);

    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);

    private static Formula Instance(Formula type) => Seq(OpenBracket, type, CloseBracket, Sp);

    private static Formula Round(Formula value) => Seq(Open, value, Close);

    private static Formula Criterion()
    {
        var group = F.Id("G");
        var generators = F.Id("S");
        var s = F.Id("s");
        var g = F.Id("g");
        var p = F.Id("p");
        var r = F.Id("r");
        var x = F.Id("x");
        var naturals = Seq(Mathbb, Grp(F.Id("N")));
        var n = Call("FintypeCard", group);
        var m = Seq(r, Sp, Times, Sp, Round(Seq(n, Sp, Minus, Sp, D(1))), Sp, Plus, Sp, D(1));
        var k = Seq(r, Sp, Times, Sp,
            Round(Seq(Round(m), Sp, Minus, Sp, n, Sp, Plus, Sp, D(1))));
        var adj = Call("adjMatrix", Call("mulCayley", generators), Seq(Mathbb, Grp(F.Id("C"))));
        var noIdentity = new Formula.Not(Round(Seq(D(1), Sp, InMacro, Sp, generators)));
        var inverseClosed = All("s", group, Seq(s, Sp, InMacro, Sp, generators, Sp,
            Rightarrow, Sp, Call("inv", s), Sp, InMacro, Sp, generators));
        var tuples = All("g", group, new Formula.Relation(new Formula.Power(p, k),
            FormulaRelationOperator.Divides, Call("tupleCount", generators, m, g)));
        var iff = new Formula.Logic(Call("SpectrumDivisible", adj, p, r),
            FormulaLogicOperator.Iff, Round(tuples));
        var arithmetic = All("p", naturals, All("r", naturals,
            Seq(Instance(Call("Fact", Call("Prime", p))),
                new Formula.Relation(D(1), FormulaRelationOperator.LessThanOrEqual, r),
                Sp, Rightarrow, Sp, Call("IntegralSpectrum", adj), Sp, Rightarrow, Sp, Round(iff))));
        return All("G", F.Id("Type"), Seq(Instance(Call("Group", group)),
            Instance(Call("Fintype", group)), Instance(Call("DecidableEq", group)),
            All("S", Call("Set", group), Seq(
                Instance(Call("DecidablePred", Seq(LambdaLower, Sp, x, Mapsto, Sp,
                    x, Sp, InMacro, Sp, generators))),
                noIdentity, Sp, Rightarrow, Sp, Round(inverseClosed), Sp, Rightarrow, Sp,
                arithmetic))));
    }
}
