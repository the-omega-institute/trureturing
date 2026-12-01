using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.NumericalSemigroups;

internal sealed class CasabellaIdealLengthIntervalRefutationDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Arith/NumericalSemigroups/CasabellaIdealLengthIntervalRefutation";
    private const string DigestText = "Factorization lengths of a normalized numerical semigroup ideal can omit an interior length.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        DigestText,
        H("A gap in the factorization lengths of a normalized ideal"),
        Blocks(
            Node("Normalized", "Normalized ideals", NormalizedFormula(),
                "Section 3 of Casabella, D’Anna and García-Sánchez, arXiv:2302.09647v2, identifies normalized ideals with subsets of the natural numbers containing zero and fixed by addition of S. All sums of sets below are Minkowski sums, and S denotes the carrier when used as a set.",
                DescribeRole.Definition),
            Node("IsIrreducible", "Irreducible normalized ideals", IrreducibleFormula(),
                "Lemma 5.4 excludes a decomposition into two normalized ideals when each differs from both the unit S and the target I.",
                DescribeRole.Definition),
            Node("lengths", "Lengths of factorizations", LengthsFormula(),
                "As in Section 5, a factorization is a finite sum of irreducible normalized ideals. The list may repeat an ideal. The fold starts at S, the unit, and adds the list entries.",
                DescribeRole.Definition),
            Node("claim", "The interval clause of Question 6.4", ClaimFormula(),
                "Question 6.4 asks whether the set of lengths of a fixed normalized ideal is an interval. Cofiniteness is finiteness of the complement of the additive submonoid in the natural numbers.",
                DescribeRole.Definition),
            Node("result", "The interval clause is false", new Formula.Not(Call("claim")),
                "Take S equal to zero together with all natural numbers from 71 onward. Complete the support {0,1,3,4,9,10,12,13,22,23,25,26,31,32,34,35} with the same tail. "
                + "The resulting ideal has irreducible factorizations of lengths two and four. Taking prefixes below 71 reflects all factorizations of this ideal. The length set is exactly {2,4}. "
                + "The finite support is the (1,3,9,22) instance of Fan and Tringali, Proposition 4.10 (doi:10.1016/j.jalgebra.2018.07.010). Literature priority for the ideal-length counterexample remains unverified, including the full 2026 manuscript by Zhang.",
                DescribeRole.Theorem))));

    private static DocumentBlock Node(string name, string title, Formula statement, string prose,
        DescribeRole role) =>
        Describe.Lean(DescribeId.Create("casabella-" + name.ToLowerInvariant()),
            DeclarationHandle.Create(Gid + "." + name), H(title), StatementSource.FromAuthor(F.Disp(statement)),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(prose))), role);

    private static Formula N => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula Sets => Call("Set", N);
    private static Formula S => F.Id("S");
    private static Formula I => F.Id("I");
    private static Formula J => F.Id("J");
    private static Formula K => F.Id("K");
    private static Formula A => F.Id("a");
    private static Formula B => F.Id("b");
    private static Formula C => F.Id("c");
    private static Formula L => F.Id("L");
    private static Formula Length => F.Id("n");

    private static Formula Call(string name, params Formula[] args) =>
        args.Length == 0 ? Seq(Operatorname, Grp(F.Id(name)))
        : new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);
    private static Formula Bind(FormulaQuantifier quantifier, string name, Formula type, Formula body) =>
        new Formula.Bind(quantifier, FormulaIdentifier.Create(name), type, body);
    private static Formula All(string name, Formula type, Formula body) =>
        Bind(FormulaQuantifier.ForAll, name, type, body);
    private static Formula Paren(Formula body) => Seq(Open, body, Close);
    private static Formula Logic(Formula left, FormulaLogicOperator op, Formula right) =>
        new Formula.Logic(Paren(left), op, Paren(right));
    private static Formula And(Formula left, Formula right) => Logic(left, FormulaLogicOperator.And, right);
    private static Formula Imp(Formula left, Formula right) => Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Iff(Formula left, Formula right) => Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula Eq(Formula left, Formula right) => new Formula.Relation(left, FormulaRelationOperator.Equal, right);
    private static Formula Ne(Formula left, Formula right) => new Formula.Relation(left, FormulaRelationOperator.NotEqual, right);
    private static Formula Le(Formula left, Formula right) => new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula Mem(Formula left, Formula right) => new Formula.Relation(left, FormulaRelationOperator.MemberOf, right);
    private static Formula Add(Formula left, Formula right) => new Formula.Binary(left, FormulaBinaryOperator.Add, right);
    private static Formula Normalized(Formula ideal) => Call("Normalized", S, ideal);
    private static Formula Irreducible(Formula ideal) => Call("IsIrreducible", S, ideal);
    private static Formula ForSemigroup(Formula body) => All("S", Call("AddSubmonoid", N), body);
    private static Formula ForIdeal(Formula body) => ForSemigroup(All("I", Sets, body));

    private static Formula NormalizedFormula() => ForIdeal(Iff(Normalized(I), And(Mem(D(0), I), Eq(Add(I, S), I))));

    private static Formula IrreducibleFormula()
    {
        var decomposition = Imp(Normalized(J), Imp(Normalized(K),
            Imp(Ne(J, S), Imp(Ne(K, S), Imp(Ne(J, I), Imp(Ne(K, I), Ne(Add(J, K), I)))))));
        return ForIdeal(Iff(Irreducible(I), And(Normalized(I),
            And(Ne(I, S), All("J", Sets, All("K", Sets, decomposition))))));
    }

    private static Formula LengthsFormula()
    {
        var factors = And(Eq(Call("length", L), Length), And(Eq(Call("foldSum", L, S), I),
            All("J", Sets, Imp(Mem(J, L), Irreducible(J)))));
        return ForIdeal(All("n", N, Iff(Mem(Length, Call("lengths", S, I)),
            Bind(FormulaQuantifier.Exists, "L", Call("List", Sets), factors))));
    }

    private static Formula ClaimFormula()
    {
        var lengths = Call("lengths", S, I);
        var interval = Imp(Mem(A, lengths), Imp(Mem(C, lengths),
            Imp(Le(A, B), Imp(Le(B, C), Mem(B, lengths)))));
        return Iff(Call("claim"), ForSemigroup(Imp(Call("Finite", Call("complement", S)),
            All("I", Sets, Imp(Normalized(I), All("a", N, All("b", N, All("c", N, interval))))))));
    }
}
