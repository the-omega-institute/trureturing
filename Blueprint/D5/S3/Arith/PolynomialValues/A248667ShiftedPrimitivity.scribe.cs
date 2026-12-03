using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Arith.PolynomialValues;

internal sealed class A248667ShiftedPrimitivityDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Arith/PolynomialValues/A248667ShiftedPrimitivity.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Certificates/kimberling2014a248667");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A prime-divisor criterion for primitive integer-shifted A248667 numerators.",
        H("Primitivity of shifted A248667 numerators"),
        Blocks(
            Node("shiftedNumerator", "The shifted numerator", DefinitionFormula(),
                "The full-denominator numerator from OEIS A248667 is given by the recurrence "
                + "Q(1,0)=1 and Q(1,j+1)=(X+j+1)Q(1,j)+1 after substituting X=nx. "
                + "Here the substituted argument is nx+r, with arbitrary integer r. The index n is natural "
                + "and the subtraction n-1 is natural subtraction.",
                DescribeRole.Definition),
            Node("shiftedNumerator_map_eq_C", "Reduction at a positive divisor", ReductionFormula(),
                "Let d be a positive divisor of the positive index n. Set s to the Euclidean remainder "
                + "of r-1 modulo d, taken as a natural number, and b=n-1-s. "
                + "The bounds 0<=s<d<=n ensure b+s=n-1. Modulo d the indeterminate disappears from "
                + "nx+r and r+b is zero. The recurrence at index b is one (also when b=0). "
                + "The successive multipliers at indices b+1 through b+s reduce to 1 through s. "
                + "Consequently the polynomial reduces to the constant represented by T(s), "
                + "where T(0)=1 and T(j+1)=(j+1)T(j)+1. This is the factorial-sum sequence F in the criterion. The reduction applies to all positive divisors, including one.",
                DescribeRole.Theorem),
            Node("shiftedNumerator_isPrimitive_iff", "Exact prime-divisor criterion", CriterionFormula(),
                "The leading coefficient is n^(n-1), so a prime dividing all integer coefficients "
                + "must divide n. Conversely a prime divisor p of n divides every coefficient precisely "
                + "when reduction in ZMod p gives the zero polynomial. The preceding constant reduction "
                + "identifies that test with the vanishing of T(s). Primitivity over the integers is "
                + "equivalent to the absence of a prime dividing all coefficients.",
                DescribeRole.Theorem),
            Node("shiftedNumerator_divisor_closed", "Closure under positive divisors", DivisorFormula(),
                "Every prime divisor of a positive divisor d of n is also a prime divisor of n. "
                + "At the fixed integer shift r the residue criterion at these primes is identical.",
                DescribeRole.Theorem),
            Node("shiftedNumerator_mul_closed", "Closure under products", ProductFormula(),
                "A prime dividing the product of two positive indices divides at least one factor. "
                + "If both factors are primitive at the same shift, their residue conditions cover every prime divisor of the product.",
                DescribeRole.Theorem))));

    private static DocumentBlock Node(string name, string title, Formula formula,
        string prose, DescribeRole role) => Describe.Lean(
        DescribeId.Create("a248667-shifted-" + name.ToLowerInvariant().Replace('_', '-')),
        DeclarationHandle.Create(Prefix + name), H(title), StatementSource.FromAuthor(formula),
        AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text(prose))), role);

    private static Formula N() => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula Z() => Seq(Mathbb, Grp(F.Id("Z")));
    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);
    private static Formula Imp(Formula a, Formula b) =>
        new Formula.Logic(a, FormulaLogicOperator.Implies, b);
    private static Formula Iff(Formula a, Formula b) =>
        new Formula.Logic(a, FormulaLogicOperator.Iff, b);
    private static Formula Pos(Formula value) =>
        new Formula.Relation(D(0), FormulaRelationOperator.LessThan, value);
    private static Formula Divides(Formula a, Formula b) =>
        new Formula.Relation(a, FormulaRelationOperator.Divides, b);
    private static Formula Cast(Formula value, Formula type) =>
        Seq(Open, value, Colon, Sp, type, Close);
    private static Formula Numerator(Formula n, Formula r) => Call("shiftedNumerator", n, r);
    private static Formula Primitive(Formula n, Formula r) => Call("IsPrimitive", Numerator(n, r));
    private static Formula Residue(Formula d, Formula r) =>
        Cast(Call("T", Call("toNat", Call("emod", Subtract(r, D(1)), Cast(d, Z())))), Call("ZMod", d));

    private static Formula DefinitionFormula()
    {
        var n = F.Id("n");
        var r = F.Id("r");
        return Disp(All("n", N(), All("r", Z(), Equal(Numerator(n, r),
            Call("comp", Call("Q", Cast(D(1), Z()), Subtract(n, D(1))),
                Add(Multiply(Call("C", Cast(n, Z())), F.Id("X")), Call("C", r)))))));
    }

    private static Formula ReductionFormula()
    {
        var n = F.Id("n");
        var d = F.Id("d");
        var r = F.Id("r");
        return Disp(All("n", N(), All("d", N(), Imp(Pos(n), Imp(Pos(d), Imp(Divides(d, n),
            All("r", Z(), Equal(Call("map", Call("intCastRingHom", Call("ZMod", d)),
                Numerator(n, r)), Call("C", Residue(d, r))))))))));
    }

    private static Formula CriterionFormula()
    {
        var n = F.Id("n");
        var r = F.Id("r");
        var p = F.Id("p");
        return Disp(All("n", N(), Imp(Pos(n), All("r", Z(),
            Iff(Primitive(n, r), All("p", N(), Imp(Call("Prime", p), Imp(Divides(p, n),
                new Formula.Not(Equal(Residue(p, r), D(0)))))))))));
    }

    private static Formula DivisorFormula()
    {
        var n = F.Id("n");
        var d = F.Id("d");
        var r = F.Id("r");
        return Disp(All("n", N(), All("d", N(), All("r", Z(), Imp(Pos(n), Imp(Pos(d),
            Imp(Divides(d, n), Imp(Primitive(n, r), Primitive(d, r)))))))));
    }

    private static Formula ProductFormula()
    {
        var n = F.Id("n");
        var m = F.Id("m");
        var r = F.Id("r");
        return Disp(All("n", N(), All("m", N(), All("r", Z(), Imp(Pos(n), Imp(Pos(m),
            Imp(Primitive(n, r), Imp(Primitive(m, r), Primitive(Multiply(n, m), r)))))))));
    }
}
