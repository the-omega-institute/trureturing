using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Algebra.CommutativeAlgebra;

internal sealed class SecondOrderJetRingDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Algebra/CommutativeAlgebra/SecondOrderJetRing";

    public DocumentDefinition Create()
    {
        Formula a = F.Id("a"), b = F.Id("b"), c = F.Id("c"), d = F.Id("d"), f = F.Id("f"), u = F.Id("u"), eta = F.Id("eta");
        Formula zero = D(0), one = D(1), two = D(2), three = D(3), b0 = Sub("b", zero), b1 = Sub("b", one), b2 = Sub("b", two);
        Formula c0 = Sub("c", zero), f0 = Sub("f", zero), f1 = Sub("f", one);
        return DocumentDefinition.Create(ScribeNode.Create(
            "Second-order jets over any commutative ring form a commutative ring in which a jet is invertible exactly when its constant coefficient is, with explicit formulas for inverses and quotients.",
            H("Second-order jets over a commutative ring"),
            Blocks(
                Paragraph(Text("A second-order jet over a commutative ring is an expression a = a₀ + a₁η + a₂η² with three coefficients in the ring and η³ = 0. Sums are taken coefficient by coefficient. The product is the product of polynomials in η, cut off from η³ on. Two jets are equal when their three coefficients are equal. A scalar c is also read as the jet c + 0η + 0η².")),
                Paragraph(Text("A commutative ring is given here by operations and a congruence relation that plays the part of equality and up to which the ring laws hold. For the integers this relation is equality, and for exact finite ratios it is equality of value. The coefficient ring need not be a field or an ordered ring, and it may have zero divisors.")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("second-order-jet-ring", "jet_ring_laws", "The jets form a commutative ring",
                    And(C("CommutativeRing", F.Id("Jets")), Eq(Pow(eta, three), zero),
                        All("Jets", ["a"], Eq(a, Plus(Sub("a", zero), Times(Sub("a", one), eta), Times(Sub("a", two), Pow(eta, two))))),
                        All("Scalars", ["c", "d"], Same(Eq(C("jet", c), C("jet", d)), Eq(c, d)))),
                    "The first clause says that the jets satisfy all laws of a commutative ring. In the last clause jet(c) is the scalar c read as a jet, so different scalars remain different jets.",
                    "The clauses are Omega.RingJet2.ringLaws, eta_cube, eq_const_add_eta and const_equivalent_iff. The theorem does not mention the quotient of the polynomial ring by the cube of the variable."),
                Law("second-order-jet-inverse", "jet_inverse_criterion", "A jet is invertible exactly when its constant coefficient is",
                    All("Jets", ["b"], And(
                        Same(Some("Jets", ["c"], Eq(Times(b, c), one)), Some("Scalars", ["u"], Eq(Times(b0, u), one))),
                        All("Jets", ["c"], Same(Eq(Times(b, c), one), And(Eq(Times(b0, c0), one), Eq(c, Plus(
                            Less(c0, Times(Pow(c0, two), b1, eta)),
                            Times(Paren(Less(Times(Pow(c0, three), Pow(b1, two)), Times(Pow(c0, two), b2))), Pow(eta, two))))))),
                        All("Jets", ["c", "d"], If(And(Eq(Times(b, c), one), Eq(Times(b, d), one)), Eq(c, d))))),
                    "The first clause speaks about the existence of an inverse in the jets and in the coefficient ring. The second clause determines every inverse from its constant coefficient, and the third clause says that there is at most one inverse.",
                    "The clauses are Omega.RingJet2.exists_inverse_iff, mul_equivalent_one_iff and inverse_unique."),
                Law("second-order-jet-quotient", "jet_quotient_iff", "The coefficients of a quotient",
                    All("Jets", ["a", "b", "f"], All("Scalars", ["u"], If(Eq(Times(b0, u), one), Same(Eq(Times(b, f), a), And(
                        Eq(f0, Times(u, Sub("a", zero))),
                        Eq(f1, Times(u, Paren(Less(Sub("a", one), Times(f0, b1))))),
                        Eq(Sub("f", two), Times(u, Paren(Less(Less(Sub("a", two), Times(f1, b1)), Times(f0, b2)))))))))),
                    "The scalar u is an inverse of the constant coefficient of b. The equations determine the three coefficients of the quotient one after another.",
                    "This is Omega.RingJet2.mul_equivalent_iff."),
                Law("second-order-jet-quotient-equality", "jet_quotient_eq_iff", "Equal quotients",
                    All("Jets", ["a", "b", "c", "d"], If(And(C("Invertible", b0), C("Invertible", Sub("d", zero))),
                        Same(Eq(Over(a, b), Over(c, d)), Eq(Times(a, d), Times(c, b))))),
                    "The quotient a/b is the jet with the coefficients of the preceding theorem, computed with a given inverse of the constant coefficient of b. Since numerator and denominator enter only through the cross products, extending a fraction does not change the quotient.",
                    "This is Omega.RingJet2.quotient_equivalent_iff."),
                Law("integer-jet-inverse", "integer_jet_inverse_iff", "Invertible jets with integer coefficients",
                    All("IntegerJets", ["b"], Same(Some("IntegerJets", ["c"], Eq(Times(b, c), one)),
                        Or(Eq(b0, one), Eq(b0, Neg(one))))),
                    "The jet 2 + η has a constant coefficient different from zero and no inverse with integer coefficients.",
                    "This is Omega.RingJet2.exists_inverse_int_iff."),
                Law("rational-jet-inverse", "rational_jet_inverse_iff", "Invertible jets with rational coefficients",
                    All("RationalJets", ["b", "c"], Same(Eq(Times(b, c), one), And(Ne(b0, zero), Eq(c, Plus(
                        Less(Over(one, b0), Times(Over(b1, Pow(b0, two)), eta)),
                        Times(Paren(Less(Over(Pow(b1, two), Pow(b0, three)), Over(b2, Pow(b0, two)))), Pow(eta, two))))))),
                    "The formula is the one of the criterion for general rings, with the reciprocal of the constant coefficient in place of c₀.",
                    "This is Omega.RingJet2.mul_equivalent_one_ratio_iff."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Paren(Formula body) => Grp(Seq(Open, body, Close));
    private static Formula Rel(Formula left, FormulaRelationOperator relation, Formula right) =>
        new Formula.Relation(left, relation, right);
    private static Formula Eq(Formula left, Formula right) => Rel(left, FormulaRelationOperator.Equal, right);
    private static Formula Ne(Formula left, Formula right) => Rel(left, FormulaRelationOperator.NotEqual, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula Or(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Or, right);
    private static Formula If(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Same(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula Times(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Binary(left, FormulaBinaryOperator.Multiply, right));
    private static Formula Plus(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Binary(left, FormulaBinaryOperator.Add, right));
    private static Formula Less(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Subtract, right);
    private static Formula Neg(Formula body) => new Formula.Negate(body);
    private static Formula Over(Formula above, Formula below) => new Formula.Fraction(above, below);
    private static Formula Pow(Formula body, Formula exponent) => new Formula.Power(body, exponent);
    private static Formula Sub(string name, Formula index) => new Formula.Subscript(F.Id(name), index);
    private static Formula All(string domain, string[] names, Formula body) =>
        new Formula.BindMany(FormulaQuantifier.ForAll,
            [.. names.Select(name => new Formula.BoundVariable(FormulaIdentifier.Create(name), Domain(domain)))], body);
    private static Formula Some(string domain, string[] names, Formula body) =>
        new Formula.BindMany(FormulaQuantifier.Exists,
            [.. names.Select(name => new Formula.BoundVariable(FormulaIdentifier.Create(name), Domain(domain)))], body);
    private static Formula Domain(string name) => name.Length == 1 ? Seq(Mathbb, Grp(F.Id(name))) : F.Id(name);

    private static DocumentBlock.Describe Law(string id, string selector, string title, Formula statement,
        params string[] commentary) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{selector}"), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks([.. commentary.Select(line => Paragraph(Text(line)))]), DescribeRole.Theorem);
}
