using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.HaarMoments;

internal sealed class StepLawDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/HaarMoments/StepLaw";

    public DocumentDefinition Create()
    {
        Formula a = F.Id("a"), b = F.Id("b"), c = F.Id("c"), d = F.Id("d"), m = F.Id("m"), n = F.Id("n"), p = F.Id("P"), q = F.Id("Q"), s = F.Id("S");
        Formula zero = D(0), one = D(1), two = D(2), moment = C("H", a, b, c, d), below = Times(two, Paren(Plus(a, b, c, d, two)));
        Formula first = C("H", Plus(a, one), b, c, d), second = C("H", a, Plus(b, one), c, d);
        Formula third = C("H", a, b, Plus(c, one), d), fourth = C("H", a, b, c, Plus(d, one));
        return DocumentDefinition.Create(ScribeNode.Create(
            "The factorial moments of the four coordinates on the unit three-sphere are positive and satisfy an exact step law in each coordinate, the four neighbouring moments add up to the moment, and the moment functional does not change under multiplication by the squared norm.",
            H("The step law of the rational moments on the three-sphere"),
            Blocks(
                Paragraph(Text("For natural numbers a, b, c and d with sum m, the rational number H(a, b, c, d) is (2a)! (2b)! (2c)! (2d)! divided by 4^m (m + 1)! a! b! c! d!. It is the moment of the monomial with the exponents 2a, 2b, 2c and 2d in the four coordinates w, x, y and z. The theorems are about this formula. They do not mention an integral or the number π.")),
                Paragraph(Text("A sum P of finitely many monomials in w, x, y and z with rational coefficients has the value E(P). It is the sum of the coefficients times the moments of the monomials, where a monomial with an odd exponent has the moment 0. The letter S stands for w² + x² + y² + z².")),
                Paragraph(Text("The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("haar-moment-step", "haar_moment_step", "One step in each coordinate",
                    And(Eq(C("H", zero, zero, zero, zero), one), All("N", ["a", "b", "c", "d"], And(Lt(zero, moment),
                        Eq(first, Times(moment, Over(Plus(Times(two, a), one), below))),
                        Eq(second, Times(moment, Over(Plus(Times(two, b), one), below))),
                        Eq(third, Times(moment, Over(Plus(Times(two, c), one), below))),
                        Eq(fourth, Times(moment, Over(Plus(Times(two, d), one), below)))))),
                    "The value at 0, 0, 0, 0 and the four steps determine all moments.",
                    "The clauses are Omega.Harmonic.PiFreeHaar.haarMonomial_zero, haarMonomial_pos, haarMonomial_succ_first, haarMonomial_succ_second, haarMonomial_succ_third and haarMonomial_succ_fourth."),
                Law("haar-moment-direction-sum", "haar_moment_direction_sum", "The four neighbouring moments add up to the moment",
                    All("N", ["a", "b", "c", "d"], Eq(Plus(first, second, third, fourth), moment)),
                    "This is the counterpart for the moments of w² + x² + y² + z² = 1.",
                    "This is Omega.Harmonic.PiFreeHaar.haarMonomial_direction_sum."),
                Law("haar-expectation-norm-invariance", "haar_expectation_norm_invariant", "Factors of the squared norm do not change the value",
                    And(All("Sums", ["P"], All("N", ["n"], Eq(C("E", Times(p, Pow(s, n))), C("E", p)))),
                        All("Sums", ["P", "Q"], All("N", ["m", "n"],
                            If(Eq(Times(p, Pow(s, m)), Times(q, Pow(s, n))), Eq(C("E", p), C("E", q)))))),
                    "The equation between P S^m and Q S^n means that every monomial has the same total coefficient on both sides. The theorem does not say that two sums with the same values at all points of the sphere satisfy such an equation.",
                    "The clauses are Omega.Harmonic.PiFreeHaar.MonomialSum.expectation_mulNormSqPow and expectation_spherical."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula Paren(Formula body) => Grp(Seq(Open, body, Close));
    private static Formula Rel(Formula left, FormulaRelationOperator relation, Formula right) =>
        new Formula.Relation(left, relation, right);
    private static Formula Eq(Formula left, Formula right) => Rel(left, FormulaRelationOperator.Equal, right);
    private static Formula Lt(Formula left, Formula right) => Rel(left, FormulaRelationOperator.LessThan, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula If(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Times(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Binary(left, FormulaBinaryOperator.Multiply, right));
    private static Formula Plus(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Binary(left, FormulaBinaryOperator.Add, right));
    private static Formula Over(Formula above, Formula below) => new Formula.Fraction(above, below);
    private static Formula Pow(Formula body, Formula exponent) => new Formula.Power(body, exponent);
    private static Formula All(string domain, string[] names, Formula body) =>
        new Formula.BindMany(FormulaQuantifier.ForAll,
            [.. names.Select(name => new Formula.BoundVariable(FormulaIdentifier.Create(name), Domain(domain)))], body);
    private static Formula Domain(string name) => name.Length == 1 ? Seq(Mathbb, Grp(F.Id(name))) : F.Id(name);

    private static DocumentBlock.Describe Law(string id, string selector, string title, Formula statement,
        params string[] commentary) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{selector}"), H(title),
            StatementSource.FromAuthor(Disp(statement)), AssessedProvenance.FromRepo(),
            Blocks([.. commentary.Select(line => Paragraph(Text(line)))]), DescribeRole.Theorem);
}
