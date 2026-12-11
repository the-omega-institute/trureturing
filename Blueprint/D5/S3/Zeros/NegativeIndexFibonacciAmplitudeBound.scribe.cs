using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Zeros;

internal sealed class NegativeIndexFibonacciAmplitudeBoundDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Zeros/NegativeIndexFibonacciAmplitudeBound.";
    private static LibraryNoteRef Mane => LibraryNoteRef.Create("D5/L/Zeros/mane2026vanishing");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Mane's upper bound for negative-index root amplitudes is the floor of the absolute index divided by k.",
        H("Negative-index generalized Fibonacci root amplitudes"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("amplitude"), DeclarationHandle.Create(Prefix + "amplitude"),
                H("Nonzero-root amplitude"), StatementSource.FromAuthor(AmplitudeFormula()),
                AssessedProvenance.FromLiterature(Mane),
                Blocks(Paragraph(Text(
                    "Mane, arXiv:2507.11596v5, §6, defines ζ for k ≥ 2 as the maximum "
                    + "of ‖x‖^k over nonzero complex roots, with value zero for the zero "
                    + "polynomial and for polynomials with no nonzero roots. The zero "
                    + "polynomial is assigned zero explicitly. For a nonzero integer "
                    + "polynomial p, zeta k p takes the real supremum of ‖x‖^k over "
                    + "nonzero roots after mapping the coefficients from ℤ to ℂ. The "
                    + "root set is finite, so a nonempty amplitude set has a maximum. "
                    + "The real supremum of the empty set is zero."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("upper-bound"),
                DeclarationHandle.Create(Prefix + "conjecture_6_6_upper_bound"),
                H("Conjecture 6.6 upper bound"), StatementSource.FromAuthor(UpperBoundFormula()),
                AssessedProvenance.FromRepo(Mane),
                Blocks(
                    Paragraph(Text(
                        "Mane v5, §6, Conjecture 6.6 gives the upper bound ζ ≤ ⌊|n|/k⌋ "
                        + "for every natural k ≥ 3 and integer n < 0. Here F k n is the "
                        + "integer polynomial a k (1−n).toNat from the backward recurrence. "
                        + "The quotient of Int.natAbs n by k is taken in ℕ before it is "
                        + "cast to ℝ, giving the source floor exactly. Writing 1−n = hk+r "
                        + "with 0 ≤ r < k, the floor is h for r > 0 and h−1 for r = 0.")),
                    Paragraph(Text(
                        "The recurrence expansion gives the zero polynomial for h < r, "
                        + "a monomial for h = r, and the constant one at (h,r) = (1,0). "
                        + "The remaining cases have positive floor. Roots with x^k = −1 "
                        + "have amplitude one. For the other nonzero roots, the coefficient "
                        + "expansion transfers the root equation to a normalized sum f at "
                        + "z = −1/x^k.")),
                    Paragraph(Text(
                        "For 1 ≤ r < h the derivative of f minus the identity has norm "
                        + "at most 105/118 on |z| ≤ 1/h. This makes f injective there. "
                        + "Conjugation forces any zero to be real, and the derivative estimate "
                        + "together with f(1/h) ≤ 0 rules out a zero in |z| < 1/h. "
                        + "For r = 0 the sum factors as z(1+E(z)), with |E(z)| ≤ 40/59 "
                        + "on |z| ≤ 1/(h−1). The factor 1+E(z) has no zero on that disk. "
                        + "Since |z| = 1/‖x‖^k, these estimates give the pointwise bound. "
                        + "Taking the supremum gives the upper-bound clause, including the "
                        + "zero and empty amplitude cases."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("mane-2026-negative-index-fibonacci-upper-bound"),
                    ResolutionKind.Proved)))));

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);

    private static Formula QualifiedCall(string owner, string name, Formula argument) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(owner)), Dot, Operatorname, Grp(F.Id(name))),
            [argument]);

    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.BindMany(FormulaQuantifier.ForAll,
            [new Formula.BoundVariable(FormulaIdentifier.Create(name), type)], body);

    private static Formula Naturals() => Seq(Mathbb, Grp(F.Id("N")));

    private static Formula AmplitudeFormula()
    {
        Formula k = F.Id("k"), p = F.Id("p");
        Formula rhs = Seq(Operatorname, Grp(F.Id("if")), Sp, p, Eq, D(0), Sp,
            Operatorname, Grp(F.Id("then")), Sp, D(0), Sp,
            Operatorname, Grp(F.Id("else")), Sp, Call("zeta", k, p));
        return Disp(All("k", Naturals(), All("p", Call("Polynomial", new Formula.Integers()),
            new Formula.Relation(Call("amplitude", k, p), FormulaRelationOperator.Equal, rhs))));
    }

    private static Formula UpperBoundFormula()
    {
        Formula k = F.Id("k"), n = F.Id("n");
        Formula quotient = Seq(Open, QualifiedCall("Int", "natAbs", n), Slash, k,
            Sp, Colon, Sp, Naturals(), Close);
        Formula realBound = Seq(Open, QualifiedCall("Nat", "cast", quotient), Sp, Colon, Sp,
            Mathbb, Grp(F.Id("R")), Close);
        Formula bound = new Formula.Relation(Call("amplitude", k, Call("F", k, n)),
            FormulaRelationOperator.LessThanOrEqual, realBound);
        Formula hypotheses = new Formula.Logic(
            new Formula.Relation(D(3), FormulaRelationOperator.LessThanOrEqual, k),
            FormulaLogicOperator.And,
            new Formula.Relation(n, FormulaRelationOperator.LessThan, D(0)));
        return Disp(All("k", Naturals(), All("n", new Formula.Integers(),
            new Formula.Logic(hypotheses, FormulaLogicOperator.Implies, bound))));
    }
}
