using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Zeros;

internal sealed class NegativeIndexFibonacciStrictAmplitudeDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Zeros/NegativeIndexFibonacciStrictAmplitude.";
    private static LibraryNoteRef Mane => LibraryNoteRef.Create("D5/L/Zeros/mane2026vanishing");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For k ≥ 3, 1 ≤ r < k and q > k+r+1, the negative-index root amplitude is strictly below q/r.",
        H("Strict negative-index Fibonacci root amplitude"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("conjecture-8-8"),
                DeclarationHandle.Create(Prefix + "conjecture_8_8"),
                H("Mane's Conjecture 8.8"), StatementSource.FromAuthor(StrictAmplitudeFormula()),
                AssessedProvenance.FromRepo(Mane),
                Blocks(
                    Paragraph(Text(
                        "Mane v5, §8.5, Conjecture 8.8 opens with “The following remains an open question.” "
                        + "Equation (8.13) reads “ζ_{n,k} < q/r (q > k+r+1).” "
                        + "The printed strict guard is k+r+1 < q in Lean. The source decomposition "
                        + "1−n = qk+r gives the integer index n = 1−qk−r, which is negative "
                        + "under the hypotheses. The bound q/r is a real quotient. "
                        + "https://arxiv.org/html/2507.11596v5#S8.Thmtheorem8")),
                    Paragraph(Text(
                        "The reciprocal root equation sends a nonzero root x with x^k ≠ −1 "
                        + "to z = −1/x^k. Set R = r/q and write z = Ru. The index-zero term "
                        + "becomes u−1 after dividing by R. Each positive active term has "
                        + "the form (Aᵢ(u−1)−Bᵢ)gᵢ(u), where Aᵢ is the rescaled binomial ratio. "
                        + "Take one divided difference of gᵢ at 1, writing gᵢ(u) = 1+(u−1)hᵢ(u). "
                        + "Finite geometric sums give hᵢ on the entire closed unit disk, "
                        + "including u = 1. On that disk |gᵢ(u)| ≤ 1 and |hᵢ(u)| is bounded "
                        + "by Mᵢ = ki+(ki+i)R/(1−R).")),
                    Paragraph(Text(
                        "The resulting equation at a zero is (u−1)G(u) = ΣᵢBᵢ, with "
                        + "G(u) = 1+Σᵢ(Aᵢgᵢ(u)−Bᵢhᵢ(u)). On |u| ≤ 1, the coefficient "
                        + "bound Σᵢ(Aᵢ+BᵢMᵢ) ≤ 77/95 gives |G(u)−1| < 1, so G has positive "
                        + "real part. Every active Bᵢ is positive, and r+k ≤ q−1 puts i = 1 "
                        + "in the active sum. Their sum is therefore strictly positive. "
                        + "At a zero the real part of u−1 would be "
                        + "positive, since the inverse of G has positive real part. "
                        + "This contradicts |u| ≤ 1 and excludes zeros on the closed "
                        + "reciprocal disk |z| ≤ r/q.")),
                    Paragraph(Text(
                        "Since |z| = 1/‖x‖^k, the closed-disk exclusion gives the strict "
                        + "bound ‖x‖^k < q/r. A root with x^k = −1 has amplitude one, "
                        + "which is also strictly below q/r. For a nonzero polynomial "
                        + "with nonzero roots, the amplitude set is finite and the "
                        + "supremum is one of its values, so the strict bound survives "
                        + "taking the supremum. The amplitude is zero for the zero "
                        + "polynomial or an empty nonzero-root set, and q/r is positive."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("mane-2026-negative-index-fibonacci-strict-amplitude"),
                    ResolutionKind.Proved)))));

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);

    private static Formula Cast(Formula value, Formula type) =>
        Seq(Open, new Formula.Apply(Seq(Operatorname, Grp(F.Id("Nat")), Dot,
            Operatorname, Grp(F.Id("cast"))), [value]), Sp, Colon, Sp, type, Close);

    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.BindMany(FormulaQuantifier.ForAll,
            [new Formula.BoundVariable(FormulaIdentifier.Create(name), type)], body);

    private static Formula StrictAmplitudeFormula()
    {
        Formula k = F.Id("k"), q = F.Id("q"), r = F.Id("r");
        Formula naturals = Seq(Mathbb, Grp(F.Id("N")));
        Formula integers = new Formula.Integers();
        Formula reals = Seq(Mathbb, Grp(F.Id("R")));
        Formula product = new Formula.Binary(Cast(q, integers), FormulaBinaryOperator.Multiply,
            Cast(k, integers));
        Formula index = new Formula.Binary(
            new Formula.Binary(D(1), FormulaBinaryOperator.Subtract, product),
            FormulaBinaryOperator.Subtract, Cast(r, integers));
        Formula quotient = new Formula.Fraction(Cast(q, reals), Cast(r, reals));
        Formula bound = new Formula.Relation(Call("amplitude", k, Call("F", k, index)),
            FormulaRelationOperator.LessThan, quotient);
        Formula threshold = new Formula.Binary(new Formula.Binary(k, FormulaBinaryOperator.Add, r),
            FormulaBinaryOperator.Add, D(1));
        Formula hypotheses = new Formula.Logic(
            new Formula.Relation(D(3), FormulaRelationOperator.LessThanOrEqual, k),
            FormulaLogicOperator.And,
            new Formula.Logic(
                new Formula.Relation(D(1), FormulaRelationOperator.LessThanOrEqual, r),
                FormulaLogicOperator.And,
                new Formula.Logic(
                    new Formula.Relation(r, FormulaRelationOperator.LessThan, k),
                    FormulaLogicOperator.And,
                    new Formula.Relation(threshold, FormulaRelationOperator.LessThan, q))));
        return Disp(All("k", naturals, All("q", naturals, All("r", naturals,
            new Formula.Logic(hypotheses, FormulaLogicOperator.Implies, bound)))));
    }
}
