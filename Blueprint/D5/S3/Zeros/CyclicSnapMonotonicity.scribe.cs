using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Zeros;

internal sealed class CyclicSnapMonotonicityDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Zeros/CyclicSnapMonotonicity.";
    private static LibraryNoteRef Alvarez => LibraryNoteRef.Create("D5/L/Zeros/alvarezetal2026cyclicsnap");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The cyclic-snap convergence factor per vertex update strictly increases with the number of vertices.",
        H("Strict monotonicity of the cyclic-snap convergence factor"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("snap-polynomial"), DeclarationHandle.Create(Prefix + "snapPoly"),
                H("Characteristic polynomial"), StatementSource.FromAuthor(PolynomialFormula()),
                AssessedProvenance.FromLiterature(Alvarez),
                Blocks(Paragraph(Text(
                    "In Section 3, Lemma 3.2, the paper writes this polynomial as P(λ) for "
                    + "a polygon with N vertices. Here n = N − 2, and the finite sum contains "
                    + "exactly the powers with exponents 0 through n − 1. The complex roots "
                    + "of this factor are the eigenvalues other than 1 in the paper's update matrix."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("convergence-factor"), DeclarationHandle.Create(Prefix + "C_N"),
                H("Convergence factor per update"), StatementSource.FromAuthor(RateFormula()),
                AssessedProvenance.FromLiterature(Alvarez),
                Blocks(Paragraph(Text(
                    "Section 3 defines C_N as the largest modulus of the roots of that factor. "
                    + "For N ≥ 3 the polynomial is nonconstant and its complex root set is finite "
                    + "and nonempty, so the supremum is attained. This factor describes convergence "
                    + "per vertex update for a generic polygon."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("strict-increase"), DeclarationHandle.Create(Prefix + "C_N_lt_succ"),
                H("Every additional vertex strictly increases the factor"),
                StatementSource.FromAuthor(MonotonicityFormula()),
                AssessedProvenance.FromRepo(Alvarez),
                Blocks(
                    Paragraph(Text(
                        "Section 4(f), p. 11, states “We suspect that the convergence rate "
                        + "C_N increases in N, but we did not find a proof. Intuitively, it seems "
                        + "reasonable to guess that increasing the number of vertices causes more lag "
                        + "time for the convergence phenomenon to take effect.” Inverting each root "
                        + "turns the comparison into a search for a smaller radius among "
                        + "solutions other than 1 of z^(N−1) = 2 − z. For N = 3 the reciprocal root is −2. "
                        + "The next trinomial has the root (−1 + i√7)/2 of modulus √2.")),
                    Paragraph(Text(
                        "For N ≥ 4, conjugation puts an old reciprocal root in the upper "
                        + "half-plane at radius r in (1, 2). The modulus equation determines "
                        + "its angle by arccos. If the new arccos is below π at radius r, "
                        + "adding a vertex strictly increases the angle and the phase there. "
                        + "If the new arccos reaches π, the endpoint phase exceeds 2π. "
                        + "The new phase starts at 0 at radius 1 and is "
                        + "continuous. At a radius strictly between 1 and r where the phase "
                        + "is 2π, the angle is less than π and satisfies the modulus equation, "
                        + "so this crossing gives a root. Inverting back increases the modulus, "
                        + "including when the old root attains C_N.")),
                    Paragraph(Text("The comparison uses one vertex update as the unit of time."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("alvarez-et-al-2026-cyclic-snap-rate-monotonicity"),
                    ResolutionKind.Proved)))));

    private static Formula All(string name, Formula body) =>
        new Formula.BindMany(FormulaQuantifier.ForAll,
            [new Formula.BoundVariable(FormulaIdentifier.Create(name), Seq(Mathbb, Grp(F.Id("N"))))],
            body);

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);

    private static Formula Parenthesized(Formula body) => Seq(Open, body, Close);

    private static Formula Rate(Formula index) => new Formula.Subscript(F.Id("C"), index);

    private static Formula PolynomialFormula()
    {
        Formula n = F.Id("n"), j = F.Id("j"), x = F.Id("X");
        Formula range = Seq(Operatorname, Grp(F.Id("range")), Open, n, Close);
        Formula sum = Seq(new Formula.Subscript(Sum, Seq(j, Sp, InMacro, Sp, range)),
            Sp, new Formula.Power(x, j));
        return Disp(All("n", new Formula.Relation(Call("snapPoly", n), FormulaRelationOperator.Equal,
            Seq(D(2), Sp, new Formula.Power(x, n), Plus, sum))));
    }

    private static Formula RateFormula()
    {
        Formula n = F.Id("N"), z = F.Id("z");
        Formula polynomial = Call("snapPoly", Seq(n, Minus, D(2)));
        Formula roots = Seq(OpenBrace, new Formula.Norm(z), Sp, Mid, Sp, z,
            Sp, InMacro, Sp, Mathbb, Grp(F.Id("C")), Comma, Sp,
            polynomial, Open, z, Close, Eq, D(0), CloseBrace);
        return Disp(All("N", new Formula.Relation(Rate(n), FormulaRelationOperator.Equal,
            Seq(Operatorname, Grp(F.Id("sup")), Sp, roots))));
    }

    private static Formula MonotonicityFormula()
    {
        Formula n = F.Id("N");
        Formula range = new Formula.Relation(D(3), FormulaRelationOperator.LessThanOrEqual, n);
        Formula inequality = new Formula.Relation(Rate(n), FormulaRelationOperator.LessThan,
            Rate(Seq(n, Plus, D(1))));
        return Disp(All("N", new Formula.Logic(Parenthesized(range), FormulaLogicOperator.Implies,
            Parenthesized(inequality))));
    }
}
