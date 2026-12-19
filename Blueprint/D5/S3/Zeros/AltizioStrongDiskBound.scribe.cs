using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Zeros;

internal sealed class AltizioStrongDiskBoundDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Zeros/AltizioStrongDiskBound.";
    private static LibraryNoteRef Altizio => LibraryNoteRef.Create("D5/L/Zeros/altizio2025stern");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "On the closed disk of radius one centered at two, the modulus of the length-n geometric sum is at least min(n, 2π).",
        H("Altizio's geometric-sum lower bound on the disk"),
        Blocks(
            Describe.Lean(DescribeId.Create("claim"), DeclarationHandle.Create(Prefix + "claim"),
                H("Remark 3(2)"), StatementSource.FromAuthor(Disp(new Formula.Logic(
                    F.Id("claim"), FormulaLogicOperator.Iff, Parenthesized(ClaimBody())))),
                AssessedProvenance.FromLiterature(Altizio),
                Blocks(Paragraph(Text(
                    "Altizio poses this bound in arXiv:2511.03847v1, Section 4.3, p. 19, Remark 3(2). "
                    + "The length n is a positive natural number, and the minimum is taken in the reals. "
                    + "Section 2 defines (z)_n as the sum of z^k for k = 0, …, n−1, with value n at z = 1. "
                    + "The disk B in Section 3 includes every complex z with ‖z−2‖ ≤ 1, including its boundary."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("result"), DeclarationHandle.Create(Prefix + "result"),
                H("The lower bound for every positive length"), StatementSource.FromAuthor(Disp(ClaimBody())),
                AssessedProvenance.FromRepo(Altizio),
                Blocks(
                    Paragraph(Text(
                        "The disk meets the unit circle only at z = 1, where the geometric sum equals n. "
                        + "Every zero of the sum would be an nth root of unity, so its reciprocal is "
                        + "holomorphic in the open disk and continuous on the closed disk. The maximum modulus "
                        + "principle gives a boundary point where the sum's modulus is at most its modulus "
                        + "at the given point.")),
                    Paragraph(Text(
                        "On the circle, put u = ‖z−1‖². Through n = 15 the squared modulus is the "
                        + "evaluation of an integer polynomial in u. Exact coefficient certificates give "
                        + "a bound of n² for 1 ≤ n ≤ 11. For 12 ≤ n ≤ 15, completing the square in the "
                        + "constant, linear and quadratic terms gives a bound strictly above 100, with "
                        + "a nonnegative higher-degree remainder.")),
                    Paragraph(Text(
                        "For n ≥ 16, conjugation reduces the boundary estimate to the upper semicircle. "
                        + "At z = 1 the sum is n. Elsewhere, set x = n‖z−1‖. The proof splits at 4π/3 "
                        + "and 2π. A sine lower bound handles x ≤ 4π/3, a combined radial and angular "
                        + "estimate handles 4π/3 < x < 2π, and the radial term suffices for x ≥ 2π. "
                        + "Each case gives a modulus strictly above 2π. Remark 4 concerns the separate "
                        + "degree classification for the bound n‖z‖."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("altizio-2025-strong-geometric-sum-disk-bound"),
                    ResolutionKind.Proved)))));

    private static Formula Parenthesized(Formula value) => Seq(Open, value, Close);

    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);

    private static Formula Implies(Formula premise, Formula conclusion) =>
        new Formula.Logic(premise, FormulaLogicOperator.Implies, conclusion);

    private static Formula ClaimBody()
    {
        Formula n = F.Id("n"), z = F.Id("z"), k = F.Id("k");
        Formula naturals = Seq(Mathbb, Grp(F.Id("N")));
        Formula reals = Seq(Mathbb, Grp(F.Id("R")));
        Formula complex = Seq(Mathbb, Grp(F.Id("C")));
        Formula positive = new Formula.Relation(D(0), FormulaRelationOperator.LessThan, n);
        Formula distance = new Formula.Norm(new Formula.Binary(z, FormulaBinaryOperator.Subtract, D(2)));
        Formula inDisk = new Formula.Relation(distance, FormulaRelationOperator.LessThanOrEqual, D(1));
        Formula range = new Formula.Apply(Seq(Operatorname, Grp(F.Id("Finset")), Dot,
            Operatorname, Grp(F.Id("range"))), [n]);
        Formula sum = Seq(new Formula.Subscript(Sum, Seq(k, Sp, InMacro, Sp, range)), Sp,
            new Formula.Power(z, k));
        Formula realN = Parenthesized(Seq(n, Colon, Sp, reals));
        Formula twoPi = new Formula.Binary(D(2), FormulaBinaryOperator.Multiply, Pi);
        Formula minimum = new Formula.Apply(Seq(Operatorname, Grp(F.Id("min"))), [realN, twoPi]);
        Formula bound = new Formula.Relation(minimum, FormulaRelationOperator.LessThanOrEqual,
            new Formula.Norm(sum));
        return All("n", naturals, Implies(positive, All("z", complex, Implies(inDisk, bound))));
    }
}
