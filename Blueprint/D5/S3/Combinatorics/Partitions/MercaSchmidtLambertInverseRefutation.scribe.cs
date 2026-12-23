using StrataLint.Engine;
using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Partitions;

internal sealed class MercaSchmidtLambertInverseRefutationDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Combinatorics/Partitions/MercaSchmidtLambertInverseRefutation";
    private const string Digest = "The printed degenerate Lambert-series inverse formula fails at row 58 and column 1.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Algebra/mercaschmidt2020factorization");
    private static readonly Formula N = F.Id("n"), K = F.Id("k"), I = F.Id("i"), M = F.Id("m");
    private static readonly Formula T = F.Id("t");
    private static readonly Formula Naturals = Seq(Mathbb, Grp(F.Id("N")));
    private static readonly Formula Claim = F.Id("C");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        Digest, H("Merca–Schmidt's degenerate Lambert-series inverse"), Blocks(
            Paragraph(Text("Remark 2.7, equation (5), and Schmidt's Conjecture 2.26, equation (10), give the same "
                + "unweighted inverse-entry formula. Each positive input index k contributes the monomial of degree k "
                + "divided by one minus the monomial of degree 2k+1. The Euler product multiplies this series. "
                + "[Merca–Schmidt, arXiv:1712.00611v1, pp. 8–9](https://arxiv.org/pdf/1712.00611v1#page=8) · "
                + "[Schmidt, arXiv:2209.12287v1, printed p. 31](https://arxiv.org/pdf/2209.12287v1#page=48)")),
            Definition("partitionNumber", "Ordinary partitions",
                Call("p", T),
                "For nonnegative integer t, p(t) counts all ordinary partitions of t, including the empty partition "
                + "at t = 0. At strictly negative integers it is zero."),
            Definition("generatingMatrix", "The leading factorization matrix",
                Call("S", N),
                "The generating matrix of size n has integer entries. Its one-based row r and column k give the "
                + "coefficient at degree r in the Euler product times q^k times the geometric series of step 2k+1. "
                + "The finite Euler product through factor n and the geometric sum through power n suffice. "
                + "Lean proves the coefficient is zero if r < k and is independent of the cutoff once it reaches r−k. "
                + "The diagonal is one. Lean's indices r−1 and k−1 refer to these same entries."),
            Definition("firstSum", "The subtracted sum",
                Equal(Call("U", F.Id("p"), N, K), SumOver(I, Call("Icc", D(1), N),
                    Call("firstTerm", F.Id("p"), N, K, I))),
                "The interval Icc includes both endpoints. For an integer-valued function p, the term at i is p((n−i)/(2i+1)−k) when "
                + "n is congruent to i modulo 2i+1. All other terms are zero."),
            Definition("secondSum", "The added double sum",
                Equal(Call("V", F.Id("p"), N, K), SumOver(M, Call("Icc", D(2), N),
                    SumOver(I, Call("Icc", D(1), N), Call("secondTerm", F.Id("p"), N, K, M, I)))),
                "For an integer-valued function p, put a = p(m+1) and b = p(m−1). The term at (m,i) is p((n−ai−b)/(a(2i+1))−k) "
                + "when n is congruent to ai+b modulo a(2i+1). All other terms are zero. "
                + "Both quotients in the printed sums are evaluated on their congruence classes, using signed "
                + "integer arithmetic and the zero extension of p."),
            Definition("conjecturedEntry", "The printed right-hand side",
                Equal(Call("R", N, K), Add(Sub(Call("p", Sub(N, K)), Call("U", F.Id("p"), N, K)), Call("V", F.Id("p"), N, K))),
                "Here p is the ordinary partition number, used in both sums and in p(n−k)."),
            Definition("conjecture", "The original universal assertion",
                new Formula.Logic(Claim, FormulaLogicOperator.Iff,
                    All("n", Naturals, All("k", Naturals, new Formula.Logic(
                        new Formula.Logic(Le(D(1), K), FormulaLogicOperator.And, Le(K, N)),
                        FormulaLogicOperator.Implies, Equal(Call("inverseEntry", N, K), Call("R", N, K)))))),
                "The notation inverseEntry(n,k) denotes the entry in row n and column k of the inverse of the "
                + "leading n by n matrix for each positive n and 1 ≤ k ≤ n. This equals the entry of the original triangular inverse because leading "
                + "blocks recover the first n inputs independently of all later inputs."),
            Describe.Lean(DescribeId.Create("merca-schmidt-lambert-inverse-refuted"),
                DeclarationHandle.Create(Gid + ".result"), H("The entry in row 58 and column 1"),
                StatementSource.FromAuthor(Disp(new Formula.Not(Claim))), AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Lean verifies that the determinant of the leading block is one. It checks the "
                        + "product of the 58 by 58 forward matrix with the candidate first column against the "
                        + "first coordinate vector, entry by entry. Multiplication by the inverse then identifies "
                        + "the candidate as its actual first column, whose last entry is 613,767.")),
                    Paragraph(Text("The partition recurrence removes one occurrence of the largest allowed part. "
                        + "Lean relates the computed table to ordinary partition cardinalities and proves that "
                        + "every partition query in the two sums lies within the checked range or is negative. "
                        + "The resulting counts give 614,154 − 396 + 8 = 613,766.")),
                    Paragraph(Text("Merca and Schmidt already list row 58 in their weighted correction. Their "
                        + "earlier theorems supply the divisor-convolution mechanism used in the written proof. "
                        + "That proof also derives the all-entry odd-divisor Möbius formula and evaluates the "
                        + "weighted correction. The Lean result concerns the two printed unweighted assertions. "
                        + "[Written proof and credit](https://github.com/the-omega-institute/trureturing/issues/37525#issuecomment-7310752038) · "
                        + "[Problem dossier](../../../../../Problems/merca-schmidt-degenerate-lambert-inverse.md)"))),
                DescribeRole.Theorem)),
        anchors: [Anchor.ParseCanonical("lit/mercaschmidt2020factorization")]));

    private static DocumentBlock Definition(string declaration, string title, Formula formula, string narrative) =>
        Describe.Lean(DescribeId.Create("merca-schmidt-" + declaration.ToLowerInvariant()),
            DeclarationHandle.Create(Gid + "." + declaration), H(title), StatementSource.FromAuthor(Disp(formula)),
            AssessedProvenance.FromLiterature(Source), Blocks(Paragraph(Text(narrative))), DescribeRole.Definition);

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id(name))), [.. args]);

    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);

    private static Formula SumOver(Formula index, Formula domain, Formula body) =>
        Seq(new Formula.Subscript(Sum, Seq(index, Sp, InMacro, Sp, domain)), Sp, body);

    private static Formula Sub(Formula left, Formula right) =>
        new Formula.Binary(left, FormulaBinaryOperator.Subtract, right);

    private static Formula Le(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);
}
