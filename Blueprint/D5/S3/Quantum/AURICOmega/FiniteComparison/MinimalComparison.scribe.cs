using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.AURICOmega.FiniteComparison;

internal sealed class MinimalComparisonDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/AURICOmega/FiniteComparison/MinimalComparison";

    public DocumentDefinition Create()
    {
        Formula k = F.Id("K"), p = F.Id("P"), op = F.Id("op"), m = F.Id("m"), n = F.Id("n"), g = F.Id("g"), h = F.Id("h"), l = F.Id("l"), y = F.Id("y");
        Formula f = F.Id("f"), points = Eq(C("card", F.Id("X")), n), inverse = Pow(g, Neg(D(1)));
        return DocumentDefinition.Create(ScribeNode.Create(
            "A finite noncommutative heap has at least six points, and a symmetric translation-invariant rational kernel on it that separates points and has a nonzero row sum has rank at least five. Among kernels with nonnegative values that are one exactly at equal points and zero at some pair, only a third of the number of common values of the permutations of three letters attains both bounds.",
            H("The least rank and the least number of points of a finite comparison"),
            Blocks(
                Paragraph(Text("Sets are types X, Operations are the operations op that give a point of X for three points of X, and Kernels are the functions K that give a rational number for two points of X. Points are the elements of X, and card(X) = n says that they are numbered by the numbers below n. Heap(op) says that op(x, x, z) = z, op(x, z, z) = x and op(op(x, y, z), u, v) = op(x, y, op(z, u, v)). Asymmetric(op) says that op(x, y, z) differs from op(z, y, x) for some points.")),
                Paragraph(Text("Separating(op, K) says that K is symmetric, that K(x, y) = K(x, x) only for x = y, and that K does not change when both arguments are replaced by op(x, u, v) and op(y, u, v) or by op(u, v, x) and op(u, v, y). The number total(K, y) is the sum of K(x, y) over all points x.")),
                Paragraph(Text("Laws(op, K) collects Heap(op), Asymmetric(op) and the following conditions on K: it is symmetric, unchanged by the same replacements, equal to 1 exactly at equal points, nowhere negative, and equal to 0 at some pair of points. PositiveLaws(op, K) adds that every sum of c(i) c(j) K(x(i), x(j)) over finitely many points x(i) with rational weights c(i) is nonnegative.")),
                Paragraph(Text("Factors(K, m) says that K(x, y) is a sum of m products of a rational function of x and a rational function of y. The least such m is the rank of K. For permutations g and h of three letters, P(g, h) is a third of the number of letters at which g and h have the same value, and g⁻¹h is the permutation that applies h first. The mathematics belongs to OmegaMath, and the theorems below apply its proofs.")),
                Law("three-letter-comparison", "three_letter_comparison", "The permutations of three letters",
                    And(C("PositiveLaws", C("product", F.Id("S3")), p),
                        All("S3", ["g", "h"], Eq(C("P", g, h), C("P", F.Id("id"), Times(inverse, h)))),
                        All("N", ["m"], Same(C("Factors", p, m), Le(D(5), m)))),
                    "The operation product(S3) sends g, h and l to g h⁻¹ l. The second clause gives the kernel as a third of the number of letters fixed by g⁻¹h. The third clause says that the rank is five.",
                    "The clauses are Omega.FiniteHeap.Perm.comparison, agreements_eq_fixed and factorsThrough_iff."),
                Law("finite-comparison-rank", "comparison_rank_ge_five", "The rank is at least five",
                    All("Sets", ["X"], All("Operations", ["op"], All("Kernels", ["K"], All("N", ["n", "m"],
                        If(And(points, C("Factors", k, m)), And(
                            If(And(C("Heap", op), C("Asymmetric", op), C("Separating", op, k),
                                Some("Points", ["y"], Ne(C("total", k, y), D(0)))), Le(D(5), m)),
                            If(C("Laws", op, k), Le(D(5), m)))))))),
                    "The first clause does not use the value zero, and it needs one row sum different from zero. This condition cannot be dropped: Omega.FiniteHeap.Perm.nonneg_necessary_for_rank gives a kernel with rank at most four that satisfies the other conditions and takes negative values.",
                    "In the second clause no value is negative and K(y, y) = 1, so every row sum is at least one. Positive semidefiniteness is not assumed in either clause.",
                    "The clauses are Omega.FiniteHeap.five_le_rank for the group at a base point, with Omega.FiniteHeap.InvariantKernel.row_sum, and Omega.FiniteHeap.Comparison.five_le."),
                Law("finite-comparison-points", "comparison_points_ge_six", "There are at least six points",
                    All("Sets", ["X"], All("Operations", ["op"], All("N", ["n"],
                        If(And(C("Heap", op), C("Asymmetric", op), points), Le(D(6), n))))),
                    "The bound needs only the heap laws and three points at which the operation is not symmetric in its outer arguments. No kernel is used.",
                    "This is Omega.FiniteHeap.GroupLaws.six_le for the group at a base point."),
                Law("minimal-comparison-uniqueness", "minimal_comparison_unique", "Both bounds are attained together by one comparison only",
                    All("Sets", ["X"], All("Operations", ["op"], All("Kernels", ["K"], All("N", ["n"],
                        If(And(C("Laws", op, k), points, Le(n, D(6)), C("Factors", k, D(5))),
                        Some("Maps", ["f"], And(C("Bijective", f),
                            All("S3", ["g", "h", "l"], Eq(At(f, Times(g, Pow(h, Neg(D(1))), l)), C("op", At(f, g), At(f, h), At(f, l)))),
                            All("S3", ["g", "h"], Eq(C("K", At(f, g), At(f, h)), C("P", g, h)))))))))),
                    "Maps are the maps f from the six permutations to X. By the two bounds, a comparison that satisfies the assumptions has exactly six points and a kernel of rank exactly five.",
                    "This is Omega.FiniteHeap.Comparison.exists_isomorphism."))));
    }

    private static Formula C(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
    private static Formula At(Formula function, params Formula[] arguments) => new Formula.Apply(function, [.. arguments]);
    private static Formula Rel(Formula left, FormulaRelationOperator relation, Formula right) =>
        new Formula.Relation(left, relation, right);
    private static Formula Eq(Formula left, Formula right) => Rel(left, FormulaRelationOperator.Equal, right);
    private static Formula Ne(Formula left, Formula right) => Rel(left, FormulaRelationOperator.NotEqual, right);
    private static Formula Le(Formula left, Formula right) => Rel(left, FormulaRelationOperator.LessThanOrEqual, right);
    private static Formula And(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Logic(left, FormulaLogicOperator.And, right));
    private static Formula If(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Implies, right);
    private static Formula Same(Formula left, Formula right) => new Formula.Logic(left, FormulaLogicOperator.Iff, right);
    private static Formula Times(Formula first, params Formula[] rest) =>
        rest.Aggregate(first, (left, right) => new Formula.Binary(left, FormulaBinaryOperator.Multiply, right));
    private static Formula Neg(Formula body) => new Formula.Negate(body);
    private static Formula Pow(Formula body, Formula exponent) => new Formula.Power(body, exponent);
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
