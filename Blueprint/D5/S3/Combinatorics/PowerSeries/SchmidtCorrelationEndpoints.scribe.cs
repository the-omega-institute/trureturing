using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.PowerSeries;

internal sealed class SchmidtCorrelationEndpointsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/PowerSeries/SchmidtCorrelationEndpoints.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Algebra/schmidt2022factorization");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Finite correlation endpoints for a nonnegative unit lower triangular kernel.",
        H("Finite correlation endpoints in Schmidt's Question 5.86"), Blocks(
            Paragraph(Text("Schmidt, Factorization Theorems and Canonical Representations for Generating "
                + "Functions of Special Sums, arXiv:2209.12287v1, Section 5.1, Notation 5.85, "
                + "Equation (1) and Question 5.86, printed pages 79–80 (PDF pages 96–97). "
                + "Use the fixed kernel D = I + 2 E₂₁ in the printed one-based coordinates.")),
            Node("kernel", "The one-entry perturbation",
                "For each ring R and a in R, kernel(a) is the matrix on natural row and column indices "
                + "given by the identity plus the matrix supported at (1, 0) with entry a. "
                + "The first row and column of this matrix have index zero."),
            Node("leading", "Leading square blocks",
                "For every type R, matrix M on the natural indices with entries in R, and natural N, "
                + "leading(M, N) restricts both indices to Fin N through the value maps."),
            Node("leading_inverse", "The two-sided inverse", "Over every ring and for every N, "
                + "leading(kernel(2), N) times leading(kernel(-2), N) is the identity in both orders. "
                + "The single off-diagonal matrix squares to zero when the entry lies in the block. "
                + "For N at most one both restrictions are identities.", DescribeRole.Theorem),
            Node("kernel_nonneg_unit_triangular", "The kernel satisfies the triangular domain",
                "Over the integers, every entry of kernel(2) is nonnegative and every diagonal entry is one. "
                + "At every pair i < j, both kernel(2) and kernel(-2) have entry zero.",
                DescribeRole.Theorem),
            Node("paperDenominator", "The one-based denominator",
                "For each real formal series C and natural n, put cₖ = [qᵏ]C and write A(n,k) "
                + "for kernel(-2) at (n - 1, k - 1), using natural subtraction. The denominator is "
                + "n times the square root of the product of the sum of cₖ² and the sum of A(n,k)², "
                + "each summed over 1 ≤ k ≤ n. This is defined at n = 0 as well."),
            Node("paperRow", "The one-based row",
                "For each real formal series C and natural n with nonzero paperDenominator(C,n), "
                + "take the sum of the separate absolute values |cₖ A(n,k)| for 1 ≤ k ≤ n "
                + "and divide by paperDenominator(C,n)."),
            Node("PaperFiniteValue", "Finite values of the printed statistic",
                "For every real formal series C and real x, PaperFiniteValue(C,x) holds exactly when "
                + "there is a proof of nonzero denominator for every positive row and the partial sums "
                + "of those rows, from row 1 to row N, tend to x as the natural number N tends to infinity. "
                + "All positive-row denominators are nonzero exactly when c₁ is nonzero. The first row has prefix "
                + "energy c₁², and every later prefix contains that term. The visualization code gives "
                + "zero-prefix rows its own convention. The theorem uses the quotient printed in Equation (1)."),
            Node("threshold", "The lower endpoint",
                "The real threshold is one plus the reciprocal of twice the square root of five.",
                formula: Rel(V("L"), Eq, Seq(D(1), Plus, Frac, Grp(D(1)),
                    Grp(D(2), Sqrt, Grp(D(5)))))),
            Node("Endpoint", "The endpoint condition",
                "For every subset V of the reals, Endpoint(V) means that every member is strictly above "
                + "the threshold L, L is a greatest lower bound, the real infimum is L, for every real x "
                + "there is a member y strictly above x, and V has neither a least nor a greatest element.",
                formula: EndpointFormula()),
            Node("question_5_86_original", "Neither coefficient class attains an extremum",
                "The first set comprises real finite values arising from rational formal power series "
                + "with nonzero constant coefficient. The second uses integer formal power series "
                + "with constant coefficient one. The maps embed the coefficients in the reals. "
                + "Both sets satisfy all six endpoint clauses. Writing a = |c₁| and b = |c₂|, "
                + "the first row contributes one and the second contributes "
                + "(2a+b)/(2 sqrt(5) sqrt(a²+b²)). The squared difference 3a²+4ab is positive. "
                + "The integer polynomials 1+q+Tq² have finite values squeezed to L, with error at most "
                + "1/(sqrt(5) T) for T > 0. For any admissible polynomial of degree at most N, rows with "
                + "n > max(N, 2) vanish because the inverse has only its diagonal in those rows. "
                + "For N ≥ 3, take the polynomials with constant coefficient one and coefficients 2^(k-1) "
                + "for 1 ≤ k ≤ N. Their rows after N vanish, and each row 3 ≤ n ≤ N contributes at "
                + "least sqrt(3)/(2n). Harmonic divergence gives unbounded finite "
                + "values. The Lambert divisor kernel in Section 5.2 is a separate optimization problem.",
                DescribeRole.Theorem, ResultFormula(),
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("schmidt-2022-correlation-extrema-question-5-86"),
                    ResolutionKind.Proved)))));

    private static DocumentBlock Node(string name, string title, string prose,
        DescribeRole role = DescribeRole.Definition, Formula? formula = null,
        OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create("schmidt-correlation-" + name.ToLowerInvariant().Replace('_', '-')),
            DeclarationHandle.Create(Prefix + name), H(title),
            formula is null ? StatementSource.WithoutFormula() : StatementSource.FromAuthor(Disp(formula)),
            AssessedProvenance.FromRepo(Source), Blocks(Paragraph(Text(prose))), role, resolution);

    private static Formula V(string id) => F.Id(id);
    private static Formula Field(string id) => Seq(Mathbb, Grp(V(id)));
    private static Formula Call(string name, params Formula[] args) =>
        new Formula.Apply(Seq(Operatorname, Grp(V(name))), [.. args]);
    private static Formula Rel(Formula left, Formula relation, Formula right) =>
        Seq(left, Sp, relation, Sp, right);
    private static Formula Parens(Formula f) => Seq(Open, f, Close);
    private static Formula Quantify(Formula quantifier, Formula variable, Formula type, Formula body) =>
        Seq(quantifier, Sp, variable, Colon, Sp, type, Comma, Sp, Parens(body));
    private static Formula And(Formula left, Formula right) => Rel(Parens(left), Land, Parens(right));
    private static Formula Greater(Formula x, Formula y) =>
        new Formula.Relation(x, FormulaRelationOperator.GreaterThan, y);
    private static Formula Member(Formula x, Formula v) => Rel(x, InMacro, v);
    private static Formula EndpointFormula()
    {
        var set = V("V");
        var x = V("x");
        var y = V("y");
        var reals = Field("R");
        var threshold = V("L");
        var above = Quantify(Forall, x, reals, Rel(Member(x, set), Implies, Greater(x, threshold)));
        var unbounded = Quantify(Forall, x, reals,
            Quantify(Exists, y, reals, And(Member(y, set), Greater(y, x))));
        var noLeast = Seq(Neg, Sp, Quantify(Exists, x, reals, Call("IsLeast", set, x)));
        var noGreatest = Seq(Neg, Sp, Quantify(Exists, x, reals, Call("IsGreatest", set, x)));
        var condition = And(above, And(Call("IsGLB", set, threshold),
            And(Rel(Call("sInf", set), Eq, threshold), And(unbounded, And(noLeast, noGreatest)))));
        return Quantify(Forall, set, Call("Set", reals), Rel(Call("Endpoint", set), Iff, condition));
    }

    private static Formula Values(string field, Formula constantRelation, Formula constant)
    {
        var c = V("C");
        var x = V("x");
        var condition = Quantify(Exists, c, Call("PowerSeries", Field(field)),
            And(Rel(Call("constantCoeff", c), constantRelation, constant),
                Call("PaperFiniteValue", Call("map", Field(field), Field("R"), c), x)));
        return Seq(OpenBrace, x, Colon, Sp, Field("R"), Sp, Mid, Sp, condition, CloseBrace);
    }

    private static Formula ResultFormula() =>
        And(Call("Endpoint", Values("Q", Neq, D(0))), Call("Endpoint", Values("Z", Eq, D(1))));
}
