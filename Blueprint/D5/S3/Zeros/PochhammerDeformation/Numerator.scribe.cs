using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Zeros.PochhammerDeformation;

internal sealed class NumeratorDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Zeros/PochhammerDeformation/Numerator.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Generating Numerator Product Preservation",
        H("Generating Numerator Product Preservation"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("numerator-weight"),
                DeclarationHandle.Create(Prefix + "weight"),
                H("Rising Pochhammer weight"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The weight is (a)_k, the evaluation of the ascending Pochhammer polynomial at a."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("numerator-homogeneous"),
                DeclarationHandle.Create(Prefix + "homogeneous"),
                H("Homogenized coefficient sum"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For each k from zero to d, multiply the kth coefficient of q by X^k(1-X)^(d-k) and sum."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("numerator-numerator"),
                DeclarationHandle.Create(Prefix + "numerator"),
                H("Generating numerator"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Apply the homogenized coefficient sum at degree deg f to L_a(f)."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("numerator-strict-negative"),
                DeclarationHandle.Create(Prefix + "StrictNegative"),
                H("Strictly negative complex-root predicate"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Each complex root has zero imaginary part and strictly negative real part."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("numerator-binomial"),
                DeclarationHandle.Create(Prefix + "binomial"),
                H("Real-exponent binomial series"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The formal series (1-X)^(-a) is the binomial series for exponent -a rescaled by -1."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("numerator-weighted-series"),
                DeclarationHandle.Create(Prefix + "weightedSeries"),
                H("Source generating series"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The nth coefficient is f(n) times (a)_n/n!, with one weight per index."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("numerator-numerator-one"),
                DeclarationHandle.Create(Prefix + "numerator_one"),
                H("Value at one"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a>0 and f nonzero, evaluation at one equals (a)_(deg f) times the leading coefficient of f."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("numerator-numerator-ne-zero"),
                DeclarationHandle.Create(Prefix + "numerator_ne_zero"),
                H("Nonzero numerator"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a>0 and f nonzero, the value at one is nonzero by positivity of the rising weight and the leading coefficient condition."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("numerator-numerator-root-iff"),
                DeclarationHandle.Create(Prefix + "numerator_root_iff"),
                H("Fractional linear transport of roots"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a>0, f nonzero and z different from one, z is a root of the numerator exactly when z/(1-z) is a root of the Newton transform."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("numerator-strict-negative-iff"),
                DeclarationHandle.Create(Prefix + "strictNegative_iff"),
                H("Strict negatives and the closed Newton interval"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a>0 and f nonzero, strict negative roots of the numerator are equivalent to the closed interval condition for L_a(f) together with a nonzero numerator value at zero. The endpoint -1 has no finite inverse image."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("numerator-binomial-coeff"),
                DeclarationHandle.Create(Prefix + "binomial_coeff"),
                H("Real binomial coefficients"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For any real a and natural n, the nth coefficient of the formal binomial series is (a)_n/n!."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("numerator-numerator-series"),
                DeclarationHandle.Create(Prefix + "numerator_series"),
                H("Published generating series identity"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a>0 and any f, the source weighted series is the formal product of the constructed numerator and the binomial series of parameter a+deg f. The falling Pochhammer expansion gives this identity coefficientwise."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("numerator-numerator-unique"),
                DeclarationHandle.Create(Prefix + "numerator_unique"),
                H("Uniqueness in the source identity"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a>0, a polynomial satisfies the defining weighted series identity if and only if it equals the constructed numerator. Multiplication by the inverse binomial series cancels the denominator series."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("numerator-numerator-degree-drop"),
                DeclarationHandle.Create(Prefix + "numerator_degree_drop"),
                H("Exact degree loss"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a>0 and f nonzero, the natural degree of the numerator is deg f minus the root multiplicity of -1 in L_a(f). Translation and polynomial reversal account for this change."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("numerator-numerator-zero"),
                DeclarationHandle.Create(Prefix + "numerator_zero"),
                H("Value at zero"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a>0, the numerator value at zero equals f(0), by the constant coefficient of the generating series."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("numerator-open-problem2"),
                DeclarationHandle.Create(Prefix + "openProblem2"),
                H("Karp and Vishnyakova Open Problem 2"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a>0 and nonzero real f and g, let wf, wg and wfg satisfy the source generating series identities with exponents a+deg f, a+deg g and a+deg f+deg g. If every complex root of wf and wg is strictly negative real, then wfg is nonzero and all its complex roots are strictly negative real. Uniqueness identifies the three numerators. The closed Newton interval theorem supplies product preservation and f(0)g(0) is nonzero. This establishes the claim in arXiv:2509.13897v1, Section 2.1, Open Problem 2."))),
                DescribeRole.Theorem,
                openProblemResolutionClaim: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("karp-vishnyakova-2025-open-problem-2"),
                    ResolutionKind.Proved)))));
}
