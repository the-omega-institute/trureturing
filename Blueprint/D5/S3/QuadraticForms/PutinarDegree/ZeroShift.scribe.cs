using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuadraticForms.PutinarDegree;

internal sealed class ZeroShiftDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/QuadraticForms/PutinarDegree/ZeroShift.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Algebra/baldikocvara2026conjectures");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The unshifted square product obstruction",
        H("The unshifted square product obstruction"), Blocks(
            Describe.Lean(DescribeId.Create("zero-shift-square-poly"),
                DeclarationHandle.Create(Prefix + "SquarePoly"),
                H("Real polynomials on the square"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The carrier is the polynomial ring over ℝ in two variables."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("zero-shift-generator"),
                DeclarationHandle.Create(Prefix + "generator"),
                H("Square generators"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For each of the two indices i, the generator is 1 − Xᵢ²."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("zero-shift-square-shift"),
                DeclarationHandle.Create(Prefix + "squareShift"),
                H("Shifted product"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The polynomial is (1 − X₀²)(1 − X₁²) + δ for real δ."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("zero-shift-globally-nonnegative"),
                DeclarationHandle.Create(Prefix + "GloballyNonnegative"),
                H("Global polynomial nonnegativity"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("An arbitrary real bivariate polynomial is globally nonnegative when it has nonnegative evaluation at every real two-coordinate point."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("zero-shift-has-degree-bounded-decomposition"),
                DeclarationHandle.Create(Prefix + "HasDegreeBoundedDecomposition"),
                H("Relaxed weighted degree certificate"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("There exist three globally nonnegative polynomials s₀, sₓ, sᵧ with shifted product equal to s₀ + sₓgₓ + sᵧgᵧ. The total degrees of all three full summands are at most the natural cap d."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("zero-shift-fixed-degree-obstruction"),
                DeclarationHandle.Create(Prefix + "FixedDegreeObstruction"),
                H("Local exclusion at every degree cap"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every natural d there exists a real η > 0 such that for every real δ with 0 < δ < η the relaxed weighted degree certificate at cap d is impossible."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("zero-shift-has-deriv-at-eval-update"),
                DeclarationHandle.Create(Prefix + "has_deriv_at_eval_update"),
                H("Analytic coordinate derivative of polynomial evaluation"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For a real multivariate polynomial on any index type with decidable equality, vary just coordinate i of a point. At every slice parameter the analytic derivative equals evaluation of the formal i-th partial at the updated point."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("zero-shift-no-square-product-decomposition"),
                DeclarationHandle.Create(Prefix + "no_square_product_decomposition"),
                H("Mixed derivative obstruction"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every three globally nonnegative square polynomials, the unshifted product cannot equal their weighted sum s₀ + sₓgₓ + sᵧgᵧ. Along either open face the unweighted term and the term with the opposite generator vanish. A globally nonnegative polynomial has zero first derivative at a zero. The sliced derivative polynomial vanishes identically on that face, forcing the corresponding mixed derivative at (1,1) to vanish. The left side has mixed derivative 4 there while each right summand has mixed derivative zero."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("zero-shift-no-zero-shift"),
                DeclarationHandle.Create(Prefix + "no_zero_shift"),
                H("No certificate at zero shift"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every natural d the relaxed certificate with shift zero fails by the mixed derivative obstruction."))),
                DescribeRole.Theorem))));
}
