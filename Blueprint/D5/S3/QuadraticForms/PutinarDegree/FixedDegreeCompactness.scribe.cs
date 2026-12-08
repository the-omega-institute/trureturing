using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuadraticForms.PutinarDegree;

internal sealed class FixedDegreeCompactnessDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/QuadraticForms/PutinarDegree/FixedDegreeCompactness.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Algebra/baldikocvara2026conjectures");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Fixed-degree compactness obstruction",
        H("Fixed-degree compactness obstruction"), Blocks(
            Describe.Lean(DescribeId.Create("fixed-degree-compactness-degree-bounded-decomposition-zero-of-tendsto"),
                DeclarationHandle.Create(Prefix + "degree_bounded_decomposition_zero_of_tendsto"),
                H("Closure at zero shift"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every natural cap d and real sequence δₙ converging to zero with δₙ ≤ 1 for all n, if every shifted square product has a globally nonnegative decomposition at cap d, then the zero shift also has one at that cap. The three coefficient polynomials s₀, sₓ, sᵧ are bounded by 3 on the interior grid because both generators are at least 3/4 there. Joint compactness, degree-preserving interpolation and passage to pointwise limits preserve global nonnegativity, the weighted degree caps and the polynomial identity, including caps below two."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("fixed-degree-compactness-obstruction-proposition"),
                DeclarationHandle.Create(Prefix + "FixedDegreeObstruction"),
                H("Local exclusion at every degree cap"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every natural d there exists a real η > 0 such that for every real δ with 0 < δ < η the relaxed weighted degree certificate at cap d is impossible."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("fixed-degree-compactness-fixed-degree-obstruction"),
                DeclarationHandle.Create(Prefix + "fixed_degree_obstruction"),
                H("Fixed-degree exclusion for positive shifts"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every natural cap d there exists η > 0 such that all real 0 < δ < η admit no globally nonnegative decomposition of the shifted square product with the three full summands of degree at most d. Otherwise shifts can be chosen below 1/(n+1), producing a zero-shift certificate by the closure theorem and contradicting the corner mixed derivative."))),
                DescribeRole.Theorem))));
}
