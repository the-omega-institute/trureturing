using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.QuadraticForms;
internal sealed class LaurentRationalPsdCounterexampleDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "LaurentRationalPsdCounterexample", H("Laurent rational PSD completion counterexample"), Blocks(
            Paragraph(Text("Laurent, Polynomial instances of the positive semidefinite and Euclidean distance matrix completion problems, SIAM Journal on Matrix Analysis and Applications 22 (2000), Section 1.3, asks whether a rational partial matrix admitting a real PSD completion always admits a rational completion. The present literal nine-vertex integer partial matrix refutes this unrestricted entry-completion question. Every unknown entry is forced by exact auxiliary Gram relations and positive semidefinite quadratic tests; the unique real completion exists and requires the positive square root of five. This is a matrix-entry completion theorem, not a fixed-rank or completely positive factorization claim.")),
            Describe.Lean(DescribeId.Create("completion-line"),
                DeclarationHandle.Create("D5/S3/QuadraticForms/LaurentRationalPsdCounterexample.completion_line"),
                H("Every PSD completion is on the literal affine line"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The literal 35 integer restrictions force three auxiliary difference vectors to have zero quadratic form. Positive semidefiniteness makes them genuine kernel vectors. Their coordinate equations fix all ten unknown entries as affine functions of the first missing entry."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("full-parameter"),
                DeclarationHandle.Create("D5/S3/QuadraticForms/LaurentRationalPsdCounterexample.full_parameter"),
                H("PSD forces the irrational parameter"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The first two coordinates and two actual lower plus-pair test vectors yield the two opposite determinant bounds. They force the first missing entry to equal the positive square root of five."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("full-agrees"),
                DeclarationHandle.Create("D5/S3/QuadraticForms/LaurentRationalPsdCounterexample.full_agrees"),
                H("Every point on the line obeys the specified entries"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Finite index inspection proves that every literal prescribed integer position agrees with the full affine matrix."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("full-sqrt-psd"),
                DeclarationHandle.Create("D5/S3/QuadraticForms/LaurentRationalPsdCounterexample.full_sqrt_psd"),
                H("Exact real PSD witness"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The explicit nine-row, four-column real factor gives the full affine matrix at the square root of five, including all auxiliary rows, as an actual Gram."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("unique-psd-completion"),
                DeclarationHandle.Create("D5/S3/QuadraticForms/LaurentRationalPsdCounterexample.unique_psd_completion"),
                H("Unique actual real PSD completion"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The zero-norm kernel equations and exact determinant bounds show that any real positive semidefinite completion equals the specified full matrix at the square root of five."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("exists-psd-completion"),
                DeclarationHandle.Create("D5/S3/QuadraticForms/LaurentRationalPsdCounterexample.exists_psd_completion"),
                H("There exists a real PSD completion"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The explicit factor witness and literal entry agreement furnish the real completion existential."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("no-rational-completion"),
                DeclarationHandle.Create("D5/S3/QuadraticForms/LaurentRationalPsdCounterexample.no_rational_completion"),
                H("No rational PSD completion of any rank"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Casting any rational matrix entrywise into the reals would produce the unique completion, forcing a rational entry to equal the irrational square root of five. No factor width or rank premise is imposed."))), DescribeRole.Theorem)
        )));
}
