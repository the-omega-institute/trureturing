using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions.Holonomy;

internal sealed class PositiveLagFrameDesignDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/UnitQuaternions/Holonomy/PositiveLagFrameDesign.";
    private static readonly LibraryNoteRef Manuscript = LibraryNoteRef.Create("D5/L/ContinuousObservables/auriclexa2026positivelags");
    private static readonly Formula ExposureCount = Add(DefinitionDsl.Id("n"), Num(1));
    private static readonly Formula ExposureIndex = DefinitionDsl.Id("k");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Optimal delay distributions for the pooled frame observation.",
        H("Optimal delay distributions for the pooled frame observation"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("positive-lag-square"),
                DeclarationHandle.Create(Module + "triangle_positive_square"),
                H("The triangular cosine law is a nonnegative square"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Manuscript),
                Blocks(Paragraph(Text("For positive n, adding 1/n to the triangular average gives the squared modulus of the sum of the first n+1 phasors, divided by n(n+1)."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("positive-lag-minimax"),
                DeclarationHandle.Create(Module + "triangular_minimax_weights"),
                H("Uniqueness of the minimax distribution"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Manuscript),
                Blocks(Paragraph(Text("For n at least three and nonnegative weights of sum one, the uniform bound 3n/(n-2) over symmetric probability clocks and base delays holds exactly for the triangular distribution. Two-point clocks realize every phase, and double roots at the nonidentity roots of unity fix every coefficient."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("positive-lag-attainment"),
                DeclarationHandle.Create(Module + "minimax_attaining_clock"),
                H("A finite symmetric clock attains the lower bound"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Manuscript),
                Blocks(Paragraph(Text("For n at least three, averaging the nonidentity roots of unity gives all of the first n cosine moments equal to -1/n. The resulting clock gives condition 3n/(n-2) at unit delay for every normalized distribution over those lags."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("positive-lag-degeneracy"),
                DeclarationHandle.Create(Module + "one_or_two_singular"),
                H("One or two sampled lags can be singular"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(Manuscript),
                Blocks(Paragraph(Text("For one or two permitted positive lags every normalized distribution has a symmetric probability clock making the pooled response singular."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("common-lift-origin-floor"),
                DeclarationHandle.Create(Module + "common_lift_origin_floor"),
                H("The least origin weight for equally timed exposures"),
                StatementSource.FromAuthor(Disp(new Formula.Logic(Call("normalizedNonnegativeScore", DefinitionDsl.Id("A")),
                    FormulaLogicOperator.Implies,
                    new Formula.Relation(new Formula.Fraction(Num(1), ExposureCount),
                        FormulaRelationOperator.LessThanOrEqual, Call("a", Num(0)))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A records n equally spaced positive delays and the origin. Its weights add to one, "
                    + "and the cosine score is nonnegative at every phase. The n nonidentity roots of unity give each "
                    + "positive harmonic mean minus one over n. Averaging the nonnegative readings gives the origin bound."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("common-lift-origin-equality"),
                DeclarationHandle.Create(Module + "common_lift_origin_equality"),
                H("The unique weights that attain the origin bound"),
                StatementSource.FromAuthor(Disp(Equal(new Formula.Subscript(DefinitionDsl.Id("a"), ExposureIndex),
                    new Formula.Fraction(Multiply(Num(2), Subtract(ExposureCount, ExposureIndex)),
                        new Formula.Power(ExposureCount, Num(2)))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Let n be positive and assume the weight sum is one and the origin weight is 1/(n+1). "
                    + "The cosine score is nonnegative at every phase exactly when the displayed formula holds for every k from 1 through n. "
                    + "Rescaling the positive-lag weights gives the existing sharp cosine floor. "
                    + "Its double-root argument gives uniqueness, and the phasor square gives nonnegativity. "
                    + "For two positive delays the full record therefore has weights 1/3, 4/9, 2/9."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("common-lift-eight-exposures"),
                DeclarationHandle.Create(Module + "eight_exposure_address_counts"),
                H("Eight exposures from the 64 ordered addresses"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Use each ordered pair of labels from zero through seven once. "
                    + "The absolute difference schedules the reading. From difference zero through seven, "
                    + "the counts are 8, 14, 12, 10, 8, 6, 4, 2. Dividing by 64 gives the bound-attaining weights.")),
                    Paragraph(Text("[Chinese manuscript](https://github.com/the-omega-institute/trureturing-books/blob/550c329ac983ec3de18efa7090db6e02e5d8e243/books/omega-unification/zh/ch03-s04-s06-periodic-probes-and-rotation-axes.md?plain=1#L177) · "
                        + "[English manuscript](https://github.com/the-omega-institute/trureturing-books/blob/550c329ac983ec3de18efa7090db6e02e5d8e243/books/omega-unification/en/ch03-s04-s06-periodic-probes-and-rotation-axes.md?plain=1#L177) · "
                        + "[Formalization request](https://github.com/the-omega-institute/trureturing-requests/issues/1556)"))),
                DescribeRole.Theorem),
            Paragraph(Text("[Chinese manuscript](https://github.com/the-omega-institute/trureturing-books/blob/abd4c37c2a4343e2aabe005f6f38c705138461e4/books/omega-unification/zh/appendix-g-octant-path-clock-readouts.md?plain=1#L143) · "
                + "[English manuscript](https://github.com/the-omega-institute/trureturing-books/blob/abd4c37c2a4343e2aabe005f6f38c705138461e4/books/omega-unification/en/appendix-g-octant-path-clock-readouts.md?plain=1#L143) · "
                + "[Original proof](https://github.com/the-omega-institute/trureturing-requests/issues/1616#issuecomment-7437418946)")))));
}
