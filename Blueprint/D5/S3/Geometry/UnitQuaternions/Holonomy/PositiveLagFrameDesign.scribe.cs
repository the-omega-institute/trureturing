using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions.Holonomy;

internal sealed class PositiveLagFrameDesignDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/UnitQuaternions/Holonomy/PositiveLagFrameDesign.";
    private static readonly LibraryNoteRef Manuscript = LibraryNoteRef.Create("D5/L/ContinuousObservables/auriclexa2026positivelags");

    private static Formula All(string name, Formula domain, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), domain, body);

    private static Formula Le(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);

    private static Formula Mass(Formula n) => Equal(
        F.Seq(F.Sum, F.Underscore, F.Grp(F.Id("k"), F.Eq, F.D(0)), F.Caret, F.Grp(n),
            F.Sp, new Formula.Subscript(Id("a"), Id("k"))),
        Num(1));

    private static Formula NonnegativeScore() =>
        All("y", F.Seq(F.Mathbb, F.Grp(F.Id("R"))), Le(Num(0), Call("A", Id("y"))));

    private static Formula OriginFloor()
    {
        Formula n = Id("n");
        Formula origin = Call("a", Num(0));
        Formula floor = new Formula.Fraction(Num(1), Add(n, Num(1)));
        return new Formula.Logic(
            new Formula.Logic(Mass(n), FormulaLogicOperator.And, NonnegativeScore()),
            FormulaLogicOperator.Implies, Le(floor, origin));
    }

    private static Formula OriginEquality()
    {
        Formula n = Id("n"), k = Id("k");
        Formula exposureCount = Add(n, Num(1));
        Formula origin = Equal(Call("a", Num(0)), new Formula.Fraction(Num(1), exposureCount));
        Formula positive = new Formula.Relation(Num(0), FormulaRelationOperator.LessThan, n);
        Formula premises = new Formula.Logic(new Formula.Logic(positive, FormulaLogicOperator.And, Mass(n)),
            FormulaLogicOperator.And, origin);
        Formula weight = Equal(new Formula.Subscript(Id("a"), k),
            new Formula.Fraction(Multiply(Num(2), Subtract(exposureCount, k)),
                new Formula.Power(exposureCount, Num(2))));
        Formula range = new Formula.Logic(Le(Num(1), k), FormulaLogicOperator.And, Le(k, n));
        Formula allWeights = All("k", F.Seq(F.Mathbb, F.Grp(F.Id("N"))),
            new Formula.Logic(range, FormulaLogicOperator.Implies, weight));
        return new Formula.Logic(premises, FormulaLogicOperator.Implies,
            new Formula.Logic(NonnegativeScore(), FormulaLogicOperator.Iff, allWeights));
    }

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
                StatementSource.FromAuthor(F.Disp(OriginFloor())),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The score sums the products of the weights a(k) and cos(k times the phase) "
                    + "from k=0 through n. The weights add to one and the score is nonnegative at every phase. "
                    + "When n is positive, the n nonidentity roots of unity give each "
                    + "positive harmonic mean minus one over n. Averaging gives the bound. When n is zero, the whole mass is at the origin."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("common-lift-origin-equality"),
                DeclarationHandle.Create(Module + "common_lift_origin_equality"),
                H("The unique weights that attain the origin bound"),
                StatementSource.FromAuthor(F.Disp(OriginEquality())),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Let n be positive and assume the weight sum is one and the origin weight is 1/(n+1). "
                    + "The cosine score is nonnegative at every phase exactly when a(k) equals "
                    + "2(n+1-k)/(n+1)^2 for every k from 1 through n. "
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
                    + "the counts are 8, 14, 12, 10, 8, 6, 4, and 2.")),
                    Paragraph(Text("[Chinese manuscript](https://github.com/the-omega-institute/trureturing-books/blob/550c329ac983ec3de18efa7090db6e02e5d8e243/books/omega-unification/zh/ch03-s04-s06-periodic-probes-and-rotation-axes.md?plain=1#L185) · "
                        + "[English manuscript](https://github.com/the-omega-institute/trureturing-books/blob/550c329ac983ec3de18efa7090db6e02e5d8e243/books/omega-unification/en/ch03-s04-s06-periodic-probes-and-rotation-axes.md?plain=1#L185) · "
                        + "[Formalization request](https://github.com/the-omega-institute/trureturing-requests/issues/1556)"))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("common-lift-eight-exposures-attain"),
                DeclarationHandle.Create(Module + "eight_exposure_schedule_attains"),
                H("The eight-reading address schedule attains the sharp origin weight"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Give each ordered address equal probability and place its mass at the reading indexed by the absolute difference. "
                    + "The exposure weights sum to one. The cosine score is nonnegative at every real phase, and the origin receives one eighth of the mass."))),
                DescribeRole.Theorem),
            Paragraph(Text("[Chinese manuscript](https://github.com/the-omega-institute/trureturing-books/blob/abd4c37c2a4343e2aabe005f6f38c705138461e4/books/omega-unification/zh/appendix-g-octant-path-clock-readouts.md?plain=1#L143) · "
                + "[English manuscript](https://github.com/the-omega-institute/trureturing-books/blob/abd4c37c2a4343e2aabe005f6f38c705138461e4/books/omega-unification/en/appendix-g-octant-path-clock-readouts.md?plain=1#L143) · "
                + "[Original proof](https://github.com/the-omega-institute/trureturing-requests/issues/1616#issuecomment-7437418946)")))));
}
