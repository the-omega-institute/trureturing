using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.PowerSeries.GeometricSum;

internal sealed class GeometricSumCorrectionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analytic/PowerSeries/GeometricSum/Correction";
    private static readonly LibraryNoteRef Question =
        LibraryNoteRef.Create("D5/L/Analysis/desalvo2026negativestein");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "DeSalvo’s second-order signed bound.", H("DeSalvo’s second-order signed bound"), Blocks(
            Row("crossingInequality", "Tail threshold condition",
                "For a count n the condition is n >= 2 and c(c+1)w^2 <= n(n-1)(1-w)^2.", DescribeRole.Definition),
            Row("crossing", "First count satisfying the threshold",
                "For real w < 1, the natural minimum satisfying the threshold exists. The ratio and sign calculations use c >= 1 and 0 < w < 1.", DescribeRole.Definition),
            Row("tailMass", "Tail mass",
                "At a natural cutoff m, sum the coefficients at all counts n+m with n natural.", DescribeRole.Definition),
            Row("leadingCoefficient", "Ordinary-distance coefficient",
                "Subtract the tail mass of P from the tail mass of T at the first threshold and divide by 2(1-w)^2. The ratio T_n/P_n is n(n-1)(1-w)^2/(c(c+1)w^2) on the source parameter domain. A tie contributes zero to the signed difference.", DescribeRole.Definition),
            Row("leading_error", "Positive coefficient and quantitative ordinary-distance error",
                "For c >= 1 and continuation probabilities strictly between zero and one, their arithmetic mean is positive and the leading coefficient is positive. The absolute error of the ordinary total variation after subtracting S_2 times the leading coefficient is at most the cubic and quartic remainder.", DescribeRole.Theorem),
            Row("maxDeviation", "Maximum absolute deviation",
                "For a nonempty parameter family, take the maximum of abs(y_j-w) over Fin c.", DescribeRole.Definition),
            Row("leading_limit", "Leading coefficient along fixed-mean families",
                "Fix c >= 2 and w < 1. Along any filter of continuation vectors eventually inside the open interval, with arithmetic mean w and S_2 > 0, convergence of the maximum absolute deviation to zero implies that the ordinary distance divided by S_2 tends to the displayed leading coefficient. The eventual positive coordinates and fixed mean supply pointwise mean positivity.", DescribeRole.Theorem),
            Row("claim", "Exact registered pointwise claim",
                "For c >= 1 and every continuation vector in the open unit interval, the arithmetic mean is below one, the signed distance satisfies both bounds, and the positive leading coefficient gives the stated ordinary-distance error.", DescribeRole.Definition, BoundStatement()),
            Row("result", "Signed correction for DeSalvo’s Open Problem 2",
                "The arithmetic continuation probability is the parameter in the published question. The registered signed correction and both bounds apply also to homogeneous vectors and shape one. The leading statement includes the quantitative ordinary-distance error and coefficient positivity. The source notes identify the ordinary bound of Vellaisamy–Upadhye and its exact parameter correspondence.", DescribeRole.Theorem, BoundStatement(),
                new OpenProblemResolutionClaim(ProblemSlugRef.Create("desalvo-2026-geometric-sum-open-problem-2"),
                    ResolutionKind.Proved)))));

    private static DocumentBlock Row(string name, string title, string prose, DescribeRole role,
        Formula? formula = null, OpenProblemResolutionClaim? resolution = null) =>
        Describe.Lean(DescribeId.Create("geometric-correction-" + name.Replace("_", "-").ToLowerInvariant()),
            DeclarationHandle.Create(Module + "." + name), H(title),
            formula is null ? StatementSource.WithoutFormula() : StatementSource.FromAuthor(Disp(formula)),
            AssessedProvenance.FromRepo(Question), Blocks(Paragraph(Text(prose))), role,
            openProblemResolutionClaim: resolution);

    private static Formula All(string name, Formula type, Formula body) =>
        new Formula.Bind(FormulaQuantifier.ForAll, FormulaIdentifier.Create(name), type, body);

    private static Formula Leq(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);

    private static Formula BoundStatement()
    {
        Formula c = FormulaDsl.Id("c"), y = FormulaDsl.Id("y"), w = Call("mean", y);
        Formula s = Call("spread", y, D(2)), b = Call("B", y);
        Formula p = Call("NB", c, w), a = Add(p, Call("correction", y));
        Formula d = Call("dTV", Call("countLaw", y), a);
        Formula uniform = new Formula.Fraction(Multiply(D(9), s),
            Multiply(D(2), new Formula.Power(Subtract(D(1), w), D(2))));
        Formula k = Call("leadingCoefficient", c, w);
        Formula ordinary = Call("dTV", Call("countLaw", y), p);
        Formula error = new Formula.Absolute(Subtract(ordinary, Multiply(s, k)));
        Formula valid = new Formula.Relation(w, FormulaRelationOperator.LessThan, D(1));
        Formula positive = new Formula.Relation(D(0), FormulaRelationOperator.LessThan, k);
        Formula statement = new Formula.Logic(valid, FormulaLogicOperator.And,
            new Formula.Logic(Leq(d, Call("min", uniform, b)), FormulaLogicOperator.And,
                new Formula.Logic(positive, FormulaLogicOperator.And, Leq(error, b))));
        return All("c", Call("PositiveNat", D(1)),
            All("y", Call("OpenContinuationVectors", c), statement));
    }

}
