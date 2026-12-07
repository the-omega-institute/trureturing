using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.PowerSeries.GeometricSum;

internal sealed class GeometricSumApproximationDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Analytic/PowerSeries/GeometricSum/Approximation";
    private static readonly LibraryNoteRef Ordinary =
        LibraryNoteRef.Create("D5/L/Analysis/vellaisamyupadhye2009cnb");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Signed approximation of geometric counts.", H("Signed approximation of geometric counts"), Blocks(
            Row("Series", "Real power series",
                "The coefficient at a natural count is a real mass. Products use the Cauchy convolution on natural counts.", DescribeRole.Definition),
            Row("geom", "Geometric series",
                "The coefficient at n is y raised to n.", DescribeRole.Definition),
            Row("geomLaw", "Geometric count law",
                "The mass at n is (1-y)y^n for counts n starting at zero.", DescribeRole.Definition),
            Row("countLaw", "Sum of independent geometric counts",
                "The finite product of the geometric-law series over Fin c is convolution of the count masses.", DescribeRole.Definition),
            Row("nb", "Negative-binomial count law",
                "Raise the geometric count law with continuation probability w to the cth power. At positive shape c its nth coefficient is choose(n+c-1,n)(1-w)^c w^n.", DescribeRole.Definition),
            Row("shiftedNB", "Shift by two counts",
                "Multiply the series for shape c+2 by X squared. The masses at zero and one are zero and the mass at n+2 is the nth coefficient of the unshifted series.", DescribeRole.Definition),
            Row("mean", "Arithmetic continuation probability",
                "The sum of the continuation probabilities divided by c. The bounds use positive c.", DescribeRole.Definition),
            Row("spread", "Absolute spread moment",
                "S_r is the sum over Fin c of abs(y_j-w) raised to the natural power r.", DescribeRole.Definition),
            Row("mass", "Total signed mass",
                "The unordered sum of real coefficients over the natural counts.", DescribeRole.Definition),
            Row("absolutelySummable", "Absolute summability",
                "The sequence of absolute coefficient values is summable.", DescribeRole.Definition),
            Row("tv", "Signed total variation",
                "The sum of absolute coefficient differences divided by two.", DescribeRole.Definition),
            Row("correction", "Signed shifted negative-binomial correction",
                "Write P for nb(c,w) and T for shiftedNB(c,w). The correction is S_2(T-P)/(2(1-w)^2).", DescribeRole.Definition),
            Row("geom_eq_rescale", "Scaling geometric coefficients",
                "For any real y, the geometric series is the rescaling of the all-ones series by y.", DescribeRole.Theorem),
            Row("geomLaw_probability", "Normalization of a geometric law",
                "For 0 <= y < 1 the coefficients are absolutely summable, have total mass one, and are nonnegative at every natural index.", DescribeRole.Theorem),
            Row("countLaw_probability", "Normalization of the independent sum",
                "For every c and all continuation probabilities in [0,1), the convolution coefficients are absolutely summable, have mass one, and are nonnegative.", DescribeRole.Theorem),
            Row("nb_probability", "Normalization of the negative binomial",
                "For every natural c and 0 <= w < 1 the coefficients are absolutely summable, have mass one, and are nonnegative.", DescribeRole.Theorem),
            Row("shiftedNB_probability", "Normalization after the shift",
                "For every natural c and 0 <= w < 1 the shifted coefficients are absolutely summable, have mass one, and are nonnegative.", DescribeRole.Theorem),
            Row("mean_nonneg", "Nonnegative arithmetic mean",
                "A finite family of nonnegative real entries has a nonnegative arithmetic mean.", DescribeRole.Theorem),
            Row("summable_coeff", "Convergence of the signed sum",
                "Absolute summability implies summability of the coefficient sequence.", DescribeRole.Theorem),
            Row("abs_sub", "Subtracting signed series",
                "The difference of two absolutely summable series is absolutely summable.", DescribeRole.Theorem),
            Row("tv_triangle", "Triangle inequality",
                "For three absolutely summable series the direct distance is bounded by the sum of the two distances through the middle series.", DescribeRole.Theorem),
            Row("tv_symm", "Symmetry of the distance",
                "The signed total-variation expression is invariant under interchange of the series.", DescribeRole.Theorem),
            Row("mean_le", "Upper bound on the mean",
                "For a nonempty family, every common upper bound on the entries also bounds the arithmetic mean.", DescribeRole.Theorem),
            Row("maximum", "Greatest continuation probability",
                "For a nonempty family, the maximum is the largest value attained by a member of Fin c.", DescribeRole.Definition),
            Row("max_attained", "Attainment of the maximum",
                "For positive c there is a member of Fin c whose entry equals the maximum.", DescribeRole.Theorem),
            Row("le_maximum", "Each entry is below the maximum",
                "For positive c every entry is at most the maximum.", DescribeRole.Theorem),
            Row("sharperBound", "The cubic and quartic remainder",
                "Write M for the greatest continuation probability. The bound is S_3/(3(1-M)^3) plus S_2^2/(4(1-M)^4).", DescribeRole.Definition),
            Row("corrected_mass", "Normalization of the signed approximation",
                "For arithmetic w in [0,1), P plus the correction is absolutely summable, the correction has mass zero, and P plus the correction has mass one.", DescribeRole.Theorem),
            Row("correction_tv", "Size of the correction",
                "The distance between P plus the correction and P equals S_2/(2(1-w)^2) times the distance between T and P.", DescribeRole.Theorem),
            Row("corrected_bounds", "Uniform and sharper signed bounds",
                "For c >= 1 and every continuation vector in [0,1), the signed distance is bounded by both 9 S_2/(2(1-w)^2) and the cubic and quartic remainder. The underlying expansion through the Jensen-positive exponent and the ordinary arithmetic-target bound also occur in Vellaisamy–Upadhye, equations (2.9)–(2.11) and Theorem 2.2. The coefficient proof here uses the derivative of the normalized quotient to obtain the quadratic truncation error before applying Taylor and convolution bounds.", DescribeRole.Theorem, BoundStatement()))));

    private static DocumentBlock Row(string name, string title, string prose, DescribeRole role,
        Formula? formula = null) =>
        Describe.Lean(DescribeId.Create("geometric-approximation-" + name.Replace("_", "-").ToLowerInvariant()),
            DeclarationHandle.Create(Module + "." + name), H(title),
            formula is null ? StatementSource.WithoutFormula() : StatementSource.FromAuthor(Disp(formula)),
            AssessedProvenance.FromRepo(Ordinary), Blocks(Paragraph(Text(prose))), role);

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
        return All("c", Call("PositiveNat", D(1)),
            All("y", Call("ContinuationVectors", c), Leq(d, Call("min", uniform, b))));
    }

}
