using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic;

internal sealed class ChammamCauchyPositivityDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Analytic/ChammamCauchyPositivity.";

    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/Algebra/chammam2026indexofpositivity");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Equality in the low-moment positivity bounds for real Cauchy powers.",
        H("Attainment of the Cauchy positivity bounds"),
        Blocks(
            Paragraph(Text("On printed page 9, Chammam asks “For which functionals is the bound of "
                + "Theorem 3.1 attained?” Section 6 gives the Dirac powers and the symmetric "
                + "two-point powers. The classifications below give necessity in both branches "
                + "and include every asymmetric mean-zero two-point endpoint.")),
            Definition("Functional", "Normalized polynomial functionals",
                "The real linear maps on real polynomials whose value at one is one."),
            Definition("functionalCoeFun", "Evaluation of a normalized functional",
                "A normalized functional acts on a polynomial by its underlying linear map."),
            Definition("moment", "Raw moments", "The moment of order n is the value at Xⁿ."),
            Definition("series", "Ordinary formal moment series",
                "The coefficient of degree n is the raw moment of order n."),
            Definition("dirac", "Dirac functional", "Evaluation at the specified real point."),
            Definition("cauchyPower", "Real Cauchy powers",
                "Substitute the exponent times the formal logarithm of the moment series into "
                + "the formal exponential. The resulting coefficients are the moments of the power."),
            Definition("Positive", "Positivity on polynomial squares",
                "Every real polynomial square has nonnegative value, with zero allowed."),
            Definition("Ip", "Feasible exponents",
                "The set of nonnegative real exponents for which the Cauchy power is positive."),
            Definition("J", "Positivity index",
                "The supremum of the feasible exponents in the extended reals."),
            Definition("bound1", "Printed bound for nonzero mean",
                "Twice the second moment divided by the first moment squared, minus one."),
            Definition("bound2", "Printed bound for zero mean and positive second moment",
                "Twice the fourth moment divided by the second moment squared, minus one, "
                + "minus twice the third moment squared divided by the second moment cubed."),
            Definition("twoPoint", "Mean-zero two-point functional",
                "For b > 0, take the roots r₊ and r₋ of X² − aX − b, given by "
                + "(a ± √(a² + 4b))/2. The masses at r₊ and r₋ are respectively "
                + "−r₋/(r₊ − r₋) and r₊/(r₊ − r₋). Both masses are positive, "
                + "they sum to one, and their weighted mean is zero.", known: false),
            Result("series_cauchyPower", "Moment series of a real Cauchy power",
                "Lemma 2.3 identifies the Cauchy power of any normalized functional at any real "
                + "exponent with the stated formal substitution.", true),
            Result("cauchyPower_mul", "Composition multiplies arbitrary real exponents",
                "The substituted logarithm and exponential cancel by their formal inverse laws. "
                + "Scaling the resulting logarithm twice multiplies the two scalars."),
            Result("continuous_moment_power", "Continuity in the exponent",
                "In degree n only the first n + 1 terms of the formal exponential contribute. "
                + "The result is a polynomial of degree at most n in the exponent."),
            Result("mem_Ip_of_isLUB", "A finite supremum is attained",
                "Each polynomial square imposes one closed inequality on the exponent. "
                + "The intersection with the nonnegative reals is closed and contains zero. "
                + "A real least upper bound belongs to this set."),
            Result("series_twoPoint", "Rational moment series of the two-point functional",
                "The roots give the recurrence uₙ₊₂ = a uₙ₊₁ + b uₙ with u₀ = 1 and u₁ = 0. "
                + "Its series is (1 − at)/(1 − at − bt²)."),
            Result("dirac_power_parameters", "Parameters of Dirac powers",
                "A nonzero Dirac raised to a positive exponent α gives an attaining functional. "
                + "The exponent is recovered as the reciprocal of the first bound B₁, "
                + "and the Dirac point is B₁ times the first moment.", true),
            Result("attains_bound1_iff", "Complete equality classification for nonzero mean",
                "Write s = B₁ > 0. At the attained supremum the square of X − s m₁ has value "
                + "zero. A positive functional that kills q² kills every p q, by varying "
                + "the real scalar in (p + t q)². The moments of the endpoint therefore "
                + "satisfy the first-order recurrence of evaluation at s m₁. Taking its "
                + "Cauchy power with exponent 1/s recovers the original functional."),
            Result("twoPoint_power_parameters", "Parameters of two-point powers",
                "Every positive power of the stated mean-zero two-point functional attains "
                + "the second bound B₂. Recover α = 1/B₂, a = m₃/m₂, and b = B₂ m₂ "
                + "from the moments of the power."),
            Result("attains_bound2_iff", "Complete equality classification for zero mean",
                "Write s = B₂ > 0. The endpoint kills the square of X² − (m₃/m₂)X − s m₂. "
                + "Applying the zero-square implication gives the second-order recurrence "
                + "with initial values 1 and 0 shared by the two-point functional. "
                + "Taking its Cauchy power with exponent 1/s recovers the original functional."),
            Result("bound1_boundary", "Corrected first bound",
                "Each positive feasible exponent is at most B₁ by the linear square certificate. "
                + "The uniform bound is max(0, B₁). For B₁ ≤ 0 only zero is feasible, "
                + "and literal equality with B₁ holds exactly when B₁ = 0."),
            Result("bound2_boundary", "Corrected second bound",
                "Each positive feasible exponent is at most B₂ by the quadratic square certificate. "
                + "The uniform bound is max(0, B₂). For B₂ ≤ 0 only zero is feasible, "
                + "and literal equality with B₂ holds exactly when B₂ = 0."),
            Result("centered_nonpositive_second", "Zero index in the remaining branch",
                "Theorem 3.1(c) gives only exponent zero when the first moment vanishes, "
                + "the second is nonpositive, and the functional differs from evaluation at zero.", true),
            Result("dirac_zero_index", "Infinite index of evaluation at zero",
                "The origin Dirac is fixed by every real Cauchy power. Its feasible set "
                + "is the entire nonnegative ray, as in the introduction.", true),
            Result("result", "Attainment in both branches with canonical parameters",
                "In each branch, equality with the printed bound holds when the bound is zero "
                + "or when it is positive and the functional is the indicated power. The positive "
                + "case uses the parameters recovered directly from the original raw moments.",
                resolution: new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("chammam-2026-cauchy-positivity-attainment"),
                    ResolutionKind.Proved)))));

    private static DocumentBlock Definition(string name, string title, string text,
        bool known = true) => Entry(name, title, text, DescribeRole.Definition, known);

    private static DocumentBlock Result(string name, string title, string text, bool known = false,
        OpenProblemResolutionClaim? resolution = null) =>
        Entry(name, title, text, DescribeRole.Theorem, known, resolution);

    private static DocumentBlock Entry(string name, string title, string text, DescribeRole role,
        bool known, OpenProblemResolutionClaim? resolution = null) => Describe.Lean(
            DescribeId.Create("chammam-cauchy-positivity-" + name.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Owner + name), H(title), StatementSource.WithoutFormula(),
            known ? AssessedProvenance.FromLiterature(Source) : AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(text))), role, openProblemResolutionClaim: resolution);
}
