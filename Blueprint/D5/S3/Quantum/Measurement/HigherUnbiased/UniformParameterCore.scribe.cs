using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Measurement.HigherUnbiased;

internal sealed class UniformParameterCoreDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Measurement/HigherUnbiased/UniformParameterCore.";

    private static DocumentBlock Theorem(string id, string name, string title, string text) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + name),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(text))), DescribeRole.Theorem);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact root parameter coverage, full outcome contrast covariance, and positive rational matrix Bernstein realization.",
        H("Uniform triple hierarchy: rational parameter and positive matrix Bernstein core"),
        Blocks(
            Paragraph(Text("Designolle and Farkas, arXiv:2609.20728v1, Conjecture 10, predict the asymptotic selected-outcome SOS value. The accompanying exact rational certificate proves the uniform degree-four lower direction for all integer outcome counts at least five; the previous all-level upper theorem, three-outcome exact certificate, credited Ganz four-outcome result, and elementary binary parent close its entire three-setting slice. This native module checks the actual continuous parameter coverage, the cubic identity and unique positive branch, the full ordered contrast kernel, and the positive rational matrix Bernstein congruence used in the exact checker. The 1121 complete polynomial identities and 650 positive-definite Bernstein coefficient matrices are separately exact-arithmetic verified, not claimed in this module as individually Lean checked.")),
            Theorem("rational-cubic-root", "rational_cubic", "The actual rational parameter satisfies the selected-sum cubic",
                "Substitute the displayed outcome and positive-root functions, clear their nonzero denominators, and verify a polynomial identity."),
            Theorem("positive-outcome-parameter", "outcome_pos", "Positive parameter gives positive outcome value",
                "Both factors in the denominator are positive for a positive real parameter."),
            Theorem("positive-selected-root", "positiveRoot_pos", "The parameterized selected-sum root is positive",
                "The squared parameter and its positive quadratic shift give the claimed positive root."),
            Theorem("exact-parameter-endpoint", "endpoint_outcome_lt_five", "The rational upper parameter endpoint covers five outcomes",
                "The outcome value at 49/50 is strictly smaller than five by exact rational arithmetic."),
            Theorem("every-large-outcome-parameter", "exists_parameter", "Every outcome parameter at least five occurs inside the certified interval",
                "Use the intermediate value theorem on the literal continuous polynomial v^4(v^2+6), which starts at zero and exceeds 32/5 at 49/50. A positive target excludes the zero endpoint."),
            Theorem("unique-positive-cubic-branch", "positive_cubic_unique", "The selected-sum cubic has at most one positive solution",
                "A positive solution has square greater than 3/n; factoring the difference of two cubic equations gives a strictly positive second factor, so their roots agree."),
            Theorem("ordered-contrast-covariance", "contrast_sum", "The actual ordered-pair contrast covariance",
                "For any two finite outcome labels, expand the products of differences of Kronecker indicators and sum exactly over both ordered slots."),
            Theorem("full-outcome-contrast-kernel", "contrast_kernel", "The weighted full outcome contrast gives the centered kernel",
                "Normalize the exact ordered-pair covariance by twice the positive outcome cardinality. This is the delta-minus-uniform kernel of the concrete full-permutation SOS average."),
            Theorem("distinct-ordered-contrast-sum", "contrast_distinct_sum", "Diagonal pairs vanish from the full contrast average",
                "The omitted diagonal pair has exactly zero contrast, so summing over distinct ordered slots gives the identical finite covariance."),
            Theorem("actual-distinct-pair-average", "distinct_pair_average_kernel", "The actual distinct-pair average with its standard-sector weight",
                "The two-slot full outcome average divides by n(n−1); multiplying by (n−1)/2 yields precisely the centered delta-minus-uniform kernel."),
            Theorem("positive-matrix-weighted-sum", "weighted_posDef", "Nonnegative weights of total mass one preserve actual matrix positive definiteness",
                "A positive weight exists; its strictly positive definite matrix and the remaining positive semidefinite terms give a strictly positive definite total."),
            Theorem("bernstein-weight-nonnegative", "bernsteinWeight_nonneg", "Literal Bernstein weights are nonnegative",
                "On the closed unit interval every factor of the binomial-power weight is nonnegative."),
            Theorem("bernstein-weights-unit-mass", "bernsteinWeight_sum", "Bernstein weights sum to one exactly",
                "Evaluate the library Bernstein-polynomial sum identity at the actual real argument."),
            Theorem("matrix-bernstein-positive", "bernstein_matrix_posDef", "Positive Bernstein coefficient matrices give a positive matrix on the whole interval",
                "Apply the actual finite positive-matrix weighted sum theorem to the nonnegative unit-mass Bernstein weights."),
            Theorem("bernstein-denominator-strict-positive", "bernstein_denominator_pos", "Positive Bernstein scalar coefficients give a positive denominator",
                "At least one Bernstein weight is positive and all others are nonnegative; all scalar coefficients are strictly positive."),
            Theorem("rational-bernstein-congruence-positive", "bernstein_rational_congruence_posSemidef", "Rational Bernstein matrix congruence is positive semidefinite",
                "The numerator is positive definite, the actual rectangular real matrix congruence is positive semidefinite, and the verified positive denominator preserves that property. No invertibility hypothesis is imposed.")
        )));
}
