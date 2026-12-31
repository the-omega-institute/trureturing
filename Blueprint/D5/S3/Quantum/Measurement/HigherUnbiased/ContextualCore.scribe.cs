using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Measurement.HigherUnbiased;

internal sealed class ContextualCoreDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Measurement/HigherUnbiased/ContextualCore.";

    private static DocumentBlock Theorem(string id, string name, string title, string text) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + name),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(text))), DescribeRole.Theorem);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact centered-outcome tensor independence and local-functional universal-parent dual identity.",
        H("Contextual gluing and selected-parent SOS dual bounds"),
        Blocks(
            Paragraph(Text("Designolle, arXiv:2509.10381v4, Section VI.B Eq. (49), asks whether the selected-outcome sum-of-squares hierarchy converges to the physical optimum, naming three three-outcome measurements as its smallest open case. Designolle and Farkas, arXiv:2609.20728v1, Conjecture 10, make a separate assertion about the polynomial hierarchy value. The accompanying analytic theorem and exact arithmetic certificate establish the all-level triple upper direction, the exact three-outcome hierarchy value, and a strict uniform gap to the physical optimum. This native module checks the literal coordinate independence, constructive value-extension, and local functional evaluation mechanisms; the analytic marginal representation, complete free-product gluing, positivity of the stored cubic-field matrices, and physical weak-star/GNS argument remain separate written/exact-replay results, not claims of full kernel formalization.")),
            Theorem("centered-outcome-zero-sum", "centeredCoordinate_sum", "The actual centered outcome coordinates sum to zero",
                "The retained outcome vectors are the coordinate basis and the omitted outcome is their negative sum."),
            Theorem("singleton-coefficient-relation", "centeredCoordinate_relation", "Exactly one occurrence has the constant-coefficient relation",
                "The only linear relations among the centered outcome values are scalar multiples of their zero-sum relation."),
            Theorem("repeated-outcome-coordinate-independence", "centeredTensor_relation_zero", "Two or more occurrences isolate every selected outcome",
                "A mixed coordinate annihilates every retained outcome but not the omitted outcome. Constant coordinates then isolate the retained outcomes one by one."),
            Theorem("repeated-tensor-linear-independence", "centeredTensor_linearIndependent", "The actual repeated centered coordinate tensors are linearly independent",
                "For at least three outcomes and at least two occurrences, the coefficient-relation theorem yields ordinary linear independence over a field, including the real coordinate realization."),
            Theorem("explicit-dual-tensor-probe", "centeredTensorProbe_eval", "Mixed-minus-constant probes give the exact dual coordinate family",
                "The omitted outcome probe uses the inverse of its nonzero mixed coordinate; subtracting the mixed evaluation from a constant coordinate isolates a retained outcome."),
            Theorem("repeated-value-extension", "centeredTensorExtension_eval", "An arbitrary non-singleton selected-value prescription extends linearly",
                "A finite sum of the actual dual coordinate probes realizes any prescribed values exactly on the repeated tensors."),
            Theorem("singleton-value-extension-criterion", "centeredCoordinate_value_extension", "Singleton value extension is equivalent to its zero-sum consistency",
                "Necessity uses the literal centered zero-sum vector identity. Sufficiency constructs the extension from the retained coordinate projections."),
            Theorem("three-setting-selected-coordinate-independence", "selectedTripleTensor_linearIndependent", "The actual regrouped three-setting selected coordinate tensors are independent",
                "For each setting occurring at least twice, successively apply its mixed-coordinate independence theorem to eliminate the coefficients. This proves independence simultaneously across the three repeated settings."),
            Theorem("marginal-functional-reindexing", "contextMarginal_functional_sum", "Concrete marginal functional sums reindex over selected strings",
                "Sum the functional on the actual marginal over setting and outcome, exchange the finite sums, and isolate the unique outcome selected by each string."),
            Theorem("contextual-dual-regrouping-identity", "contextual_dual_identity", "Normalized selected parents satisfy the exact contextual dual identity",
                "The difference between the unit functional and the visibility is exactly the sum of selected-parent dual terms and local marginal residual terms, under the literal normalization conditions."),
            Theorem("contextual-evaluation-upper-bound", "contextual_dual_upper", "Local evaluation nonnegativity is sufficient for the upper bound",
                "The regrouping identity and separate nonnegativity of its two finite sums prove the upper bound without requiring globally positive functionals."),
            Theorem("local-sos-functional-nonnegativity", "localSOS_functional_nonneg", "A functional nonnegative on admissible Hermitian squares is nonnegative on their finite SOS",
                "The amplitude domain is an actual set of algebra elements, not an abstract positivity conclusion; linearity and finite nonnegative summation prove the claim."),
            Theorem("contextual-local-sos-upper-bound", "contextual_localSOS_upper", "Selected-parent and local marginal SOS imply the contextual upper bound",
                "Separate amplitude domains and their squarewise positivity suffice. No globally positive dual functional or full-algebra parent Gram certificate is assumed, matching the locality of the restricted hierarchy.")
        )));
}
