using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.TensorNetworks;

internal sealed class GHZPairMarginalStabilityDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/TensorNetworks/GHZPairMarginalStability";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The least and greatest cut costs determine the full region of energy, leakage, and distance.",
        H("Weighted pair-marginal stability of the constant-word support"),
        Blocks(
            Describe.Lean(DescribeId.Create("pair-marginals"),
                DeclarationHandle.Create(Module + ".disagreement_eq_pairMarginals"),
                H("Weighted disagreement is a cut expectation"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Use the computational-basis measurement of a canonical "
                    + "density on a finite qubit chain. Each increasing pair contributes its "
                    + "nonnegative weight when the retained letters differ. Summing over the "
                    + "discarded letters in the literal partial trace gives the pair probability. "
                    + "Summing over the pairs gives the expected cut cost of the measured word."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cut-extrema"),
                DeclarationHandle.Create(Module + ".exists_cutExtrema"),
                H("Nontrivial cut extrema exist"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Two sites suffice for a nonconstant word. The nonconstant "
                    + "words form a nonempty finite set, so the two extremal cut costs are attained."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("zero-set"),
                DeclarationHandle.Create(Module + ".disagreement_eq_zero_iff"),
                H("Zero disagreement gives componentwise constant support"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A word has zero cut cost exactly when it is constant on "
                    + "each connected component of the graph of positive weights. Nonnegative "
                    + "summands force every other population to vanish. Positivity forces its "
                    + "whole row and column to vanish as well."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("energy-bounds"),
                DeclarationHandle.Create(Module + ".disagreement_bounds"),
                H("Energy bounds at fixed leakage"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Constant words have zero cut cost. Each other word has "
                    + "cut cost between the minimum and maximum nontrivial cut costs. Weighting "
                    + "these inequalities by the word populations gives the two energy bounds."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("distance-lower"),
                DeclarationHandle.Create(Module + ".leakage_le_traceDistance"),
                H("Leakage is a lower bound on distance"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The supported comparison contributes no population "
                    + "outside the constant words. On these labels the diagonal difference is "
                    + "bounded by the diagonal of its positive part. The difference has trace "
                    + "zero, so that positive part has trace equal to the trace distance."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("distance-upper"),
                DeclarationHandle.Create(Module + ".exists_supported_traceDistance_le"),
                H("Square root of leakage bounds the distance"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Project the purified state onto the constant-word support "
                    + "on the system factor and normalize. In the span of the two orthogonal "
                    + "components, the pure-state difference has trace norm twice the square "
                    + "root of the escaping mass. Partial trace contracts this distance. At zero "
                    + "leakage the input is supported and at unit leakage the bound is one."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("nearest"),
                DeclarationHandle.Create(Module + ".exists_nearestDistance"),
                H("The support face admits a nearest density"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The supported face is the compact physical fiber obtained "
                    + "by setting the excluded rows to zero. The continuous trace distance takes "
                    + "its minimum on this nonempty face."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("joint-region"),
                DeclarationHandle.Create(Module + ".exact_joint_region"),
                H("Exact joint region of disagreement, leakage, and distance"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Write m and M for the least and greatest nontrivial cut "
                    + "costs. The attainable coordinates have leakage q between zero and one, "
                    + "energy e between mq and Mq, and distance d between q and the square root "
                    + "of q. For positive q, choose an escaping vector with cut expectation e/q "
                    + "using the two cut extrema. Give its plane with a constant word populations "
                    + "1 minus q and q, and coherence equal to the square root of d squared minus "
                    + "q squared. The block is positive because its determinant is q minus d "
                    + "squared. A positive trace-preserving compression to the plane maps each "
                    + "supported comparison to its constant basis state, which is at distance d "
                    + "from the block. At q equal to zero, a constant word realizes the origin."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("budget"),
                DeclarationHandle.Create(Module + ".sharp_budget"),
                H("Sharp leakage and trace-distance budgets"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For nonnegative budget ε, the maximum leakage p is one "
                    + "when the least nontrivial cut cost m is zero. For positive m it is the "
                    + "minimum of one and ε/m. The same input attains the largest nearest "
                    + "trace distance, which is the square root of p."))),
                DescribeRole.Theorem))));
}
