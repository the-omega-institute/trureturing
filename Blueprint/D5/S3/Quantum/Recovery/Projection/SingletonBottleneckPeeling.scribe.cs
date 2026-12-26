using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.Projection;
internal sealed class SingletonBottleneckPeelingDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact singleton bottleneck recovery peel", H("Actual shared-row peeling and heterogeneous witness"), Blocks(
            Describe.Lean(DescribeId.Create("actual-quartic-single-coordinate"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/SingletonBottleneckPeeling.quartic_single"),
                H("Exact actual quartic on one supported coordinate"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The actual protected rowQuartic for two single-coordinate real amplitude vectors on the same coordinate equals the diagonal residual t+B_ii-1 times the two squared amplitudes. The singleton bottleneck and uniform coalition perturbation proofs both use this exact support restriction."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-singleton-bottleneck-peel"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/SingletonBottleneckPeeling.actual_singleton_bottleneck_peel"),
                H("Saturated singleton capacity is equivalent to the smaller exact shared row cone"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a positive risk at most one and a saturated singleton source, feasibility of the full nonnegative shared kernel with all actual protected rowProbability tests is equivalent to feasibility after removing that source and subtracting the exact inward mass 1/t minus t from each remaining column. Necessity uses an explicit finite product-vector perturbation and the protected full-quartic equivalence. Sufficiency uses the literal directed block construction and a weighted Cauchy-Schwarz cross-term estimate. No derivative, limit, decoder symmetry, or restricted adversary support is assumed. The private integer branching and all-CPTP channel attachment remain separate written mathematics."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-singleton-025-attainer"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/SingletonBottleneckPeeling.actual_singleton_025_attainer"),
                H("Literal heterogeneous shared row attains the singleton success bound for counts 0,2,5"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The explicit directed row kernel for the three source capacities 1, 2/3 and 1/6 at risk 5/6 is nonnegative, obeys each exact column budget and passes every protected probability row test. The two-label residual quartic is a sum of nonnegative weighted squares. The actual all-CPTP physical interpretation and singleton lower bound are supplied by the separate written branching reduction."))), DescribeRole.Theorem))));
}
