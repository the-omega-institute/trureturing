using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.Projection;
internal sealed class IncidenceReferenceTransportDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact incidence reference gain transport",
        H("Exact incidence reference gain transport"), Blocks(
            Describe.Lean(DescribeId.Create("delta-sum"), DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/IncidenceReferenceTransport.delta_sum"),
                H("Unit coordinate mass"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The sum of the coordinate indicator over any finite row set is one."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("edge-transport"), DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/IncidenceReferenceTransport.edge_transport"),
                H("Incidence-edge gain transfer"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A shared column supports a signed unit transfer between its two actual incident rows with exactly zero column total."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("path-transport"), DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/IncidenceReferenceTransport.path_transport"),
                H("Path gain transfer"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every finite directed path in shared-incidence adjacency supports a budget-preserving signed unit transfer between endpoints."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("connected-transport"), DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/IncidenceReferenceTransport.connected_transport"),
                H("Connected incidence transport"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every zero-total desired row gain is realized by signed changes supported on actual incidences, with zero change to every column budget."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("weighted-gain-transport"), DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/IncidenceReferenceTransport.weighted_gain_transport"),
                H("Weighted positive seed redistribution"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A single seed is redistributed into the prescribed row profile of total one using the actual positive column weights, with exactly conserved column budgets."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("strict-weighted-gain"), DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/IncidenceReferenceTransport.strict_weighted_gain"),
                H("Strict simultaneous positive row gains"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A positive seed and positive row profile on a connected graph produce strictly positive gain in every row, without altering column budgets."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("budget-safe-step"), DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/IncidenceReferenceTransport.budget_safe_step"),
                H("Explicit finite feasible budget step"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For positive canonical routes on incidences, every finite supported zero-column-total perturbation admits a positive common step preserving nonnegativity and all column budgets."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("local-coefficient"), DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/IncidenceReferenceTransport.local_coefficient"),
                H("Local reference coefficient bound"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The within-row reference contrast bounds each weighted overlap coefficient by the square of its source coordinate."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("local-fidelity-bound"), DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/IncidenceReferenceTransport.local_fidelity_bound"),
                H("Global fidelity bound from local contrasts"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The local coefficient bounds and unit column route totals give a global upper bound of one for the normalized squared-source weighted sum; nonincident contributions are zero."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("three-column-contrast"), DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/IncidenceReferenceTransport.three_column_contrast"),
                H("Exact three-column contrast example"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The explicit algebraic eigenvector of the stated path matrix has the exact adjacent ratios and global ratio, with the larger adjacent ratio between two and three and global ratio greater than three."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cross-gain-factor"), DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/IncidenceReferenceTransport.cross_gain_factor"),
                H("Exact single cross-route gain factorization"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For nonzero reference dimension, the weighted cross-route gain is exactly the local contrast excess multiplied by the source coordinate divided by reference dimension."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cross-gain-positive-iff"), DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/IncidenceReferenceTransport.cross_gain_positive_iff"),
                H("Strict gain exactly below local reference threshold"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For positive source coordinate and reference dimension, the single cross-route gain is strictly positive precisely when the destination coordinate exceeds reference dimension times the source coordinate."))), DescribeRole.Theorem))));
}
