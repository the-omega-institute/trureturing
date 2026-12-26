using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.Projection;
internal sealed class SharedPrivateAdversaryDualDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Finite adversary dual of shared-private incidence", H("Exact decoder-free heterogeneous shared-row feasibility"), Blocks(
            Describe.Lean(DescribeId.Create("actual-dual-test-expanded"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/SharedPrivateAdversaryDual.dualTest_iff"),
                H("Equivalent expanded actual column-budget dual inequality"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The decoder-free affine moment inequality is equivalent to fidelity bounded above by the risk, diagonal reserve contribution, and the actual residual column budgets times their moment column maxima. This exact identity is directly consumed by the infinite single-versus-mixed adversary counterfamily."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-residual-route-iff-convex-dual"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/SharedPrivateAdversaryDual.actual_residual_route_iff_convex_dual"),
                H("Complete convex-moment dual of actual residual row feasibility"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Actual nonnegative residual source columns with the private singleton budget satisfy every full protected probability row test if and only if every convex adversarial moment satisfies the decoder-free scalar inequality. Compactness of the physical residual columns and pinned finite-subfamily Sion separation give the converse; the column maximum is attained by an explicit one-destination residual allocation. The primal is finite-dimensional semi-infinite linear feasibility, not a row discretization."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-finite-adversary-compression"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/SharedPrivateAdversaryDual.actual_finite_adversary_compression"),
                H("Exact affine moment compression to at most m²+1 actual probability pairs"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every convex moment of the actual fidelity and source-destination probability products admits a nonnegative normalized finite witness. The total matrix mass is one, so rank-nullity for its linear mass functional reduces the affine Carathéodory support bound to m²+1, including zero weights and arbitrary distinct row tests."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-shared-cone-iff-finite-dual"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/SharedPrivateAdversaryDual.actual_shared_cone_iff_finite_dual"),
                H("Exact finite dual characterization including necessary singleton budgets"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For nonnegative success, the full actual shared matrix cone after private singleton allocation, with no symmetry or support restriction and all protected rowProbability tests, is feasible exactly when every singleton residual budget is nonnegative and all bounded-size adversarial mixtures satisfy the explicit dual inequality. The proof constructs the diagonal reserve and converts arbitrary compatible shared matrices in both directions. The separate variational optimum formula and the operator-level all-CPTP group/channel reduction remain written mathematics."))), DescribeRole.Theorem))));
}
