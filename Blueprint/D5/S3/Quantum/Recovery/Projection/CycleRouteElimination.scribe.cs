using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.Projection;
internal sealed class CycleRouteEliminationDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
      "Actual recovery permutation cycle refunds",
      H("Exact source-budget preserving cycle redirection"), Blocks(
        Describe.Lean(DescribeId.Create("cycle-budget-and-delete"),
          DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/CycleRouteElimination.actual_cycle_redirect_budget_and_delete"),
          H("Permutation cycle source budget conservation and crossing deletion"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
          Blocks(Paragraph(Text("The literal destination-weighted own and crossing column costs are conserved exactly by redirecting a common scaled crossing mass to the originating own route. All coefficients stay nonnegative and a crossing on which the removed mass is attained becomes zero; all unrelated crossing entries are unchanged. Fixed points of the permutation are not charged."))),
          DescribeRole.Theorem),
        Describe.Lean(DescribeId.Create("cycle-row-gate"),
          DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/CycleRouteElimination.actual_cycle_redirect_row_gate"),
          H("Full probability gate preserved by a bounded-interval cycle refund"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
          Blocks(Paragraph(Text("The redirected matrix satisfies the full actual IncidenceRecoveryCone.rowProbability for arbitrary p and q under the explicit quadratic interval cap on the loss and coefficients. The proof evaluates the original gate at the new reciprocal partner, establishes the weighted cyclic Kantorovich bound by a scaled square and permutation invariance, consumes the existing denominator identity and reciprocal weighted Cauchy supplier, and does not assert arbitrary pairwise return monotonicity."))),
          DescribeRole.Theorem),
        Describe.Lean(DescribeId.Create("cycle-physical-row-gate"),
          DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/CycleRouteElimination.actual_cycle_redirect_physical_row_gate"),
          H("All-size coefficient regime for integer reference cost at least two"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
          Blocks(Paragraph(Text("For loss at least one half, scaled coefficient bound at most one, and reference cost at least two, the exact interval cap follows without a small-size asymptotic assumption. This gives an actual all-probability cycle-refund theorem in that coefficient regime. The attachment to literal homogeneous integer physical profiles and iteration to a complete acyclic optimizer, together with the optimal mixed-adversary positive-stratum theorem, remain written mathematics."))),
          DescribeRole.Theorem))));
}
