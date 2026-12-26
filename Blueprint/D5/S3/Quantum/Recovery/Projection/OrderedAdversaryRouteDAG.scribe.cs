using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.Projection;
internal sealed class OrderedAdversaryRouteDAGDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
      "Ordered directed recovery routes and triangular adversary moments",
      H("Ordered directed recovery routes"), Blocks(
        Describe.Lean(DescribeId.Create("ordered-moment-factorization"),
          DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/OrderedAdversaryRouteDAG.actual_ordered_moment_factorization"),
          H("Exact nonnegative triangular moment factors"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
          Blocks(Paragraph(Text("For every finite number of ordered coordinates and real reference cost greater than one, the explicit eliminated coefficient recurrence gives positive pivots and nonnegative triangular factors. The literal sum of factor products is the diagonal and forward tied moment matrix. This is the algebraic Gram certificate, without an asserted rank or uniqueness theorem in this native endpoint."))),
          DescribeRole.Theorem),
        Describe.Lean(DescribeId.Create("canonical-kernel-orthogonal"),
          DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/OrderedAdversaryRouteDAG.actual_canonical_kernel_orthogonal"),
          H("Explicit triangular kernel orthogonality"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
          Blocks(Paragraph(Text("The canonical suffix-difference kernel is explicitly defined by powers of the reference cost. The factor products telescope and every triangular factor annihilates that kernel, without an assumed nullvector."))),
          DescribeRole.Theorem),
        Describe.Lean(DescribeId.Create("ordered-route-row"),
          DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/OrderedAdversaryRouteDAG.actual_ordered_route_row"),
          H("Actual aligned recovery row with rank-one gap"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
          Blocks(Paragraph(Text("The directed ordered route has an exact rank-one symmetric quadratic gap at the stated leading threshold, hence passes the literal IncidenceRecoveryCone.rowProbability test when the two probabilities agree. This does not assert the full unequal-probability finite gate."))),
          DescribeRole.Theorem),
        Describe.Lean(DescribeId.Create("factorized-ordered-mixed-return"),
          DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/OrderedAdversaryRouteDAG.actual_factorized_ordered_mixed_return"),
          H("Exact weighted column upper bound from triangular adversaries"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
          Blocks(Paragraph(Text("The actual protected bilinear return of any competing nonnegative route with the literal equal-type weighted column cap is bounded by the triangular mixture at the leading threshold, with the canonical factor-orthogonal kernel. Both the exact ordered moment factorization and the explicit kernel theorem are consumed here. The written physical theorem supplies integer capacity realization, normalization, uniqueness of the full leading route and moment, and finite-size persistence. This native statement is the aligned scalar certificate, not the full finite all-CPTP uniqueness result."))),
          DescribeRole.Theorem),
        Describe.Lean(DescribeId.Create("ordered-one-arc-moment-growth"),
          DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/OrderedAdversaryRouteDAG.ordered_one_arc_moment_growth"),
          H("Strict diagonal moment increase along a tied cross return"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
          Blocks(Paragraph(Text("A finite moment-vector own/cross tie enforces the lower bound of the squared reference cost times the source diagonal on the destination diagonal, hence strict increase when the source diagonal is positive and reference cost exceeds one. This excludes directed cycles on the positive-moment stratum of actual optimal return graphs under the written complementary-slackness reduction."))),
          DescribeRole.Theorem),
        Describe.Lean(DescribeId.Create("ordered-two-step-moment-spread"),
          DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/OrderedAdversaryRouteDAG.ordered_two_step_moment_spread"),
          H("Strictly stronger two-step ordered moment spread"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
          Blocks(Paragraph(Text("For three actual finite moment vectors with both successive return ties and the nonadjacent return cap, projecting off the middle vector and applying squared Cauchy-Schwarz forces the exact product bound on successive diagonal excesses. This is the native moment inequality used by the written route DAG path-spread theorem."))),
          DescribeRole.Theorem))));
}
