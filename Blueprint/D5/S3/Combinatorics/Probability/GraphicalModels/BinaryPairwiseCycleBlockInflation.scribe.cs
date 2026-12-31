using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Probability.GraphicalModels;
internal sealed class BinaryPairwiseCycleBlockInflationDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "BinaryPairwiseCycleBlockInflation", H("Sharp upper gaps and block inflation on all binary pairwise cycle graphs"), Blocks(
            Describe.Lean(DescribeId.Create("cycle-block-fibre-support"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/GraphicalModels/BinaryPairwiseCycleBlockInflation.longSupport_lift_project"),
                H("Actual internal-edge constraints force blockwise support"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A cycle of length 2q+1+k contracts a consecutive terminal block to the last vertex of the smaller odd cycle. Prescribed zero off-diagonal masses on internal edges force every positive-mass full assignment to be constant along that connected block. The native proof derives pointwise equality from nonnegative table marginals and propagates it along the actual cyclic successor edges; the lift and projection preserve the zero-cell assignment."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cycle-block-full-graph-margin-equivalence"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/GraphicalModels/BinaryPairwiseCycleBlockInflation.blockFits_iff_actual_graph_margins"),
                H("Inflated model equals the full actual graphical margins"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The long cyclic graph is a literal simple graph with successor edges in ZMod of order 2q+1+k. Its compact block-fit presentation is equivalent to specifying the total, every singleton marginal and all four cells on every actual graph edge. Internal edges have equal-bit marginals, whereas crossings have canonical 00, 01, 10 equal masses and zero 11 mass."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cycle-long-exact-upper-gap"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/GraphicalModels/BinaryPairwiseCycleBlockInflation.longCycle_all_residue_gap"),
                H("Every long cycle has exact sharp real and integer maxima"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For arbitrary k at least zero, and 1 <= b <= q, the actual cycle of length 2q+1+k has specific integer block margins with real maximum b(q-1)/q and integer maximum b-1. Integer and real tables are transferred by verified finite sum pushforwards; support propagation and crossing lifts prove both directions at the optimization endpoints. This includes both even and odd cycles and does not rely on cut-polytope normality."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("cycle-every-fraction-attained"),
                DeclarationHandle.Create("D5/S3/Combinatorics/Probability/GraphicalModels/BinaryPairwiseCycleBlockInflation.every_cycle_fraction_attained"),
                H("Every admissible gap fraction is attained on a cycle"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every positive denominator q and residue 0 <= r < q, and every k at least zero, the actual cycle of length 2q+1+k has concrete pairwise margins with exact real and integer upper maxima whose difference is r/q. This is the sharp attainment half of the cycle spectrum in Sullivant 2006, Section 5, p.444, and the earlier BinaryPairwiseCycleGap module proves termwise denominator restrictions. For arbitrary margins, the Barahona-Mahjoub cut-polytope sufficiency and Sullivant normality bridge are still the independently reviewed written proof in source-theories PR 1956, not claimed as Lean here. This module does not assert arbitrary-margin global upper endpoint, lower cactus or prefix-order formalization."))),
                DescribeRole.Theorem)
        )));
}
