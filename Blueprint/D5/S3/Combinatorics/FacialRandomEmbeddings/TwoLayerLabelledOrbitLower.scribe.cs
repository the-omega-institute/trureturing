using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.FacialRandomEmbeddings;
internal sealed class TwoLayerLabelledOrbitLowerDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Full labelled two-layer Markov lower", H("Arbitrary stochastic rows, no symmetry restriction"), Blocks(
            Describe.Lean(DescribeId.Create("actual-arbitrary-singleton-pair-hit"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/TwoLayerLabelledOrbitLower.actual_arbitrary_singleton_pair_hit"),
                H("Exact conditional true-pair hit bound"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every stochastic output row on the full finite subset alphabet is allowed. For a fixed true input singleton and all uniformly counted latent subsets containing it, every pair output requires a second distinct label among the latent sites. Exact subset counts and the row budget bound the mean true-pair mass by the without-replacement hit fraction. Nonincident pairs and other outputs are not assumed absent."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-full-label-forward-lower"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/TwoLayerLabelledOrbitLower.actual_full_label_forward_lower"),
                H("Literal true-event lower for arbitrary labelled kernels"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The actual normalized weighted source kernel is used in the true-pair event at every latent of the fixed size. Its pair input rows have at most their full mass, and singleton rows are summed using the exact conditional hit count; the singleton departure bounds and actual event inequalities force the parametric forward gap against every stochastic full-labelled kernel. No permutation averaging, equivariance or containment assumption enters this lower bound. The companion reverse lower and explicit labelled route mass theorems provide further exact checks in the same module."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-full-label-reverse-lower"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/TwoLayerLabelledOrbitLower.actual_full_label_reverse_lower"),
                H("Reverse arbitrary-label true-event bound"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Uniformly averaging actual latent sets converts weighted row observables to their global means within each singleton and pair class. The true-singleton event and the full latent true-pair event impose exact row budgets. Their cancellation yields the reverse parametric lower for arbitrary labelled kernels, with no equivariance or containment hypothesis."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-two-layer-route-budget"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/TwoLayerLabelledOrbitLower.actual_two_layer_route_budget"),
                H("Literal stochastic labelled routes"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The forward route invents a uniformly chosen second label from a singleton, otherwise retaining it; the reverse route retains a pair or returns one of its uniformly chosen constituents. Both are stochastic on the entire labelled subset alphabet."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-two-layer-pair-route-hits"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/TwoLayerLabelledOrbitLower.actual_two_layer_pair_route_hits"),
                H("Exact pair row hit fractions"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For a true input singleton, the true-pair hit is exactly the new-label fraction times forward departure probability; reverse output remains singleton. A true input pair has the exact specified retention in both routes."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-two-layer-pair-event-routes"), DeclarationHandle.Create("D5/S3/Combinatorics/FacialRandomEmbeddings/TwoLayerLabelledOrbitLower.actual_two_layer_pair_event_routes"),
                H("Actual true-pair event masses of the routes"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Actual weighted labelled observations and the exact row hit counts give the normalized true-pair event mass for both routes at every nonempty latent. The independent written proof evaluates all remaining event deficits and full total variation, selects both finite optima, and establishes the asymptotics."))), DescribeRole.Theorem))));
}
